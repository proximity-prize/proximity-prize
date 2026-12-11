import ProximityPrize.SubmissionLower.Band2351_L1RP1
import ProximityPrize.SubmissionLower.Band2351_OrdSources

set_option Elab.async true
-- merged module: Band2351_MergeBookRoutes
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.MergeBookRoutes
open B2351
open B2351.Research6969
open Koala6976.Band2351.OrdinaryRoute (Tail plain join)
open Koala6976.Band2351.OrdSources

def book_m5800 : JointLedger.Book := ⟨206377662110720950, 5800, 93621852930000, 1931946740425⟩
namespace Book_m5800
theorem band0_a1 : Tail 2351 2428 book_m5800 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m5800 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m5800 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m5800 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m5800 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m5800 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m5800 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m5800 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m5800 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 208, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide)))
theorem band1_a3 : Tail 2351 2428 book_m5800 950 26 26 11 3 0 :=
  (join (plain ⟨26, 26, 11, 3, 0, some 276, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))
theorem band1_a4 : Tail 2351 2428 book_m5800 950 26 26 11 4 0 :=
  (join (plain ⟨26, 26, 11, 4, 0, some 386, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))
theorem band1_a5 : Tail 2351 2428 book_m5800 950 26 26 11 5 0 :=
  (join (plain ⟨26, 26, 11, 5, 0, some 584, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))
theorem band1_a6 : Tail 2351 2428 book_m5800 950 26 26 11 6 0 :=
  (join (plain ⟨26, 26, 11, 6, 0, some 994, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))
theorem band1_a7 : Tail 2351 2428 book_m5800 950 26 26 11 7 0 :=
  (join (plain ⟨26, 26, 11, 7, 0, some 2158, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2351 2428 book_m5800 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m5800 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 42, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 43, some 170, 257285, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2428 book_m5800 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 46, 385928, [src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 47, some 216, 385928, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m5800 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 131, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 132, some 284, 514571, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m5800 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 280, 643214, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 281, some 386, 643214, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2428 book_m5800 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 437, 771857, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 438, some 560, 771857, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2428 book_m5800 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m5800 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 41, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 42, some 105, 257285, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 106, some 114, 257285, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m5800 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 85, 385928, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 86, some 130, 385928, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2351 2428 book_m5800 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 39, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 40, some 152, 514571, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m5800 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 121, 643214, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 122, some 178, 643214, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2428 book_m5800 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m5800 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 40, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 41, some 62, 257285, [src_36], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 63, some 70, 257285, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m5800 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 34, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 44, 385928, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 55, 385928, [src_39], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 56, some 72, 385928, [src_13, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2351 2428 book_m5800 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 28, 514571, [src_40], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 29, some 36, 514571, [src_15], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 37, some 44, 514571, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 50, 514571, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 60, 514571, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 61, some 76, 514571, [src_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))))
theorem band5_a1 : Tail 2351 2428 book_m5800 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m5800 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m5800 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_22, src_23], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_24, src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 385928, [src_26, src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 385928, [src_28, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 385928, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m5800 950 := by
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

def book_m6600 : JointLedger.Book := ⟨205782291013732400, 6600, 93621852930000, 1931946740425⟩
namespace Book_m6600
theorem band0_a1 : Tail 2351 2428 book_m6600 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m6600 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m6600 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m6600 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m6600 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m6600 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m6600 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m6600 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m6600 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 39, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 40, some 208, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2428 book_m6600 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 74, 385928, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 75, some 276, 385928, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2428 book_m6600 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 197, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 198, some 386, 514571, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2428 book_m6600 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 410, 643214, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 411, some 584, 643214, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2428 book_m6600 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 614, 771857, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 615, some 994, 771857, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2428 book_m6600 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 13⟩ 13 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 14, some 794, 900500, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 795, some 1956, 900500, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 1957, some 2158, 900500, [src_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2351 2428 book_m6600 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m6600 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 38, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 39, some 170, 257285, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2428 book_m6600 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 46, 385928, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 47, some 216, 385928, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m6600 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 133, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 134, some 284, 514571, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m6600 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 283, 643214, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 284, some 386, 643214, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2428 book_m6600 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 442, 771857, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 443, some 560, 771857, [src_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2428 book_m6600 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m6600 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 38, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 39, some 83, 257285, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 84, some 114, 257285, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m6600 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 86, 385928, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 87, some 130, 385928, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2351 2428 book_m6600 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 40, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 41, some 152, 514571, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m6600 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 123, 643214, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 124, some 178, 643214, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2428 book_m6600 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m6600 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 37, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 38, some 57, 257285, [src_44], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257285, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m6600 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 34, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 44, 385928, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 55, 385928, [src_39], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 56, some 72, 385928, [src_13, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2351 2428 book_m6600 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514571, [src_55], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 47, 514571, [src_56], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 54, 514571, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 55, some 76, 514571, [src_58, src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2351 2428 book_m6600 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m6600 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m6600 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_22, src_23], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_24, src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 385928, [src_26, src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 385928, [src_28, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 385928, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m6600 950 := by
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

def book_m7200 : JointLedger.Book := ⟨205335746911884247, 7200, 93621852930000, 1931946740425⟩
namespace Book_m7200
theorem band0_a1 : Tail 2351 2428 book_m7200 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m7200 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m7200 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m7200 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m7200 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m7200 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m7200 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m7200 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m7200 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2428 book_m7200 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 75, 385928, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 76, some 276, 385928, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2428 book_m7200 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 199, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 200, some 386, 514571, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2428 book_m7200 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 414, 643214, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 415, some 584, 643214, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2428 book_m7200 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 619, 771857, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 620, some 994, 771857, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2428 book_m7200 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 803, 900500, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 804, some 2037, 900500, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2038, some 2158, 900500, [src_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2351 2428 book_m7200 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m7200 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 168, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 169, some 170, 257285, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2351 2428 book_m7200 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 47, 385928, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 48, some 216, 385928, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m7200 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 134, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 135, some 284, 514571, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m7200 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 286, 643214, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 287, some 386, 643214, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2428 book_m7200 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 445, 771857, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 446, some 560, 771857, [src_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2428 book_m7200 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m7200 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 62, 257285, [src_44], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 63, some 114, 257285, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m7200 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 87, 385928, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 88, some 130, 385928, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2351 2428 book_m7200 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 48, 514571, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 49, some 152, 514571, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m7200 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 125, 643214, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 126, some 178, 643214, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2428 book_m7200 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m7200 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 53, 257285, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 54, some 70, 257285, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m7200 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 34, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 44, 385928, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 55, 385928, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 56, some 72, 385928, [src_13, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2351 2428 book_m7200 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514571, [src_55], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 47, 514571, [src_56], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 54, 514571, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 55, some 76, 514571, [src_58, src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2351 2428 book_m7200 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m7200 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m7200 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_22, src_23], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_24, src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 385928, [src_26, src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 385928, [src_28, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 385928, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m7200 950 := by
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

def book_m7550 : JointLedger.Book := ⟨202509762312637127, 7550, 93621852930000, 1931946740425⟩
namespace Book_m7550
theorem band0_a1 : Tail 2351 2428 book_m7550 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m7550 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m7550 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m7550 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m7550 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m7550 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m7550 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m7550 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m7550 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2428 book_m7550 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 103, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 104, some 276, 385928, [src_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2428 book_m7550 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 225, 514571, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 226, some 386, 514571, [src_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2428 book_m7550 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 436, 643214, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 437, some 584, 643214, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2428 book_m7550 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 657, 771857, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 658, some 994, 771857, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2428 book_m7550 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 841, 900500, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 842, some 2121, 900500, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2122, some 2158, 900500, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2351 2428 book_m7550 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m7550 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2428 book_m7550 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 69, 385928, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 70, some 216, 385928, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m7550 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 155, 514571, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 156, some 284, 514571, [src_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m7550 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 304, 643214, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 305, some 386, 643214, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2428 book_m7550 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 475, 771857, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 476, some 560, 771857, [src_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2428 book_m7550 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m7550 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 67, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 68, some 114, 257285, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m7550 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 33, 385928, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 34, some 71, 385928, [src_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 72, some 130, 385928, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2351 2428 book_m7550 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 53, 514571, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 54, some 152, 514571, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m7550 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 133, 643214, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 134, some 178, 643214, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2428 book_m7550 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m7550 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 54, 257285, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 55, some 70, 257285, [src_75], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m7550 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 33, 385928, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 34, some 44, 385928, [src_72], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 56, 385928, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 57, some 72, 385928, [src_76, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2351 2428 book_m7550 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514571, [src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 41, 514571, [src_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 42, some 50, 514571, [src_78], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 66, 514571, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 67, some 76, 514571, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2351 2428 book_m7550 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m7550 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m7550 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_22, src_23], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 385928, [src_24, src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 36, 385928, [src_26, src_79], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 37, some 42, 385928, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m7550 950 := by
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

def book_m7850 : JointLedger.Book := ⟨199544315152361678, 7850, 93621852930000, 1931946740425⟩
namespace Book_m7850
theorem band0_a1 : Tail 2351 2428 book_m7850 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m7850 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m7850 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m7850 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m7850 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m7850 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m7850 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m7850 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m7850 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2428 book_m7850 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 110, 385928, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 111, some 276, 385928, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2428 book_m7850 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 247, 514571, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 248, some 386, 514571, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2428 book_m7850 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 468, 643214, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 469, some 584, 643214, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2428 book_m7850 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 689, 771857, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 690, some 994, 771857, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2428 book_m7850 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 881, 900500, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 882, some 2158, 900500, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2428 book_m7850 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m7850 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2428 book_m7850 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 74, 385928, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 75, some 216, 385928, [src_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m7850 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 171, 514571, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 172, some 284, 514571, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m7850 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 328, 643214, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 329, some 386, 643214, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2428 book_m7850 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 500, 771857, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 501, some 560, 771857, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2428 book_m7850 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m7850 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 73, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 74, some 114, 257285, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m7850 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 34, 385928, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 35, some 87, 385928, [src_11], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 88, some 130, 385928, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2351 2428 book_m7850 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 62, 514571, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 63, some 152, 514571, [src_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m7850 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 145, 643214, [src_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 146, some 178, 643214, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2428 book_m7850 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m7850 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257285, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257285, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m7850 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 36, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 37, some 50, 385928, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 385928, [src_91, src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2428 book_m7850 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 32, 514571, [src_82], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 33, some 43, 514571, [src_93], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 44, some 52, 514571, [src_94], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 53, some 76, 514571, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2351 2428 book_m7850 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m7850 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257285, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m7850 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 385928, [src_24, src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 37, 385928, [src_26, src_79], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 385928, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m7850 950 := by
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

def book_m8150 : JointLedger.Book := ⟨196578825376946050, 8150, 93621852930000, 1931946740425⟩
namespace Book_m8150
theorem band0_a1 : Tail 2351 2428 book_m8150 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m8150 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m8150 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m8150 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m8150 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m8150 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m8150 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m8150 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m8150 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257285, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2428 book_m8150 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 140, 385928, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 141, some 276, 385928, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2428 book_m8150 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 259, 514571, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 260, some 386, 514571, [src_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2428 book_m8150 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 492, 643214, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 493, some 584, 643214, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2428 book_m8150 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 725, 771857, [src_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 726, some 994, 771857, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2428 book_m8150 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 924, 900500, [src_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 925, some 2158, 900500, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2428 book_m8150 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m8150 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2428 book_m8150 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 98, 385928, [src_100], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 99, some 216, 385928, [src_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m8150 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 181, 514571, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 182, some 284, 514571, [src_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m8150 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 347, 643214, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 348, some 386, 643214, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2428 book_m8150 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 527, 771857, [src_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 528, some 560, 771857, [src_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2428 book_m8150 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m8150 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 79, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 80, some 114, 257285, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m8150 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 38, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 130, 385928, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2351 2428 book_m8150 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 68, 514571, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 69, some 152, 514571, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m8150 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 154, 643214, [src_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 155, some 178, 643214, [src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2428 book_m8150 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m8150 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257285, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257285, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m8150 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 385928, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 385928, [src_104, src_105], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2428 book_m8150 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514571, [src_82], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 45, 514571, [src_106], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 46, some 61, 514571, [src_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 62, some 76, 514571, [src_108], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2351 2428 book_m8150 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m8150 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257285, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m8150 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 32, 385928, [src_24, src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 40, 385928, [src_109, src_110], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 385928, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m8150 950 := by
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

def book_m8450 : JointLedger.Book := ⟨193613284637354032, 8450, 93621852930000, 1931946740425⟩
namespace Book_m8450
theorem band0_a1 : Tail 2351 2428 book_m8450 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m8450 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m8450 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m8450 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m8450 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m8450 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m8450 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m8450 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m8450 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257285, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2428 book_m8450 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 31, some 194, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 195, some 276, 385928, [src_11], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2428 book_m8450 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 25, some 289, 514571, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 290, some 386, 514571, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2428 book_m8450 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 21, some 522, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 523, some 584, 643214, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2428 book_m8450 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 757, 771857, [src_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 758, some 994, 771857, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2428 book_m8450 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 964, 900500, [src_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 965, some 2158, 900500, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2428 book_m8450 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m8450 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2428 book_m8450 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 31, some 130, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 131, some 216, 385928, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m8450 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 25, some 205, 514571, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 206, some 284, 514571, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m8450 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 21, some 370, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 371, some 386, 643214, [src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2428 book_m8450 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 553, 771857, [src_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 554, some 560, 771857, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2428 book_m8450 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m8450 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 85, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 86, some 114, 257285, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m8450 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 31, some 51, 385928, [src_27], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 52, some 130, 385928, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2351 2428 book_m8450 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 25, some 82, 514571, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 83, some 152, 514571, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m8450 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 21, some 168, 643214, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 169, some 178, 643214, [src_119], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2428 book_m8450 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m8450 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 58, 257285, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 59, some 70, 257285, [src_0], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m8450 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 31, some 40, 385928, [src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 41, some 56, 385928, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 57, some 72, 385928, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2428 book_m8450 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 25, some 35, 514571, [src_112], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 48, 514571, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 74, 514571, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 75, some 76, 514571, [src_122], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2351 2428 book_m8450 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m8450 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 40, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 41, some 42, 257285, [src_123], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m8450 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 30, some 34, 385928, [src_24, src_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 42, 385928, [src_28, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m8450 950 := by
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

def book_m8800 : JointLedger.Book := ⟨190153539399179041, 8800, 93621852930000, 1931946740425⟩
namespace Book_m8800
theorem band0_a1 : Tail 2351 2428 book_m8800 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2428 book_m8800 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2428 book_m8800 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2428 book_m8800 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2428 book_m8800 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2428 book_m8800 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2428 book_m8800 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2428 book_m8800 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2428 book_m8800 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257285, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2428 book_m8800 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 31, some 205, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 206, some 276, 385928, [src_11], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2428 book_m8800 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 25, some 305, 514571, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 306, some 386, 514571, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2428 book_m8800 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 21, some 550, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 551, some 584, 643214, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2428 book_m8800 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 19, some 800, 771857, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 801, some 994, 771857, [src_127], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2428 book_m8800 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 17, some 1015, 900500, [src_128], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 1016, some 2158, 900500, [src_129], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2428 book_m8800 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2428 book_m8800 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2428 book_m8800 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 31, some 139, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 140, some 216, 385928, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2428 book_m8800 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 25, some 217, 514571, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 218, some 284, 514571, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2428 book_m8800 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 21, some 386, 643214, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide))))
theorem band2_a6 : Tail 2351 2428 book_m8800 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 19, some 560, 771857, [src_130], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide))))
theorem band3_a1 : Tail 2351 2428 book_m8800 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2428 book_m8800 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 93, 257285, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 94, some 114, 257285, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2428 book_m8800 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 31, some 55, 385928, [src_27], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 56, some 130, 385928, [src_29], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2351 2428 book_m8800 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 25, some 89, 514571, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 90, some 152, 514571, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2428 book_m8800 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 22, some 178, 643214, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide))))
theorem band4_a1 : Tail 2351 2428 book_m8800 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2428 book_m8800 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 59, 257285, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 60, some 70, 257285, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2428 book_m8800 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 31, some 41, 385928, [src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 42, some 59, 385928, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 60, some 72, 385928, [src_76, src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2428 book_m8800 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 25⟩ 25 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 26, some 37, 514571, [src_132], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 38, some 51, 514571, [src_6], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 76, 514571, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))
theorem band5_a1 : Tail 2351 2428 book_m8800 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2428 book_m8800 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 40, 257285, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 41, some 42, 257285, [src_123], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2428 book_m8800 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 31, some 38, 385928, [src_26, src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 39, some 42, 385928, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2428 book_m8800 950 := by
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

end

-- merged module: Band2351_MergeBook
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6976.Band2351.MergeBook
open B2351
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open B2351.Research6969
open B2351.Lower6960.Far6969RescueGeometry (Model Family)
open Koala6976.Band2351.MergeBookRoutes
open scoped Classical

private theorem small_m5800 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m5800 24 = true := by decide +kernel
private theorem small_m6600 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m6600 24 = true := by decide +kernel
private theorem small_m7200 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m7200 24 = true := by decide +kernel
private theorem small_m7550 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m7550 24 = true := by decide +kernel
private theorem small_m7850 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m7850 24 = true := by decide +kernel
private theorem small_m8150 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m8150 24 = true := by decide +kernel
private theorem small_m8450 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m8450 24 = true := by decide +kernel
private theorem small_m8800 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m8800 24 = true := by decide +kernel

theorem count_m5800 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m5800.fee book_m5800.ordinateCredit
      book_m5800.seedCredit 950 book_m5800.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m5800.catalogue small_m5800 (by decide) F Crt P lo hi noPole res

theorem count_m6600 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m6600.fee book_m6600.ordinateCredit
      book_m6600.seedCredit 950 book_m6600.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m6600.catalogue small_m6600 (by decide) F Crt P lo hi noPole res

theorem count_m7200 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m7200.fee book_m7200.ordinateCredit
      book_m7200.seedCredit 950 book_m7200.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m7200.catalogue small_m7200 (by decide) F Crt P lo hi noPole res

theorem count_m7550 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m7550.fee book_m7550.ordinateCredit
      book_m7550.seedCredit 950 book_m7550.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m7550.catalogue small_m7550 (by decide) F Crt P lo hi noPole res

theorem count_m7850 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m7850.fee book_m7850.ordinateCredit
      book_m7850.seedCredit 950 book_m7850.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m7850.catalogue small_m7850 (by decide) F Crt P lo hi noPole res

theorem count_m8150 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m8150.fee book_m8150.ordinateCredit
      book_m8150.seedCredit 950 book_m8150.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m8150.catalogue small_m8150 (by decide) F Crt P lo hi noPole res

theorem count_m8450 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m8450.fee book_m8450.ordinateCredit
      book_m8450.seedCredit 950 book_m8450.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m8450.catalogue small_m8450 (by decide) F Crt P lo hi noPole res

theorem count_m8800 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m8800.fee book_m8800.ordinateCredit
      book_m8800.seedCredit 950 book_m8800.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m8800.catalogue small_m8800 (by decide) F Crt P lo hi noPole res

end
end Koala6976.Band2351.MergeBook

end
