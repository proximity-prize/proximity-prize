import ProximityPrize.SubmissionLower.Band2371_OrdSources
import ProximityPrize.SubmissionLower.Band2371_L1RP1
import ProximityPrize.SubmissionLower.Band2371_L1RP2
import ProximityPrize.SubmissionLower.Band2371_L1RP3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6977.Band2371.OrdRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6977.Band2371.OrdinaryCell (Row)
open Koala6977.Band2371.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6977.Band2371.OrdSources

def book_ord_m0_o0 : Book := ⟨212950000000000000, 3836, 99650000000000, 1932500000000⟩

namespace Book_ord_m0_o0
theorem band0_a1 : Tail 2371 2428 book_ord_m0_o0 268 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_ord_m0_o0 268 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_ord_m0_o0 268 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_ord_m0_o0 268 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_ord_m0_o0 268 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_ord_m0_o0 268 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_ord_m0_o0 268 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_ord_m0_o0 268 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_ord_m0_o0 268 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 52, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 53, some 210, 257285, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_ord_m0_o0 268 26 26 11 3 0 :=
  (join (plain ⟨26, 26, 11, 3, 0, some 29, 385928, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 30, some 290, 385928, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2371 2428 book_ord_m0_o0 268 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 21, some 392, 514571, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2371 2428 book_ord_m0_o0 268 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 18, some 602, 643214, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2371 2428 book_ord_m0_o0 268 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 15, some 1026, 771857, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide))))
theorem band1_a7 : Tail 2371 2428 book_ord_m0_o0 268 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 12⟩ 12 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 13, some 2264, 900500, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))
theorem band2_a1 : Tail 2371 2428 book_ord_m0_o0 268 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_ord_m0_o0 268 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 51, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 52, some 176, 257285, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_ord_m0_o0 268 27 29 11 3 0 :=
  (join (plain ⟨27, 29, 11, 3, 0, some 29, 385928, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 30, some 218, 385928, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide))))
theorem band2_a4 : Tail 2371 2428 book_ord_m0_o0 268 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 21, some 292, 514571, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2371 2428 book_ord_m0_o0 268 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 18, some 392, 643214, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide))))
theorem band2_a6 : Tail 2371 2428 book_ord_m0_o0 268 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 15, some 574, 771857, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide))))
theorem band3_a1 : Tail 2371 2428 book_ord_m0_o0 268 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_ord_m0_o0 268 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 50, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 51, some 116, 257285, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide))))
theorem band3_a3 : Tail 2371 2428 book_ord_m0_o0 268 30 37 11 3 0 :=
  (join (plain ⟨30, 37, 11, 3, 0, some 29, 385928, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 33, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 34, some 57, 385928, [src_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 58, some 136, 385928, [src_13], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_ord_m0_o0 268 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 21, some 26, 514571, [src_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 27, some 58, 514571, [src_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 59, some 154, 514571, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide))))))
theorem band3_a5 : Tail 2371 2428 book_ord_m0_o0 268 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 18, some 98, 643214, [src_24], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 99, some 186, 643214, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_ord_m0_o0 268 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_ord_m0_o0 268 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 47, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 48, some 68, 257285, [src_30, src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 69, some 70, 257285, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_ord_m0_o0 268 38 59 12 3 0 :=
  (join (plain ⟨38, 59, 12, 3, 0, some 29, 385928, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 33, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 34, some 41, 385928, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 42, some 51, 385928, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 52, some 64, 385928, [src_37, src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 65, some 72, 385928, [src_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2371 2428 book_ord_m0_o0 268 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 21, some 26, 514571, [src_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 27, some 32, 514571, [src_19], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 33, some 38, 514571, [src_40], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 39, some 44, 514571, [src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 48, 514571, [src_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 52, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 53, some 65, 514571, [src_48, src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 66, some 78, 514571, [src_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))))))
theorem band5_a1 : Tail 2371 2428 book_ord_m0_o0 268 60 268 15 1 0 :=
  (join (plain ⟨60, 268, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 268, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_ord_m0_o0 268 60 268 15 2 0 :=
  (join (plain ⟨60, 268, 15, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 268, 15, 2, 37, some 42, 257285, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 268, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide))))
theorem band5_a3 : Tail 2371 2428 book_ord_m0_o0 268 60 268 15 3 0 :=
  (join (plain ⟨60, 268, 15, 3, 0, some 27, 385928, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 268, 15, 3, 28, some 28, 385928, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 268, 15, 3, 29, some 29, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 268, 15, 3, 30, some 31, 385928, [src_1, src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 268, 15, 3, 32, some 34, 385928, [src_55, src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 268, 15, 3, 35, some 38, 385928, [src_57, src_58], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 268, 15, 3, 39, some 42, 385928, [src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 268, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_ord_m0_o0 268 := by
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
end Book_ord_m0_o0

end Koala6977.Band2371.OrdRoutes
