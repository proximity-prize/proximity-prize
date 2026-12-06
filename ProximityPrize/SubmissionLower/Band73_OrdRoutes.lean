import ProximityPrize.SubmissionLower.Band73_OrdSources
import ProximityPrize.SubmissionLower.Band73_L1RP1
import ProximityPrize.SubmissionLower.Band73_L1RP2
import ProximityPrize.SubmissionLower.Band73_L1RP3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6972.Band2283.OrdRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6972.Band2283.OrdinaryCell (Row)
open Koala6972.Band2283.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6972.Band2283.OrdSources

def book_ord_m3970_o65 : Book := ⟨203539000000000000, 3970, 65000000000000, 1790000000000⟩
def book_ord_m4310_o66 : Book := ⟨203014000000000000, 4310, 66000000000000, 1870000000000⟩
def book_ord_m4840_o68 : Book := ⟨201705000000000000, 4840, 68000000000000, 2060000000000⟩
def book_ord_m5130_o69 : Book := ⟨202140000000000000, 5130, 69000000000000, 2140000000000⟩

namespace Book_ord_m3970_o65
theorem band0_a1 : Tail 2292 2371 book_ord_m3970_o65 302 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_ord_m3970_o65 302 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_ord_m3970_o65 302 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_ord_m3970_o65 302 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_ord_m3970_o65 302 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_ord_m3970_o65 302 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_ord_m3970_o65 302 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_ord_m3970_o65 302 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_ord_m3970_o65 302 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 50, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 51, some 210, 257399, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_ord_m3970_o65 302 26 26 11 3 0 :=
  (join (plain ⟨26, 26, 11, 3, 0, some 28, 386099, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 29, some 280, 386099, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2292 2371 book_ord_m3970_o65 302 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 394, 514799, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2292 2371 book_ord_m3970_o65 302 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 596, 643499, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2292 2371 book_ord_m3970_o65 302 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 1026, 772199, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide))))
theorem band1_a7 : Tail 2292 2371 book_ord_m3970_o65 302 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 13⟩ 13 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 14, some 2278, 900899, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))
theorem band2_a1 : Tail 2292 2371 book_ord_m3970_o65 302 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_ord_m3970_o65 302 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 50, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 51, some 172, 257399, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_ord_m3970_o65 302 27 29 11 3 0 :=
  (join (plain ⟨27, 29, 11, 3, 0, some 28, 386099, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 29, some 218, 386099, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide))))
theorem band2_a4 : Tail 2292 2371 book_ord_m3970_o65 302 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 286, 514799, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2292 2371 book_ord_m3970_o65 302 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 392, 643499, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide))))
theorem band2_a6 : Tail 2292 2371 book_ord_m3970_o65 302 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 576, 772199, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide))))
theorem band3_a1 : Tail 2292 2371 book_ord_m3970_o65 302 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_ord_m3970_o65 302 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 48, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 49, some 114, 257399, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide))))
theorem band3_a3 : Tail 2292 2371 book_ord_m3970_o65 302 30 37 11 3 0 :=
  (join (plain ⟨30, 37, 11, 3, 0, some 28, 386099, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 29, some 33, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 34, some 62, 386099, [src_13], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 63, some 132, 386099, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_ord_m3970_o65 302 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 38, 514799, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 39, some 154, 514799, [src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_ord_m3970_o65 302 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 106, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 107, some 182, 643499, [src_27], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_ord_m3970_o65 302 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_ord_m3970_o65 302 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 45, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 46, some 66, 257399, [src_28, src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 67, some 70, 257399, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_ord_m3970_o65 302 38 59 12 3 0 :=
  (join (plain ⟨38, 59, 12, 3, 0, some 27, 386099, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 36, 386099, [src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 37, some 47, 386099, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 48, some 56, 386099, [src_39], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 57, some 72, 386099, [src_41, src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2292 2371 book_ord_m3970_o65 302 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 28, 514799, [src_18], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 29, some 35, 514799, [src_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 42, 514799, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 47, 514799, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 52, 514799, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 53, some 71, 514799, [src_54, src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 72, some 76, 514799, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))))
theorem band5_a1 : Tail 2292 2371 book_ord_m3970_o65 302 60 302 15 1 0 :=
  (join (plain ⟨60, 302, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_ord_m3970_o65 302 60 302 15 2 0 :=
  (join (plain ⟨60, 302, 15, 2, 0, some 33, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 302, 15, 2, 34, some 42, 257399, [src_57, src_58], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide))))
theorem band5_a3 : Tail 2292 2371 book_ord_m3970_o65 302 60 302 15 3 0 :=
  (grade_split (middle := 80) (join (plain ⟨60, 79, 15, 3, 0, some 27, 386099, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 30, some 33, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 34, some 40, 386099, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 41, some 42, 386099, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 79, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))) (grade_split (middle := 100) (join (plain ⟨80, 99, 15, 3, 0, some 27, 386099, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 30, some 32, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 33, some 37, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 38, some 42, 386099, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨80, 99, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))) (grade_split (middle := 161) (join (order2_small ⟨100, 160, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨100, 160, 15, 3, 28, some 28, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 29, some 30, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨100, 160, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (join (order2_small ⟨161, 302, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨161, 302, 15, 3, 29, some 30, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨161, 302, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_ord_m3970_o65 302 := by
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
end Book_ord_m3970_o65

namespace Book_ord_m4310_o66
theorem band0_a1 : Tail 2292 2371 book_ord_m4310_o66 302 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_ord_m4310_o66 302 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_ord_m4310_o66 302 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_ord_m4310_o66 302 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_ord_m4310_o66 302 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_ord_m4310_o66 302 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_ord_m4310_o66 302 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_ord_m4310_o66 302 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_ord_m4310_o66 302 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 48, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 49, some 210, 257399, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_ord_m4310_o66 302 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 27, some 280, 386099, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2292 2371 book_ord_m4310_o66 302 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 394, 514799, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2292 2371 book_ord_m4310_o66 302 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 596, 643499, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2292 2371 book_ord_m4310_o66 302 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 1026, 772199, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide))))
theorem band1_a7 : Tail 2292 2371 book_ord_m4310_o66 302 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 13⟩ 13 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 14, some 2278, 900899, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))
theorem band2_a1 : Tail 2292 2371 book_ord_m4310_o66 302 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_ord_m4310_o66 302 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 47, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 48, some 172, 257399, [src_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_ord_m4310_o66 302 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 27, some 218, 386099, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide))))
theorem band2_a4 : Tail 2292 2371 book_ord_m4310_o66 302 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 286, 514799, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2292 2371 book_ord_m4310_o66 302 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 392, 643499, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide))))
theorem band2_a6 : Tail 2292 2371 book_ord_m4310_o66 302 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 576, 772199, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide))))
theorem band3_a1 : Tail 2292 2371 book_ord_m4310_o66 302 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_ord_m4310_o66 302 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 46, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 47, some 114, 257399, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide))))
theorem band3_a3 : Tail 2292 2371 book_ord_m4310_o66 302 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 27, some 28, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 29, some 33, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 34, some 62, 386099, [src_13], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 63, some 132, 386099, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2292 2371 book_ord_m4310_o66 302 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 38, 514799, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 39, some 154, 514799, [src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_ord_m4310_o66 302 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 107, 643499, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 108, some 182, 643499, [src_27], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_ord_m4310_o66 302 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_ord_m4310_o66 302 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 43, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 44, some 63, 257399, [src_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 64, some 70, 257399, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_ord_m4310_o66 302 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 27, some 27, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 36, 386099, [src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 37, some 47, 386099, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 48, some 56, 386099, [src_39], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 57, some 72, 386099, [src_41, src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))))
theorem band4_a4 : Tail 2292 2371 book_ord_m4310_o66 302 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 28, 514799, [src_18], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 29, some 35, 514799, [src_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 42, 514799, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 47, 514799, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 52, 514799, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 53, some 71, 514799, [src_54, src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 72, some 76, 514799, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))))
theorem band5_a1 : Tail 2292 2371 book_ord_m4310_o66 302 60 302 15 1 0 :=
  (join (plain ⟨60, 302, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_ord_m4310_o66 302 60 302 15 2 0 :=
  (join (plain ⟨60, 302, 15, 2, 0, some 32, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 302, 15, 2, 33, some 42, 257399, [src_57, src_58], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide))))
theorem band5_a3 : Tail 2292 2371 book_ord_m4310_o66 302 60 302 15 3 0 :=
  (grade_split (middle := 80) (join (order2_small ⟨60, 79, 15, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 79, 15, 3, 27, some 27, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 30, some 33, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 34, some 40, 386099, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 41, some 42, 386099, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 79, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (grade_split (middle := 100) (join (order2_small ⟨80, 99, 15, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨80, 99, 15, 3, 27, some 27, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 30, some 32, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 33, some 37, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 38, some 42, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨80, 99, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (grade_split (middle := 161) (join (order2_small ⟨100, 160, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨100, 160, 15, 3, 28, some 28, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 29, some 30, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨100, 160, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (join (order2_small ⟨161, 302, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨161, 302, 15, 3, 29, some 30, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨161, 302, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_ord_m4310_o66 302 := by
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
end Book_ord_m4310_o66

namespace Book_ord_m4840_o68
theorem band0_a1 : Tail 2292 2371 book_ord_m4840_o68 302 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_ord_m4840_o68 302 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_ord_m4840_o68 302 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_ord_m4840_o68 302 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_ord_m4840_o68 302 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_ord_m4840_o68 302 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_ord_m4840_o68 302 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_ord_m4840_o68 302 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_ord_m4840_o68 302 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 44, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 45, some 210, 257399, [src_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_ord_m4840_o68 302 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 27, some 280, 386099, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2292 2371 book_ord_m4840_o68 302 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 394, 514799, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2292 2371 book_ord_m4840_o68 302 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 18, some 596, 643499, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2292 2371 book_ord_m4840_o68 302 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 1026, 772199, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide))))
theorem band1_a7 : Tail 2292 2371 book_ord_m4840_o68 302 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 13⟩ 13 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 14, some 2278, 900899, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))
theorem band2_a1 : Tail 2292 2371 book_ord_m4840_o68 302 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_ord_m4840_o68 302 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 44, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 45, some 172, 257399, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_ord_m4840_o68 302 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 27, some 41, 386099, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 42, some 218, 386099, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_ord_m4840_o68 302 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 125, 514799, [src_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 126, some 286, 514799, [src_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_ord_m4840_o68 302 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 18, some 254, 643499, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 255, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_ord_m4840_o68 302 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 398, 772199, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 399, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_ord_m4840_o68 302 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_ord_m4840_o68 302 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 43, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 44, some 114, 257399, [src_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide))))
theorem band3_a3 : Tail 2292 2371 book_ord_m4840_o68 302 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 27, some 28, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 29, some 33, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 34, some 62, 386099, [src_13], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 63, some 132, 386099, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2292 2371 book_ord_m4840_o68 302 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 38, 514799, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 39, some 154, 514799, [src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_ord_m4840_o68 302 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 18, some 102, 643499, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 103, some 182, 643499, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_ord_m4840_o68 302 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_ord_m4840_o68 302 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 41, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 42, some 62, 257399, [src_89], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 63, some 70, 257399, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_ord_m4840_o68 302 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 27, some 28, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 29, some 32, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 33, some 40, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 41, some 51, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 52, some 72, 386099, [src_92, src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2292 2371 book_ord_m4840_o68 302 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 28, 514799, [src_18], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 29, some 35, 514799, [src_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 42, 514799, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 47, 514799, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 51, 514799, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 60, 514799, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 61, some 76, 514799, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))))
theorem band5_a1 : Tail 2292 2371 book_ord_m4840_o68 302 60 302 15 1 0 :=
  (join (plain ⟨60, 302, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_ord_m4840_o68 302 60 302 15 2 0 :=
  (join (plain ⟨60, 302, 15, 2, 0, some 31, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 302, 15, 2, 32, some 37, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 302, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_ord_m4840_o68 302 60 302 15 3 0 :=
  (grade_split (middle := 80) (join (order2_small ⟨60, 79, 15, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 79, 15, 3, 27, some 27, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 30, some 33, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 34, some 40, 386099, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 41, some 42, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 79, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (grade_split (middle := 100) (join (order2_small ⟨80, 99, 15, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨80, 99, 15, 3, 27, some 27, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 30, some 32, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 33, some 37, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 38, some 42, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨80, 99, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (grade_split (middle := 161) (join (order2_small ⟨100, 160, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨100, 160, 15, 3, 28, some 28, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 29, some 30, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨100, 160, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (join (order2_small ⟨161, 302, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨161, 302, 15, 3, 29, some 30, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨161, 302, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_ord_m4840_o68 302 := by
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
end Book_ord_m4840_o68

namespace Book_ord_m5130_o69
theorem band0_a1 : Tail 2292 2371 book_ord_m5130_o69 302 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_ord_m5130_o69 302 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_ord_m5130_o69 302 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_ord_m5130_o69 302 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_ord_m5130_o69 302 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_ord_m5130_o69 302 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_ord_m5130_o69 302 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_ord_m5130_o69 302 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_ord_m5130_o69 302 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 43, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 44, some 210, 257399, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_ord_m5130_o69 302 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 27, some 280, 386099, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2292 2371 book_ord_m5130_o69 302 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 394, 514799, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2292 2371 book_ord_m5130_o69 302 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 18, some 596, 643499, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2292 2371 book_ord_m5130_o69 302 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 1026, 772199, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide))))
theorem band1_a7 : Tail 2292 2371 book_ord_m5130_o69 302 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 13⟩ 13 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 14, some 2278, 900899, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))
theorem band2_a1 : Tail 2292 2371 book_ord_m5130_o69 302 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_ord_m5130_o69 302 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 42, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 43, some 172, 257399, [src_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_ord_m5130_o69 302 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 27, some 41, 386099, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 42, some 218, 386099, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_ord_m5130_o69 302 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 125, 514799, [src_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 126, some 286, 514799, [src_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_ord_m5130_o69 302 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 18, some 254, 643499, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 255, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_ord_m5130_o69 302 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 398, 772199, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 399, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_ord_m5130_o69 302 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_ord_m5130_o69 302 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 41, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 42, some 103, 257399, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 104, some 114, 257399, [src_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_ord_m5130_o69 302 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 27, some 28, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 29, some 33, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 34, some 62, 386099, [src_13], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 63, some 132, 386099, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2292 2371 book_ord_m5130_o69 302 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 37, 514799, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 38, some 140, 514799, [src_100], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 141, some 154, 514799, [src_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide))))))
theorem band3_a5 : Tail 2292 2371 book_ord_m5130_o69 302 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 18, some 102, 643499, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 103, some 182, 643499, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_ord_m5130_o69 302 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_ord_m5130_o69 302 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 40, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 41, some 60, 257399, [src_102], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 61, some 70, 257399, [src_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_ord_m5130_o69 302 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 27, some 28, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 29, some 32, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 33, some 40, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 41, some 51, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 52, some 72, 386099, [src_92, src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2292 2371 book_ord_m5130_o69 302 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 28, 514799, [src_18], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 29, some 35, 514799, [src_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 42, 514799, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 47, 514799, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 51, 514799, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 60, 514799, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 61, some 76, 514799, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))))
theorem band5_a1 : Tail 2292 2371 book_ord_m5130_o69 302 60 302 15 1 0 :=
  (join (plain ⟨60, 302, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_ord_m5130_o69 302 60 302 15 2 0 :=
  (join (plain ⟨60, 302, 15, 2, 0, some 31, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 302, 15, 2, 32, some 36, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 302, 15, 2, 37, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 302, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_ord_m5130_o69 302 60 302 15 3 0 :=
  (grade_split (middle := 80) (join (order2_small ⟨60, 79, 15, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 79, 15, 3, 27, some 27, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 30, some 33, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 34, some 40, 386099, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 41, some 42, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 79, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (grade_split (middle := 100) (join (order2_small ⟨80, 99, 15, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨80, 99, 15, 3, 27, some 27, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 30, some 32, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 33, some 37, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 38, some 42, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨80, 99, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (grade_split (middle := 161) (join (order2_small ⟨100, 160, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨100, 160, 15, 3, 28, some 28, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 29, some 30, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨100, 160, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (join (order2_small ⟨161, 302, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨161, 302, 15, 3, 29, some 30, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 302, 15, 3, 38, some 42, 386099, [src_65, src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨161, 302, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_ord_m5130_o69 302 := by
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
end Book_ord_m5130_o69

end Koala6972.Band2283.OrdRoutes
