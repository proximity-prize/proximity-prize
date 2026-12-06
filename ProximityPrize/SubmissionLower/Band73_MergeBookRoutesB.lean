import ProximityPrize.SubmissionLower.Band73_OrdSources
import ProximityPrize.SubmissionLower.Band73_L1RP1
import ProximityPrize.SubmissionLower.Band73_L1RP2
import ProximityPrize.SubmissionLower.Band73_L1RP3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6972.Band2283.MergeBookRoutesB
open _root_.Research6969
open JointLedger (Book)
open Koala6972.Band2283.OrdinaryCell (Row)
open Koala6972.Band2283.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6972.Band2283.OrdSources

def book_m6800_o69 : Book := ⟨200017000000000000, 6800, 69000000000000, 2140000000000⟩
def book_m6930_o69 : Book := ⟨198518000000000000, 6930, 69000000000000, 2140000000000⟩
def book_m6960_o69 : Book := ⟨198466000000000000, 6960, 69000000000000, 2140000000000⟩
def book_m6990_o69 : Book := ⟨198466000000000000, 6990, 69000000000000, 2140000000000⟩
def book_m7050_o69 : Book := ⟨197845000000000000, 7050, 69000000000000, 2140000000000⟩
def book_m7100_o69 : Book := ⟨197224000000000000, 7100, 69000000000000, 2140000000000⟩
def book_m7150_o69 : Book := ⟨196618000000000000, 7150, 69000000000000, 2140000000000⟩
def book_m7200_o69 : Book := ⟨196273000000000000, 7200, 69000000000000, 2140000000000⟩
def book_m7250_o69 : Book := ⟨195707000000000000, 7250, 69000000000000, 2140000000000⟩
def book_m7400_o69 : Book := ⟨194024000000000000, 7400, 69000000000000, 2140000000000⟩
def book_m7510_o69 : Book := ⟨192907000000000000, 7510, 69000000000000, 2140000000000⟩
def book_m7550_o69 : Book := ⟨192342000000000000, 7550, 69000000000000, 2140000000000⟩
def book_m7640_o69 : Book := ⟨194452000000000000, 7640, 69000000000000, 2140000000000⟩
def book_m7700_o69 : Book := ⟨191701000000000000, 7700, 69000000000000, 2140000000000⟩
def book_m7740_o69 : Book := ⟨191680000000000000, 7740, 69000000000000, 2140000000000⟩
def book_m7850_o69 : Book := ⟨191817000000000000, 7850, 69000000000000, 2140000000000⟩
def book_m8000_o69 : Book := ⟨190742000000000000, 8000, 69000000000000, 2140000000000⟩
def book_m8600_o69 : Book := ⟨185028000000000000, 8600, 69000000000000, 2140000000000⟩

namespace Book_m6800_o69
theorem band0_a1 : Tail 2292 2371 book_m6800_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m6800_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m6800_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m6800_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m6800_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m6800_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m6800_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m6800_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m6800_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m6800_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 96, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 97, some 280, 386099, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m6800_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 205, 514799, [src_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 206, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m6800_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 393, 643499, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 394, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m6800_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 587, 772199, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 588, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m6800_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 759, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 760, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m6800_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m6800_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 166, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 167, some 172, 257399, [src_127], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2292 2371 book_m6800_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 61, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 62, some 218, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m6800_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 134, 514799, [src_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 135, some 286, 514799, [src_128], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m6800_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 274, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 275, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m6800_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 420, 772199, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 421, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m6800_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m6800_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 36, some 57, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 58, some 114, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m6800_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 31, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 32, some 47, 386099, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 48, some 132, 386099, [src_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m6800_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 42, 514799, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 43, some 154, 514799, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m6800_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 114, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 115, some 182, 643499, [src_204], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m6800_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m6800_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 34, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 35, some 52, 257399, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 53, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m6800_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 31, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 32, some 39, 386099, [src_109], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 40, some 51, 386099, [src_132], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 52, some 72, 386099, [src_92, src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m6800_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 29, 514799, [src_18], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 30, some 37, 514799, [src_133], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 38, some 44, 514799, [src_202], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 49, 514799, [src_203], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 50, some 59, 514799, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 60, some 76, 514799, [src_119], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))))
theorem band5_a1 : Tail 2292 2371 book_m6800_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m6800_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m6800_o69 950 60 950 15 3 0 :=
  (grade_split (middle := 80) (join (order2_small ⟨60, 79, 15, 3, 0, some 26⟩ 26 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 79, 15, 3, 27, some 28, 386099, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 29, some 32, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 33, some 39, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 79, 15, 3, 40, some 42, 386099, [src_208], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 79, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))) (grade_split (middle := 100) (join (order2_small ⟨80, 99, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨80, 99, 15, 3, 28, some 29, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 30, some 32, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 33, some 38, 386099, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨80, 99, 15, 3, 39, some 42, 386099, [src_209], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨80, 99, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))) (grade_split (middle := 161) (join (order2_small ⟨100, 160, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨100, 160, 15, 3, 28, some 28, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 29, some 30, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨100, 160, 15, 3, 38, some 42, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨100, 160, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))) (join (order2_small ⟨161, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨161, 950, 15, 3, 29, some 30, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 950, 15, 3, 31, some 33, 386099, [src_62, src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 950, 15, 3, 34, some 37, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨161, 950, 15, 3, 38, some 42, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨161, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m6800_o69 950 := by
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
end Book_m6800_o69

namespace Book_m6930_o69
theorem band0_a1 : Tail 2292 2371 book_m6930_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m6930_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m6930_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m6930_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m6930_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m6930_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m6930_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m6930_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m6930_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m6930_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 98, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 99, some 280, 386099, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m6930_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 211, 514799, [src_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 212, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m6930_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 403, 643499, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 404, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m6930_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 607, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 608, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m6930_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 776, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 777, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m6930_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m6930_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m6930_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 63, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 64, some 218, 386099, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m6930_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 144, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 145, some 286, 514799, [src_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m6930_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 281, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 282, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m6930_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 436, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 437, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m6930_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m6930_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 36, some 58, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 59, some 114, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m6930_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 32, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 33, some 58, 386099, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 59, some 132, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m6930_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 51, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 52, some 154, 514799, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m6930_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 118, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 119, some 182, 643499, [src_204], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m6930_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m6930_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 34, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 35, some 52, 257399, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 53, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m6930_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 31, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 32, some 39, 386099, [src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 40, some 51, 386099, [src_132], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 52, some 72, 386099, [src_92, src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m6930_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 38, 514799, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 39, some 46, 514799, [src_205], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 47, some 54, 514799, [src_206], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 55, some 76, 514799, [src_190, src_191], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m6930_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m6930_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 35, 257399, [src_96, src_157], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 36, some 42, 257399, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m6930_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 35, 386099, [src_62, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 41, 386099, [src_146, src_151], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m6930_o69 950 := by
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
end Book_m6930_o69

namespace Book_m6960_o69
theorem band0_a1 : Tail 2292 2371 book_m6960_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m6960_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m6960_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m6960_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m6960_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m6960_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m6960_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m6960_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m6960_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m6960_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 99, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 100, some 280, 386099, [src_212], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m6960_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 218, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 219, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m6960_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 405, 643499, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 406, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m6960_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 610, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 611, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m6960_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 780, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 781, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m6960_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m6960_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m6960_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 64, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 65, some 218, 386099, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m6960_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 145, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 146, some 286, 514799, [src_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m6960_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 282, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 283, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m6960_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 439, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 440, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m6960_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m6960_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 36, some 58, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 59, some 114, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m6960_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 32, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 33, some 59, 386099, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 60, some 132, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m6960_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 51, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 52, some 154, 514799, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m6960_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 119, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 120, some 182, 643499, [src_204], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m6960_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m6960_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 34, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 35, some 53, 257399, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 54, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m6960_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 31, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 32, some 39, 386099, [src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 40, some 51, 386099, [src_132], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 52, some 72, 386099, [src_92, src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m6960_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 38, 514799, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 39, some 46, 514799, [src_205], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 47, some 54, 514799, [src_206], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 55, some 76, 514799, [src_190, src_191], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m6960_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m6960_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m6960_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 35, 386099, [src_62, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 41, 386099, [src_146, src_151], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m6960_o69 950 := by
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
end Book_m6960_o69

namespace Book_m6990_o69
theorem band0_a1 : Tail 2292 2371 book_m6990_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m6990_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m6990_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m6990_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m6990_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m6990_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m6990_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m6990_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m6990_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m6990_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 100, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 101, some 280, 386099, [src_149], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m6990_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 220, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 221, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m6990_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 408, 643499, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 409, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m6990_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 614, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 615, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m6990_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 784, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 785, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m6990_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m6990_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m6990_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 64, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 65, some 218, 386099, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m6990_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 146, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 147, some 286, 514799, [src_150], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m6990_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 284, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 285, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m6990_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 441, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 442, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m6990_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m6990_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 36, some 58, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 59, some 114, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m6990_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 32, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 33, some 59, 386099, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 60, some 132, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m6990_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 52, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 53, some 154, 514799, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m6990_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 120, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 121, some 182, 643499, [src_139], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m6990_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m6990_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 34, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 35, some 53, 257399, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 54, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m6990_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 31, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 32, some 39, 386099, [src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 40, some 51, 386099, [src_132], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 52, some 72, 386099, [src_92, src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m6990_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 38, 514799, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 39, some 46, 514799, [src_205], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 47, some 55, 514799, [src_206], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 56, some 76, 514799, [src_198], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m6990_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m6990_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m6990_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 29, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 32, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 37, 386099, [src_147, src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m6990_o69 950 := by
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
end Book_m6990_o69

namespace Book_m7050_o69
theorem band0_a1 : Tail 2292 2371 book_m7050_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7050_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7050_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7050_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7050_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7050_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7050_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7050_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7050_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7050_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 101, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 102, some 280, 386099, [src_149], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7050_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 223, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 224, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7050_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 413, 643499, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 414, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7050_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 620, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 621, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7050_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 792, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 793, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7050_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7050_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7050_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 65, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 66, some 218, 386099, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7050_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 148, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 149, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7050_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 288, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 289, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7050_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 446, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 447, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7050_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7050_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 64, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 65, some 114, 257399, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7050_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 32, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 33, some 60, 386099, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 61, some 132, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7050_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 53, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 54, some 154, 514799, [src_207], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7050_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 122, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 123, some 182, 643499, [src_139], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7050_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7050_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 54, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 55, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7050_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 31, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 32, some 40, 386099, [src_109], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 41, some 53, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 54, some 65, 386099, [src_141, src_142], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 66, some 72, 386099, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2292 2371 book_m7050_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514799, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 47, 514799, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 58, 514799, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 59, some 76, 514799, [src_119], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7050_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7050_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7050_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 29, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 32, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 37, 386099, [src_147, src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7050_o69 950 := by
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
end Book_m7050_o69

namespace Book_m7100_o69
theorem band0_a1 : Tail 2292 2371 book_m7100_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7100_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7100_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7100_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7100_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7100_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7100_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7100_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7100_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7100_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 102, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 103, some 280, 386099, [src_149], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7100_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 225, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 226, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7100_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 416, 643499, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 417, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7100_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 625, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 626, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7100_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 798, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 799, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7100_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7100_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7100_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 66, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 67, some 218, 386099, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7100_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 150, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 151, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7100_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 290, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 291, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7100_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 450, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 451, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7100_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7100_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 65, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 66, some 114, 257399, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7100_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 32, 386099, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 33, some 61, 386099, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 62, some 132, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7100_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 54, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 55, some 154, 514799, [src_191], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7100_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 123, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 124, some 182, 643499, [src_139], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7100_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7100_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7100_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 34, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 45, 386099, [src_145], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 46, some 57, 386099, [src_153], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 58, some 72, 386099, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m7100_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 40, 514799, [src_154], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 41, some 48, 514799, [src_155], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 61, 514799, [src_156], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 62, some 76, 514799, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7100_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7100_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257399, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7100_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 29, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 32, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 36, 386099, [src_147, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 37, some 42, 386099, [src_65, src_36], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7100_o69 950 := by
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
end Book_m7100_o69

namespace Book_m7150_o69
theorem band0_a1 : Tail 2292 2371 book_m7150_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7150_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7150_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7150_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7150_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7150_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7150_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7150_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7150_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7150_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 104, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 105, some 280, 386099, [src_149], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7150_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 228, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 229, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7150_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 421, 643499, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 422, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7150_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 632, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 633, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7150_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 806, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 807, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7150_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7150_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7150_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 67, 386099, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 68, some 218, 386099, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7150_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 152, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 153, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7150_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 293, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 294, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7150_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 455, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 456, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7150_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7150_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 66, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 67, some 114, 257399, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7150_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 35, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 94, 386099, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 95, some 132, 386099, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7150_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 55, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 56, some 154, 514799, [src_199], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7150_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 125, 643499, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 126, some 182, 643499, [src_139], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7150_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7150_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7150_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 34, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 45, 386099, [src_145], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 46, some 57, 386099, [src_153], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 58, some 72, 386099, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m7150_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 40, 514799, [src_154], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 41, some 48, 514799, [src_155], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 62, 514799, [src_156], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 63, some 76, 514799, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7150_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7150_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257399, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7150_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 29, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 32, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 36, 386099, [src_147, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 37, some 42, 386099, [src_65, src_169], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7150_o69 950 := by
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
end Book_m7150_o69

namespace Book_m7200_o69
theorem band0_a1 : Tail 2292 2371 book_m7200_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7200_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7200_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7200_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7200_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7200_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7200_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7200_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7200_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7200_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 126, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 127, some 280, 386099, [src_159], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7200_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 230, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 231, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7200_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 434, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 435, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7200_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 636, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 637, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7200_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 812, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 813, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7200_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7200_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7200_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 85, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 86, some 218, 386099, [src_161], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7200_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 153, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 154, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7200_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 302, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 303, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7200_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 459, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 460, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7200_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7200_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 67, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 68, some 114, 257399, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7200_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 35, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 95, 386099, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 96, some 132, 386099, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7200_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 56, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 57, some 154, 514799, [src_199], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7200_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 130, 643499, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 131, some 182, 643499, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7200_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7200_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7200_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 34, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 46, 386099, [src_145], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 47, some 58, 386099, [src_164], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 59, some 72, 386099, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m7200_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 40, 514799, [src_154], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 41, some 48, 514799, [src_155], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 62, 514799, [src_156], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 63, some 76, 514799, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7200_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7200_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257399, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7200_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 29, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 32, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 36, 386099, [src_147, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 37, some 42, 386099, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7200_o69 950 := by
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
end Book_m7200_o69

namespace Book_m7250_o69
theorem band0_a1 : Tail 2292 2371 book_m7250_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7250_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7250_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7250_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7250_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7250_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7250_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7250_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7250_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7250_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 128, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 129, some 280, 386099, [src_159], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7250_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 232, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 233, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7250_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 439, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 440, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7250_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 643, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 644, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7250_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 820, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 821, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7250_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7250_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7250_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 86, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 87, some 218, 386099, [src_161], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7250_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 155, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 156, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7250_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 306, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 307, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7250_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 464, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 465, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7250_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7250_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 69, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 70, some 114, 257399, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7250_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 35, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 96, 386099, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 97, some 132, 386099, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7250_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 57, 514799, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 58, some 154, 514799, [src_199], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7250_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 132, 643499, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 133, some 182, 643499, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7250_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7250_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257399, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7250_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 34, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 46, 386099, [src_145], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 47, some 59, 386099, [src_213, src_164], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 60, some 72, 386099, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m7250_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514799, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 40, 514799, [src_154], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 41, some 49, 514799, [src_155], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 50, some 66, 514799, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 67, some 76, 514799, [src_214], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7250_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7250_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 36, 257399, [src_96, src_157], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 37, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7250_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 29, 386099, [src_158, src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 33, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 34, some 39, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 40, some 42, 386099, [src_208], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7250_o69 950 := by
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
end Book_m7250_o69

namespace Book_m7400_o69
theorem band0_a1 : Tail 2292 2371 book_m7400_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7400_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7400_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7400_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7400_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7400_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7400_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7400_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7400_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7400_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 132, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 133, some 280, 386099, [src_215], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7400_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 239, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 240, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7400_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 450, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 451, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7400_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 658, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 659, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7400_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 839, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 840, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7400_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7400_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7400_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 89, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 90, some 218, 386099, [src_216], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7400_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 161, 514799, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 162, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7400_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 315, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 316, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7400_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 476, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 477, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7400_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7400_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 72, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 73, some 114, 257399, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7400_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 36, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 37, some 109, 386099, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 110, some 132, 386099, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7400_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 63, 514799, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 64, some 154, 514799, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7400_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 137, 643499, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 138, some 182, 643499, [src_173], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7400_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7400_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7400_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 35, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 36, some 48, 386099, [src_152], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 49, some 66, 386099, [src_174, src_175], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 67, some 72, 386099, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2292 2371 book_m7400_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 32, 514799, [src_165], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 33, some 42, 514799, [src_166], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 50, 514799, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 70, 514799, [src_167], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 71, some 76, 514799, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7400_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7400_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257399, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7400_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 32, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 38, 386099, [src_147, src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 39, some 42, 386099, [src_208], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7400_o69 950 := by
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
end Book_m7400_o69

namespace Book_m7510_o69
theorem band0_a1 : Tail 2292 2371 book_m7510_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7510_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7510_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7510_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7510_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7510_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7510_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7510_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7510_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7510_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 134, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 135, some 280, 386099, [src_215], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7510_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 260, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 261, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7510_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 459, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 460, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7510_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 671, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 672, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7510_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 854, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 855, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7510_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7510_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7510_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 91, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 92, some 218, 386099, [src_216], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7510_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 177, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 178, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7510_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 322, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 323, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7510_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 485, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 486, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7510_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7510_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 74, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 75, some 114, 257399, [src_217], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7510_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 36, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 37, some 111, 386099, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 112, some 132, 386099, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7510_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 65, 514799, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 66, some 154, 514799, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7510_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 140, 643499, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 141, some 182, 643499, [src_173], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7510_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7510_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7510_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 35, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 36, some 49, 386099, [src_152], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 50, some 72, 386099, [src_174, src_218], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m7510_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 32, 514799, [src_165], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 33, some 42, 514799, [src_166], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 51, 514799, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 74, 514799, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 75, some 76, 514799, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7510_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7510_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257399, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7510_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 32, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 37, 386099, [src_147, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 386099, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7510_o69 950 := by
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
end Book_m7510_o69

namespace Book_m7550_o69
theorem band0_a1 : Tail 2292 2371 book_m7550_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7550_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7550_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7550_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7550_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7550_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7550_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7550_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7550_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7550_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 136, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 137, some 280, 386099, [src_215], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7550_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 262, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 263, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7550_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 463, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 464, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7550_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 675, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 676, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7550_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 859, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 860, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7550_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7550_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7550_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 92, 386099, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 93, some 218, 386099, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7550_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 178, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 179, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7550_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 324, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 325, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7550_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 489, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 490, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7550_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7550_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 75, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 76, some 114, 257399, [src_217], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7550_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 36, 386099, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 37, some 112, 386099, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 113, some 132, 386099, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2292 2371 book_m7550_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 66, 514799, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 67, some 154, 514799, [src_214], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7550_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 142, 643499, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 143, some 182, 643499, [src_173], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7550_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7550_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7550_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 386099, [src_141, src_142], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m7550_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 32, 514799, [src_165], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 33, some 42, 514799, [src_166], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 51, 514799, [src_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 75, 514799, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 76, some 76, 514799, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2292 2371 book_m7550_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7550_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257399, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7550_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 32, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 37, 386099, [src_147, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 386099, [src_169], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7550_o69 950 := by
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
end Book_m7550_o69

namespace Book_m7640_o69
theorem band0_a1 : Tail 2292 2371 book_m7640_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7640_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7640_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7640_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7640_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7640_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7640_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7640_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7640_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7640_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 153, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 154, some 280, 386099, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7640_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 266, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 267, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7640_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 470, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 471, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7640_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 685, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 686, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7640_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 872, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 873, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7640_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7640_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7640_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 106, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 107, some 218, 386099, [src_178], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7640_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 182, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 183, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7640_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 330, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 331, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7640_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 497, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 498, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7640_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7640_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 77, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 78, some 114, 257399, [src_188], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7640_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 38, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 132, 386099, [src_209], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2292 2371 book_m7640_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 68, 514799, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 69, some 154, 514799, [src_168], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7640_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 145, 643499, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 146, some 182, 643499, [src_210], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7640_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7640_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7640_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 386099, [src_140], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m7640_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514799, [src_165], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 44, 514799, [src_211], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 58, 514799, [src_203], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 59, some 76, 514799, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2292 2371 book_m7640_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7640_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257399, [src_96, src_157], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7640_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 32, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 39, 386099, [src_147, src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 40, some 42, 386099, [src_208], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7640_o69 950 := by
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
end Book_m7640_o69

namespace Book_m7700_o69
theorem band0_a1 : Tail 2292 2371 book_m7700_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7700_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7700_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7700_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7700_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7700_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7700_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7700_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7700_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7700_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 155, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 156, some 280, 386099, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7700_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 269, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 270, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7700_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 475, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 476, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7700_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 692, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 693, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7700_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 880, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 881, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7700_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7700_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7700_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 107, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 108, some 218, 386099, [src_178], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7700_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 184, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 185, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7700_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 334, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 335, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7700_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 502, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 503, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7700_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7700_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 79, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 80, some 114, 257399, [src_188], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7700_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 38, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 132, 386099, [src_208], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2292 2371 book_m7700_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 69, 514799, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 70, some 154, 514799, [src_168], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7700_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 147, 643499, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 148, some 182, 643499, [src_210], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7700_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7700_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7700_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 386099, [src_140], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m7700_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514799, [src_165], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 44, 514799, [src_211], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 59, 514799, [src_203], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 60, some 76, 514799, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2292 2371 book_m7700_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7700_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257399, [src_96, src_157], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7700_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 33, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 34, some 40, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7700_o69 950 := by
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
end Book_m7700_o69

namespace Book_m7740_o69
theorem band0_a1 : Tail 2292 2371 book_m7740_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7740_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7740_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7740_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7740_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7740_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7740_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7740_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7740_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7740_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 156, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 157, some 280, 386099, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7740_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 271, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 272, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7740_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 478, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 479, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7740_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 696, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 697, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7740_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 885, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 886, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7740_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7740_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7740_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 108, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 109, some 218, 386099, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7740_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 185, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 186, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7740_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 336, 643499, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 337, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7740_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 505, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 506, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7740_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7740_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 79, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 80, some 114, 257399, [src_188], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7740_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 39, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 40, some 132, 386099, [src_208], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2292 2371 book_m7740_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 70, 514799, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 71, some 154, 514799, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7740_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 21, some 154, 643499, [src_179], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 155, some 182, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7740_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7740_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7740_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 386099, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 386099, [src_140], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m7740_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514799, [src_165], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 44, 514799, [src_211], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 59, 514799, [src_203], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 60, some 76, 514799, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2292 2371 book_m7740_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7740_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257399, [src_96, src_157], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257399, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7740_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 33, 386099, [src_1, src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 34, some 40, 386099, [src_63, src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7740_o69 950 := by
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
end Book_m7740_o69

namespace Book_m7850_o69
theorem band0_a1 : Tail 2292 2371 book_m7850_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m7850_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m7850_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m7850_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m7850_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m7850_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m7850_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m7850_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m7850_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m7850_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 159, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 160, some 280, 386099, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m7850_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 276, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 277, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m7850_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 21, some 495, 643499, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 496, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m7850_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 708, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 709, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m7850_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 899, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 900, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m7850_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m7850_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m7850_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 110, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 111, some 218, 386099, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m7850_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 189, 514799, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 190, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m7850_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 21, some 350, 643499, [src_179], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 351, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m7850_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 514, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 515, some 576, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2292 2371 book_m7850_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m7850_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 82, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 83, some 114, 257399, [src_180], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m7850_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 40, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 41, some 132, 386099, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2292 2371 book_m7850_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 72, 514799, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 73, some 154, 514799, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m7850_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 21, some 158, 643499, [src_179], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 159, some 182, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m7850_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m7850_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 58, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 59, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m7850_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 38, 386099, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 39, some 54, 386099, [src_209], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 55, some 72, 386099, [src_197], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m7850_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 25, some 35, 514799, [src_187], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 46, 514799, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 47, some 66, 514799, [src_206], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 67, some 76, 514799, [src_214], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2292 2371 book_m7850_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m7850_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 40, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 41, some 42, 257399, [src_86], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m7850_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 30, some 34, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 386099, [src_146, src_148], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m7850_o69 950 := by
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
end Book_m7850_o69

namespace Book_m8000_o69
theorem band0_a1 : Tail 2292 2371 book_m8000_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m8000_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m8000_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m8000_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m8000_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m8000_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m8000_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m8000_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m8000_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m8000_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 163, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 164, some 280, 386099, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m8000_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 25, some 293, 514799, [src_184], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 294, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m8000_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 21, some 507, 643499, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 508, some 596, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2292 2371 book_m8000_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 725, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 726, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m8000_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 920, 900899, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 921, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m8000_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m8000_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m8000_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 113, 386099, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 114, some 218, 386099, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m8000_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 25, some 202, 514799, [src_184], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 203, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m8000_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 21, some 359, 643499, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 360, some 392, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2292 2371 book_m8000_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 576, 772199, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide))))
theorem band3_a1 : Tail 2292 2371 book_m8000_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m8000_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 85, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 86, some 114, 257399, [src_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m8000_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 31, some 53, 386099, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 54, some 132, 386099, [src_142], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2292 2371 book_m8000_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 25, some 82, 514799, [src_181], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 83, some 154, 514799, [src_186], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m8000_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 21, some 163, 643499, [src_179], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 164, some 182, 643499, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2292 2371 book_m8000_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m8000_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 58, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 59, some 70, 257399, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m8000_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 31, some 40, 386099, [src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 41, some 57, 386099, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 58, some 72, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m8000_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 25, some 35, 514799, [src_181], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 47, 514799, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 71, 514799, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 72, some 76, 514799, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2292 2371 book_m8000_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m8000_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 40, 257399, [src_96, src_97], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 41, some 42, 257399, [src_86], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m8000_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 30, some 34, 386099, [src_1, src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 386099, [src_146, src_148], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 386099, [src_76], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m8000_o69 950 := by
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
end Book_m8000_o69

namespace Book_m8600_o69
theorem band0_a1 : Tail 2292 2371 book_m8600_o69 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128699, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2292 2371 book_m8600_o69 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257399, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2292 2371 book_m8600_o69 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386099, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2292 2371 book_m8600_o69 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514799, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2292 2371 book_m8600_o69 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643499, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2292 2371 book_m8600_o69 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772199, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2292 2371 book_m8600_o69 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900899, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2292 2371 book_m8600_o69 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128699 512820 18000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2292 2371 book_m8600_o69 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 37, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 38, some 210, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257399 507820 23000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2292 2371 book_m8600_o69 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 31, some 217, 386099, [src_219], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 218, some 280, 386099, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 281, none⟩ 26 386099 501820 29000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2292 2371 book_m8600_o69 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 25⟩ 25 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 26, some 339, 514799, [src_221], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 340, some 394, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 395, none⟩ 26 514799 491820 39000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2292 2371 book_m8600_o69 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 22, some 596, 643499, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 597, none⟩ 26 643499 479820 51000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2292 2371 book_m8600_o69 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 19, some 798, 772199, [src_222], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 799, some 1026, 772199, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 772199 455820 75000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2292 2371 book_m8600_o69 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 17, some 1008, 900899, [src_223], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 1009, some 2278, 900899, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2279, none⟩ 26 900899 415820 115000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2292 2371 book_m8600_o69 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 138, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 139, none⟩ 27 128699 513820 17000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2292 2371 book_m8600_o69 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 172, 257399, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 173, none⟩ 27 257399 509820 21000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2292 2371 book_m8600_o69 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 31, some 147, 386099, [src_224], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 148, some 218, 386099, [src_225], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 386099 504820 26000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2292 2371 book_m8600_o69 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 25⟩ 25 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 26, some 238, 514799, [src_221], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 239, some 286, 514799, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 287, none⟩ 27 514799 497820 33000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2292 2371 book_m8600_o69 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 22, some 392, 643499, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643499 489820 41000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide))))
theorem band2_a6 : Tail 2292 2371 book_m8600_o69 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 19, some 576, 772199, [src_222], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 577, none⟩ 27 772199 475820 55000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide))))
theorem band3_a1 : Tail 2292 2371 book_m8600_o69 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 100, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 101, none⟩ 30 128699 517820 13000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2292 2371 book_m8600_o69 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 98, 257399, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 99, some 114, 257399, [src_226], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257399 514820 16000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2292 2371 book_m8600_o69 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 31, some 61, 386099, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 62, some 132, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 133, none⟩ 30 386099 511820 19000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2292 2371 book_m8600_o69 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 25⟩ 25 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 26, some 101, 514799, [src_227], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 102, some 154, 514799, [src_228], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514799 507820 23000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2292 2371 book_m8600_o69 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 22, some 182, 643499, [src_179], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 183, none⟩ 30 643499 502820 28000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide))))
theorem band4_a1 : Tail 2292 2371 book_m8600_o69 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 64, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 65, none⟩ 38 128699 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2292 2371 book_m8600_o69 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257399, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 61, 257399, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 62, some 70, 257399, [src_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257399 518820 12000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2292 2371 book_m8600_o69 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 31, some 42, 386099, [src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 43, some 61, 386099, [src_196], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 62, some 72, 386099, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386099 515820 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2292 2371 book_m8600_o69 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 25⟩ 25 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 26, some 38, 514799, [src_229], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 39, some 52, 514799, [src_205], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 53, some 76, 514799, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514799 513820 17000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))
theorem band5_a1 : Tail 2292 2371 book_m8600_o69 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128699, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128699 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2292 2371 book_m8600_o69 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257399, [src_96, src_157], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257399, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257399 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2292 2371 book_m8600_o69 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 31, some 36, 386099, [src_62, src_224], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 37, some 42, 386099, [src_169], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386099 520820 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))
theorem catalogue : Koala6972.Band2283.OrdinaryComplete.Catalogue 2292 2371 book_m8600_o69 950 := by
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
end Book_m8600_o69

end Koala6972.Band2283.MergeBookRoutesB
