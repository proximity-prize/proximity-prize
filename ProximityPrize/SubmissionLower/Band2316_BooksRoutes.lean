import ProximityPrize.SubmissionLower.Band2316_BooksSrc

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6972.Band2316.BooksRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6972.Band2316.OrdinaryCell (Row)
open Koala6972.Band2316.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6972.Band2316.BooksSrc

def b4354 : Book := ⟨225500000000000000, 4354, 95300000000000, 1935000000000⟩
def b6200 : Book := ⟨210500000000000000, 6200, 95300000000000, 1935000000000⟩
def b7200 : Book := ⟨202000000000000000, 7200, 95300000000000, 1935000000000⟩
def b8000 : Book := ⟨194000000000000000, 8000, 95300000000000, 1935000000000⟩
def b8700 : Book := ⟨188000000000000000, 8700, 95300000000000, 1935000000000⟩

namespace B4354
private theorem band0_a1_sub0 : Tail 2316 2350 b4354 260 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2316 2350 b4354 260 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2316 2350 b4354 260 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2316 2350 b4354 260 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2316 2350 b4354 260 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2316 2350 b4354 260 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2316 2350 b4354 260 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2316 2350 b4354 260 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2316 2350 b4354 260 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2316 2350 b4354 260 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2316 2350 b4354 260 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2316 2350 b4354 260 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2316 2350 b4354 260 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901046, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2316 2350 b4354 260 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2316 2350 b4354 260 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2316 2350 b4354 260 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2316 2350 b4354 260 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2316 2350 b4354 260 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2316 2350 b4354 260 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2316 2350 b4354 260 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2316 2350 b4354 260 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2316 2350 b4354 260 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2316 2350 b4354 260 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2316 2350 b4354 260 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2316 2350 b4354 260 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2316 2350 b4354 260 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2316 2350 b4354 260 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2316 2350 b4354 260 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2316 2350 b4354 260 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2316 2350 b4354 260 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2316 2350 b4354 260 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2316 2350 b4354 260 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2316 2350 b4354 260 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 94, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 95, none⟩ 128720 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2316 2350 b4354 260 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2316 2350 b4354 260 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 40, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 41, some 110, 257441, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 111, none⟩ 257441 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2316 2350 b4354 260 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2316 2350 b4354 260 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 22, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 24, 386162, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 28, 386162, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 62, 386162, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 63, some 134, 386162, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 135, none⟩ 386162 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2316 2350 b4354 260 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2316 2350 b4354 260 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 14, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 15, some 44, 514883, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 45, some 144, 514883, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 145, none⟩ 514883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2316 2350 b4354 260 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2316 2350 b4354 260 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 11, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 12, some 136, 643604, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 137, some 162, 643604, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 163, none⟩ 643604 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2316 2350 b4354 260 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2316 2350 b4354 260 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 68, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 69, none⟩ 128720 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2316 2350 b4354 260 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128720 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2316 2350 b4354 260 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128720 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2316 2350 b4354 260 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2316 2350 b4354 260 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 39, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 40, some 67, 257441, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 68, some 72, 257441, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 257441 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2316 2350 b4354 260 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 39, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 40, some 52, 257441, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 53, none⟩ 257441 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2316 2350 b4354 260 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 38, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 39, some 48, 257441, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 257441 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2316 2350 b4354 260 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2316 2350 b4354 260 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 22, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 24, 386162, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 28, 386162, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 36, 386162, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 68, 386162, [src_13], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 69, some 76, 386162, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 77, none⟩ 386162 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2316 2350 b4354 260 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 22, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 24, 386162, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 28, 386162, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 35, 386162, [src_15], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 47, 386162, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 48, some 52, 386162, [src_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 386162 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2316 2350 b4354 260 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 22, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 24, 386162, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 28, 386162, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 35, 386162, [src_15], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 45, 386162, [src_18], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 46, some 46, 386162, [src_19], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386162 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2316 2350 b4354 260 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2316 2350 b4354 260 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 15, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 16, some 24, 514883, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 25, some 39, 514883, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 40, some 84, 514883, [src_22], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 85, none⟩ 514883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2316 2350 b4354 260 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 15, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 16, some 24, 514883, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 25, some 32, 514883, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 50, 514883, [src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 51, none⟩ 514883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2316 2350 b4354 260 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 8, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 9, none⟩ 514883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))
theorem band3_a4 : Tail 2316 2350 b4354 260 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2316 2350 b4354 260 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128720 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2316 2350 b4354 260 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128720 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2316 2350 b4354 260 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128720 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2316 2350 b4354 260 161 260 12 1 0 :=
  (join (plain ⟨161, 260, 12, 1, 0, some 32, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 1, 33, none⟩ 128720 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2316 2350 b4354 260 50 260 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2316 2350 b4354 260 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 44, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 45, none⟩ 257441 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2316 2350 b4354 260 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 36, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 37, some 38, 257441, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 257441 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2316 2350 b4354 260 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 257441 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2316 2350 b4354 260 161 260 12 2 0 :=
  (join (plain ⟨161, 260, 12, 2, 0, some 28, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 2, 29, none⟩ 257441 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2316 2350 b4354 260 50 260 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2316 2350 b4354 260 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 22, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 24, 386162, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 28, 386162, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 35, 386162, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 42, 386162, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 386162 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2316 2350 b4354 260 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 22, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 24, 386162, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 27, 386162, [src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 32, 386162, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 33, some 34, 386162, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386162 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2316 2350 b4354 260 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 386162 380820 150000 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2316 2350 b4354 260 161 260 12 3 0 :=
  (join (plain ⟨161, 260, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 3, 1, none⟩ 386162 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2316 2350 b4354 260 50 260 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6972.Band2316.OrdinaryComplete.Catalogue 2316 2350 b4354 260 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B4354

namespace B6200
private theorem band0_a1_sub0 : Tail 2316 2350 b6200 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2316 2350 b6200 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2316 2350 b6200 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2316 2350 b6200 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2316 2350 b6200 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2316 2350 b6200 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2316 2350 b6200 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2316 2350 b6200 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2316 2350 b6200 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2316 2350 b6200 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2316 2350 b6200 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2316 2350 b6200 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2316 2350 b6200 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901046, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2316 2350 b6200 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2316 2350 b6200 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2316 2350 b6200 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 120, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 121, none⟩ 128720 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2316 2350 b6200 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2316 2350 b6200 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2316 2350 b6200 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 156, 257441, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 157, none⟩ 257441 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2316 2350 b6200 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2316 2350 b6200 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2316 2350 b6200 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 47, 386162, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 48, some 176, 386162, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 177, none⟩ 386162 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2316 2350 b6200 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2316 2350 b6200 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2316 2350 b6200 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 177, 514883, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 178, some 210, 514883, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 211, none⟩ 514883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2316 2350 b6200 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2316 2350 b6200 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2316 2350 b6200 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 276, 643604, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 277, none⟩ 643604 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2316 2350 b6200 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2316 2350 b6200 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2316 2350 b6200 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772325, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 350, 772325, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 351, none⟩ 772325 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2316 2350 b6200 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2316 2350 b6200 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 94, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 95, none⟩ 128720 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2316 2350 b6200 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2316 2350 b6200 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 110, 257441, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 111, none⟩ 257441 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2316 2350 b6200 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2316 2350 b6200 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 25, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 59, 386162, [src_39], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 60, some 134, 386162, [src_40], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 135, none⟩ 386162 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2316 2350 b6200 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2316 2350 b6200 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 79, 514883, [src_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 80, some 144, 514883, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 145, none⟩ 514883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2316 2350 b6200 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2316 2350 b6200 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 162, 643604, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 163, none⟩ 643604 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2316 2350 b6200 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2316 2350 b6200 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 68, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 69, none⟩ 128720 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2316 2350 b6200 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128720 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2316 2350 b6200 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128720 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2316 2350 b6200 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2316 2350 b6200 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 72, 257441, [src_43], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 257441 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2316 2350 b6200 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 52, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 53, none⟩ 257441 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2316 2350 b6200 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 48, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 257441 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2316 2350 b6200 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2316 2350 b6200 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 25, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 35, 386162, [src_44], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 36, some 76, 386162, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 77, none⟩ 386162 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2316 2350 b6200 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 25, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 35, 386162, [src_44], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 52, 386162, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 386162 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2316 2350 b6200 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 25, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 35, 386162, [src_44], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 46, 386162, [src_46], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386162 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2316 2350 b6200 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2316 2350 b6200 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 27, 514883, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 28, some 84, 514883, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 85, none⟩ 514883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2316 2350 b6200 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 27, 514883, [src_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 28, some 50, 514883, [src_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 51, none⟩ 514883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2316 2350 b6200 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 8, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 9, none⟩ 514883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))
theorem band3_a4 : Tail 2316 2350 b6200 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2316 2350 b6200 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128720 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2316 2350 b6200 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128720 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2316 2350 b6200 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128720 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2316 2350 b6200 620 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128720 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2316 2350 b6200 620 301 620 12 1 0 :=
  (join (plain ⟨301, 620, 12, 1, 0, some 30, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 1, 31, none⟩ 128720 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2316 2350 b6200 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2316 2350 b6200 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 44, 257441, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 45, none⟩ 257441 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2316 2350 b6200 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 38, 257441, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 257441 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2316 2350 b6200 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 257441 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2316 2350 b6200 620 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 257441 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2316 2350 b6200 620 301 620 12 2 0 :=
  (join (plain ⟨301, 620, 12, 2, 0, some 26, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 2, 27, none⟩ 257441 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2316 2350 b6200 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2316 2350 b6200 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 25, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 34, 386162, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 35, some 42, 386162, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 386162 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2316 2350 b6200 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 25, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 33, 386162, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 34, 386162, [src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386162 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2316 2350 b6200 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 386162 380820 150000 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2316 2350 b6200 620 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 386162 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2316 2350 b6200 620 301 620 12 3 0 :=
  (join (plain ⟨301, 620, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 3, 1, none⟩ 386162 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2316 2350 b6200 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6972.Band2316.OrdinaryComplete.Catalogue 2316 2350 b6200 620 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B6200

namespace B7200
private theorem band0_a1_sub0 : Tail 2316 2350 b7200 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2316 2350 b7200 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2316 2350 b7200 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2316 2350 b7200 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2316 2350 b7200 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2316 2350 b7200 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2316 2350 b7200 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2316 2350 b7200 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2316 2350 b7200 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2316 2350 b7200 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2316 2350 b7200 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2316 2350 b7200 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2316 2350 b7200 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901046, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2316 2350 b7200 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2316 2350 b7200 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2316 2350 b7200 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 120, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 121, none⟩ 128720 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2316 2350 b7200 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2316 2350 b7200 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2316 2350 b7200 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 156, 257441, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 157, none⟩ 257441 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2316 2350 b7200 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2316 2350 b7200 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2316 2350 b7200 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 65, 386162, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 66, some 176, 386162, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 177, none⟩ 386162 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2316 2350 b7200 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2316 2350 b7200 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2316 2350 b7200 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 210, 514883, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 211, none⟩ 514883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2316 2350 b7200 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2316 2350 b7200 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2316 2350 b7200 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 276, 643604, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 277, none⟩ 643604 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2316 2350 b7200 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2316 2350 b7200 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2316 2350 b7200 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772325, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 350, 772325, [src_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 351, none⟩ 772325 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2316 2350 b7200 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2316 2350 b7200 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 94, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 95, none⟩ 128720 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2316 2350 b7200 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2316 2350 b7200 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 38, some 110, 257441, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 111, none⟩ 257441 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2316 2350 b7200 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2316 2350 b7200 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 27, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 100, 386162, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 101, some 134, 386162, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 135, none⟩ 386162 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2316 2350 b7200 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2316 2350 b7200 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 105, 514883, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 106, some 144, 514883, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 145, none⟩ 514883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2316 2350 b7200 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2316 2350 b7200 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 162, 643604, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 163, none⟩ 643604 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2316 2350 b7200 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2316 2350 b7200 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 68, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 69, none⟩ 128720 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2316 2350 b7200 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128720 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2316 2350 b7200 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128720 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2316 2350 b7200 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2316 2350 b7200 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 72, 257441, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 257441 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2316 2350 b7200 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 52, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 53, none⟩ 257441 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2316 2350 b7200 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 48, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 257441 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2316 2350 b7200 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2316 2350 b7200 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 27, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 42, 386162, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 43, some 76, 386162, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 77, none⟩ 386162 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2316 2350 b7200 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 27, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 42, 386162, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 43, some 52, 386162, [src_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 386162 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2316 2350 b7200 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 27, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 42, 386162, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 43, some 46, 386162, [src_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386162 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2316 2350 b7200 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2316 2350 b7200 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 30, 514883, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 31, some 84, 514883, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 85, none⟩ 514883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2316 2350 b7200 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 30, 514883, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 50, 514883, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 51, none⟩ 514883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2316 2350 b7200 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 8, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 9, none⟩ 514883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))
theorem band3_a4 : Tail 2316 2350 b7200 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2316 2350 b7200 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128720 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2316 2350 b7200 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128720 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2316 2350 b7200 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128720 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2316 2350 b7200 620 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128720 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2316 2350 b7200 620 301 620 12 1 0 :=
  (join (plain ⟨301, 620, 12, 1, 0, some 30, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 1, 31, none⟩ 128720 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2316 2350 b7200 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2316 2350 b7200 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 44, 257441, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 45, none⟩ 257441 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2316 2350 b7200 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 38, 257441, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 257441 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2316 2350 b7200 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 257441 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2316 2350 b7200 620 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 257441 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2316 2350 b7200 620 301 620 12 2 0 :=
  (join (plain ⟨301, 620, 12, 2, 0, some 26, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 2, 27, none⟩ 257441 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2316 2350 b7200 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2316 2350 b7200 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 27, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 41, 386162, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 42, some 42, 386162, [src_71], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 386162 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2316 2350 b7200 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 27, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 34, 386162, [src_72], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386162 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2316 2350 b7200 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 386162 380820 150000 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2316 2350 b7200 620 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 386162 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2316 2350 b7200 620 301 620 12 3 0 :=
  (join (plain ⟨301, 620, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 3, 1, none⟩ 386162 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2316 2350 b7200 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6972.Band2316.OrdinaryComplete.Catalogue 2316 2350 b7200 620 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B7200

namespace B8000
private theorem band0_a1_sub0 : Tail 2316 2350 b8000 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2316 2350 b8000 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2316 2350 b8000 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2316 2350 b8000 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2316 2350 b8000 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2316 2350 b8000 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2316 2350 b8000 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2316 2350 b8000 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2316 2350 b8000 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2316 2350 b8000 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2316 2350 b8000 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2316 2350 b8000 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2316 2350 b8000 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901046, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2316 2350 b8000 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2316 2350 b8000 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2316 2350 b8000 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 120, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 121, none⟩ 128720 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2316 2350 b8000 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2316 2350 b8000 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2316 2350 b8000 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 156, 257441, [src_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 157, none⟩ 257441 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2316 2350 b8000 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2316 2350 b8000 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2316 2350 b8000 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 19, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 20, some 69, 386162, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 70, some 176, 386162, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 177, none⟩ 386162 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2316 2350 b8000 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2316 2350 b8000 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2316 2350 b8000 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 210, 514883, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 211, none⟩ 514883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2316 2350 b8000 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2316 2350 b8000 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2316 2350 b8000 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 276, 643604, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 277, none⟩ 643604 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2316 2350 b8000 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2316 2350 b8000 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2316 2350 b8000 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772325, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 350, 772325, [src_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 351, none⟩ 772325 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2316 2350 b8000 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2316 2350 b8000 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 94, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 95, none⟩ 128720 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2316 2350 b8000 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2316 2350 b8000 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 110, 257441, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 111, none⟩ 257441 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2316 2350 b8000 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2316 2350 b8000 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 29, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 30, some 134, 386162, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 135, none⟩ 386162 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2316 2350 b8000 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2316 2350 b8000 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 130, 514883, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 131, some 144, 514883, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 145, none⟩ 514883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2316 2350 b8000 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2316 2350 b8000 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 162, 643604, [src_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 163, none⟩ 643604 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2316 2350 b8000 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2316 2350 b8000 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 68, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 69, none⟩ 128720 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2316 2350 b8000 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128720 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2316 2350 b8000 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128720 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2316 2350 b8000 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2316 2350 b8000 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 72, 257441, [src_78], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 257441 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2316 2350 b8000 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 52, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 53, none⟩ 257441 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2316 2350 b8000 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 48, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 257441 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2316 2350 b8000 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2316 2350 b8000 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 29, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 69, 386162, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 70, some 76, 386162, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 77, none⟩ 386162 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2316 2350 b8000 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 29, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 49, 386162, [src_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 50, some 52, 386162, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 386162 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2316 2350 b8000 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 29, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 46, 386162, [src_82], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386162 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2316 2350 b8000 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2316 2350 b8000 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 37, 514883, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 38, some 84, 514883, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 85, none⟩ 514883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2316 2350 b8000 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 32, 514883, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 50, 514883, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 51, none⟩ 514883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2316 2350 b8000 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 8, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 9, none⟩ 514883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))
theorem band3_a4 : Tail 2316 2350 b8000 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2316 2350 b8000 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128720 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2316 2350 b8000 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128720 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2316 2350 b8000 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128720 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2316 2350 b8000 620 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128720 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2316 2350 b8000 620 301 620 12 1 0 :=
  (join (plain ⟨301, 620, 12, 1, 0, some 30, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 1, 31, none⟩ 128720 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2316 2350 b8000 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2316 2350 b8000 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 44, 257441, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 45, none⟩ 257441 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2316 2350 b8000 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 38, 257441, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 257441 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2316 2350 b8000 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 257441 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2316 2350 b8000 620 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 257441 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2316 2350 b8000 620 301 620 12 2 0 :=
  (join (plain ⟨301, 620, 12, 2, 0, some 26, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 2, 27, none⟩ 257441 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2316 2350 b8000 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2316 2350 b8000 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 29, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 42, 386162, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 386162 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2316 2350 b8000 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 29, 386162, [src_86], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 30, some 34, 386162, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386162 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2316 2350 b8000 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 386162 380820 150000 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2316 2350 b8000 620 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 386162 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2316 2350 b8000 620 301 620 12 3 0 :=
  (join (plain ⟨301, 620, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 3, 1, none⟩ 386162 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2316 2350 b8000 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6972.Band2316.OrdinaryComplete.Catalogue 2316 2350 b8000 620 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B8000

namespace B8700
private theorem band0_a1_sub0 : Tail 2316 2350 b8700 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2316 2350 b8700 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2316 2350 b8700 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2316 2350 b8700 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2316 2350 b8700 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2316 2350 b8700 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2316 2350 b8700 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2316 2350 b8700 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2316 2350 b8700 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2316 2350 b8700 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2316 2350 b8700 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2316 2350 b8700 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2316 2350 b8700 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901046, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2316 2350 b8700 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2316 2350 b8700 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128720, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2316 2350 b8700 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 120, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 121, none⟩ 128720 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2316 2350 b8700 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2316 2350 b8700 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257441, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2316 2350 b8700 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 156, 257441, [src_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 157, none⟩ 257441 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2316 2350 b8700 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2316 2350 b8700 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386162, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2316 2350 b8700 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 19, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 20, some 81, 386162, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 82, some 176, 386162, [src_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 177, none⟩ 386162 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2316 2350 b8700 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2316 2350 b8700 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2316 2350 b8700 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 210, 514883, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 211, none⟩ 514883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2316 2350 b8700 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2316 2350 b8700 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643604, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2316 2350 b8700 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 276, 643604, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 277, none⟩ 643604 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2316 2350 b8700 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2316 2350 b8700 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772325, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2316 2350 b8700 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772325, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 350, 772325, [src_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 351, none⟩ 772325 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2316 2350 b8700 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2316 2350 b8700 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 94, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 95, none⟩ 128720 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2316 2350 b8700 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2316 2350 b8700 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 38, some 110, 257441, [src_24], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 111, none⟩ 257441 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2316 2350 b8700 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2316 2350 b8700 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 19, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 20, some 29, 386162, [src_91], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 30, some 134, 386162, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 135, none⟩ 386162 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2316 2350 b8700 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2316 2350 b8700 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 144, 514883, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 145, none⟩ 514883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide))))
theorem band2_a4 : Tail 2316 2350 b8700 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2316 2350 b8700 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643604, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 162, 643604, [src_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 163, none⟩ 643604 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2316 2350 b8700 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2316 2350 b8700 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 68, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 69, none⟩ 128720 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2316 2350 b8700 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128720 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2316 2350 b8700 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128720 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2316 2350 b8700 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2316 2350 b8700 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 72, 257441, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 257441 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2316 2350 b8700 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 52, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 53, none⟩ 257441 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2316 2350 b8700 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 48, 257441, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 257441 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2316 2350 b8700 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2316 2350 b8700 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 19, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 20, some 29, 386162, [src_91], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 76, 386162, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 77, none⟩ 386162 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide)))))
private theorem band3_a3_sub1 : Tail 2316 2350 b8700 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 19, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 20, some 29, 386162, [src_91], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 52, 386162, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 386162 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide)))))
private theorem band3_a3_sub2 : Tail 2316 2350 b8700 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 19, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 20, some 29, 386162, [src_91], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 46, 386162, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386162 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2316 2350 b8700 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2316 2350 b8700 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 47, 514883, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 48, some 84, 514883, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 85, none⟩ 514883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2316 2350 b8700 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 34, 514883, [src_68], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 35, some 50, 514883, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 51, none⟩ 514883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2316 2350 b8700 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 8, 514883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 9, none⟩ 514883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))
theorem band3_a4 : Tail 2316 2350 b8700 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2316 2350 b8700 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128720 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2316 2350 b8700 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128720 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2316 2350 b8700 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128720 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2316 2350 b8700 620 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128720 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2316 2350 b8700 620 301 620 12 1 0 :=
  (join (plain ⟨301, 620, 12, 1, 0, some 30, 128720, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 1, 31, none⟩ 128720 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2316 2350 b8700 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2316 2350 b8700 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 44, 257441, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 45, none⟩ 257441 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2316 2350 b8700 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 38, 257441, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 257441 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2316 2350 b8700 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 257441 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2316 2350 b8700 620 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 257441 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2316 2350 b8700 620 301 620 12 2 0 :=
  (join (plain ⟨301, 620, 12, 2, 0, some 26, 257441, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 2, 27, none⟩ 257441 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2316 2350 b8700 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2316 2350 b8700 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 19, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 20, some 29, 386162, [src_94], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 42, 386162, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 386162 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2316 2350 b8700 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 30, 386162, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 31, some 34, 386162, [src_95], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386162 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2316 2350 b8700 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 386162 380820 150000 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2316 2350 b8700 620 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 386162 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2316 2350 b8700 620 301 620 12 3 0 :=
  (join (plain ⟨301, 620, 12, 3, 0, some 0, 386162, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 3, 1, none⟩ 386162 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2316 2350 b8700 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6972.Band2316.OrdinaryComplete.Catalogue 2316 2350 b8700 620 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B8700

end Koala6972.Band2316.BooksRoutes
