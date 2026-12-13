import ProximityPrize.SubmissionLower.Band2429_BooksSrc

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band2429.BooksRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6978.Band2429.OrdinaryCell (Row)
open Koala6978.Band2429.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6978.Band2429.BooksSrc

def b4229 : Book := ⟨225000000000000000, 4229, 99239000000000, 1965000000000⟩
def b4541 : Book := ⟨222800000000000000, 4541, 99239000000000, 1965000000000⟩
def b5200 : Book := ⟨218700000000000000, 5200, 99239000000000, 1965000000000⟩
def b7450 : Book := ⟨202200000000000000, 7450, 99239000000000, 1965000000000⟩
def b8200 : Book := ⟨196500000000000000, 8200, 99239000000000, 1965000000000⟩
def b8700 : Book := ⟨193000000000000000, 8700, 99239000000000, 1965000000000⟩
def b9150 : Book := ⟨190000000000000000, 9150, 99239000000000, 1965000000000⟩
def b9650 : Book := ⟨186600000000000000, 9650, 99239000000000, 1965000000000⟩
def b10550 : Book := ⟨180200000000000000, 10550, 99239000000000, 1965000000000⟩

namespace B4229
private theorem band0_a1_sub0 : Tail 2449 2600 b4229 260 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b4229 260 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b4229 260 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b4229 260 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b4229 260 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b4229 260 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b4229 260 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b4229 260 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b4229 260 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b4229 260 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b4229 260 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b4229 260 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b4229 260 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b4229 260 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b4229 260 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2449 2600 b4229 260 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2449 2600 b4229 260 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b4229 260 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2449 2600 b4229 260 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2449 2600 b4229 260 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b4229 260 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2449 2600 b4229 260 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2449 2600 b4229 260 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b4229 260 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2449 2600 b4229 260 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2449 2600 b4229 260 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b4229 260 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2449 2600 b4229 260 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2449 2600 b4229 260 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b4229 260 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2449 2600 b4229 260 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2449 2600 b4229 260 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b4229 260 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b4229 260 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b4229 260 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 41, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 42, some 112, 256941, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b4229 260 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b4229 260 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 23, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 25, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 29, 385412, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 30, some 68, 385412, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 69, some 136, 385412, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))))
theorem band2_a3 : Tail 2449 2600 b4229 260 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b4229 260 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 16, some 46, 513883, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 47, some 146, 513883, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b4229 260 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b4229 260 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 11, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 12, some 135, 642354, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 136, some 166, 642354, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2449 2600 b4229 260 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b4229 260 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b4229 260 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b4229 260 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b4229 260 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b4229 260 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 40, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 41, some 70, 256941, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 71, some 72, 256941, [src_11], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2449 2600 b4229 260 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 40, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 41, some 54, 256941, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b4229 260 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 39, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 40, some 48, 256941, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b4229 260 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b4229 260 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 23, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 25, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 29, 385412, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 37, 385412, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 38, some 70, 385412, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 71, some 78, 385412, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b4229 260 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 23, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 25, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 29, 385412, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 37, 385412, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 38, some 52, 385412, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b4229 260 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 23, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 25, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 29, 385412, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 36, 385412, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 37, some 46, 385412, [src_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2449 2600 b4229 260 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b4229 260 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 16, some 23, 513883, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 24, some 32, 513883, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 33, some 77, 513883, [src_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 78, some 86, 513883, [src_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub1 : Tail 2449 2600 b4229 260 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 16, some 23, 513883, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 24, some 30, 513883, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 46, 513883, [src_22], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 47, some 52, 513883, [src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub2 : Tail 2449 2600 b4229 260 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 16, some 23, 513883, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 24, some 24, 513883, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2449 2600 b4229 260 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b4229 260 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b4229 260 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b4229 260 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b4229 260 161 260 12 1 0 :=
  (join (plain ⟨161, 260, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b4229 260 50 260 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2449 2600 b4229 260 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 38, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 39, some 46, 256941, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b4229 260 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 37, some 38, 256941, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b4229 260 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b4229 260 161 260 12 2 0 :=
  (join (plain ⟨161, 260, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b4229 260 50 260 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2449 2600 b4229 260 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 23, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 25, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 29, 385412, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 36, 385412, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 37, some 42, 385412, [src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub1 : Tail 2449 2600 b4229 260 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 23, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 25, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 28, 385412, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 33, 385412, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 34, 385412, [src_30], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub2 : Tail 2449 2600 b4229 260 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b4229 260 161 260 12 3 0 :=
  (join (plain ⟨161, 260, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b4229 260 50 260 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b4229 260 := by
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
end B4229

namespace B4541
private theorem band0_a1_sub0 : Tail 2449 2600 b4541 260 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b4541 260 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b4541 260 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b4541 260 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b4541 260 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b4541 260 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b4541 260 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b4541 260 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b4541 260 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b4541 260 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b4541 260 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b4541 260 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b4541 260 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b4541 260 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b4541 260 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2449 2600 b4541 260 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2449 2600 b4541 260 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b4541 260 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2449 2600 b4541 260 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2449 2600 b4541 260 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b4541 260 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2449 2600 b4541 260 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2449 2600 b4541 260 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b4541 260 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2449 2600 b4541 260 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2449 2600 b4541 260 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b4541 260 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2449 2600 b4541 260 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2449 2600 b4541 260 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b4541 260 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2449 2600 b4541 260 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2449 2600 b4541 260 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b4541 260 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b4541 260 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b4541 260 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 40, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 41, some 112, 256941, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b4541 260 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b4541 260 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 24, 385412, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 28, 385412, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 63, 385412, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 64, some 136, 385412, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2449 2600 b4541 260 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b4541 260 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 16, some 52, 513883, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 53, some 146, 513883, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b4541 260 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b4541 260 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 11, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 12, some 145, 642354, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 146, some 166, 642354, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2449 2600 b4541 260 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b4541 260 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b4541 260 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b4541 260 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b4541 260 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b4541 260 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 39, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 40, some 71, 256941, [src_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 72, some 72, 256941, [src_39], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2449 2600 b4541 260 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 39, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 40, some 54, 256941, [src_40], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b4541 260 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 39, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 40, some 48, 256941, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b4541 260 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b4541 260 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 24, 385412, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 28, 385412, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 35, 385412, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 36, some 68, 385412, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 69, some 78, 385412, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b4541 260 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 24, 385412, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 28, 385412, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 35, 385412, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 49, 385412, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 50, some 52, 385412, [src_43], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b4541 260 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 24, 385412, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 28, 385412, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 35, 385412, [src_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 46, 385412, [src_42], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2449 2600 b4541 260 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b4541 260 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 16, some 24, 513883, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 25, some 41, 513883, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 42, some 86, 513883, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2449 2600 b4541 260 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 16, some 24, 513883, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 25, some 32, 513883, [src_44], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 52, 513883, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2449 2600 b4541 260 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 15, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 16, some 24, 513883, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b4541 260 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b4541 260 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b4541 260 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b4541 260 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b4541 260 161 260 12 1 0 :=
  (join (plain ⟨161, 260, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b4541 260 50 260 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2449 2600 b4541 260 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 38, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 39, some 46, 256941, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b4541 260 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 37, some 38, 256941, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b4541 260 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b4541 260 161 260 12 2 0 :=
  (join (plain ⟨161, 260, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b4541 260 50 260 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2449 2600 b4541 260 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 24, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 28, 385412, [src_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 35, 385412, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 42, 385412, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2449 2600 b4541 260 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 22, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 24, 385412, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 27, 385412, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 32, 385412, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 33, some 34, 385412, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2449 2600 b4541 260 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b4541 260 161 260 12 3 0 :=
  (join (plain ⟨161, 260, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b4541 260 50 260 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b4541 260 := by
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
end B4541

namespace B5200
private theorem band0_a1_sub0 : Tail 2449 2600 b5200 400 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b5200 400 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b5200 400 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b5200 400 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b5200 400 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b5200 400 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b5200 400 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b5200 400 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b5200 400 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b5200 400 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b5200 400 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b5200 400 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b5200 400 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b5200 400 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b5200 400 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2449 2600 b5200 400 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128470 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2449 2600 b5200 400 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b5200 400 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2449 2600 b5200 400 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 39, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 40, some 160, 256941, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256941 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2449 2600 b5200 400 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b5200 400 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2449 2600 b5200 400 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 21, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 22, some 34, 385412, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 35, some 180, 385412, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385412 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2449 2600 b5200 400 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b5200 400 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2449 2600 b5200 400 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 14, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 15, some 139, 513883, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 140, some 216, 513883, [src_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2449 2600 b5200 400 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b5200 400 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2449 2600 b5200 400 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 288, 642354, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642354 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2449 2600 b5200 400 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b5200 400 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2449 2600 b5200 400 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 366, 770825, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770825 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2449 2600 b5200 400 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b5200 400 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b5200 400 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b5200 400 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 39, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 40, some 112, 256941, [src_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b5200 400 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b5200 400 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 21, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 22, some 23, 385412, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 27, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 60, 385412, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 61, some 136, 385412, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2449 2600 b5200 400 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b5200 400 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 14, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 15, some 57, 513883, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 58, some 146, 513883, [src_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b5200 400 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b5200 400 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 160, 642354, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 161, some 166, 642354, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2449 2600 b5200 400 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b5200 400 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b5200 400 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b5200 400 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b5200 400 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b5200 400 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 38, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 39, some 66, 256941, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 67, some 72, 256941, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2449 2600 b5200 400 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 38, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 39, some 54, 256941, [src_71], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b5200 400 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 38, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 39, some 48, 256941, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b5200 400 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b5200 400 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 21, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 22, some 23, 385412, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 27, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 35, 385412, [src_72], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 36, some 76, 385412, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 77, some 78, 385412, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b5200 400 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 21, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 22, some 23, 385412, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 27, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 35, 385412, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 52, 385412, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b5200 400 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 21, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 22, some 23, 385412, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 27, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 35, 385412, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 46, 385412, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2449 2600 b5200 400 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b5200 400 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 14, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 15, some 25, 513883, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 26, some 55, 513883, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 56, some 86, 513883, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2449 2600 b5200 400 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 25, 513883, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 26, some 35, 513883, [src_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 36, some 52, 513883, [src_78], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2449 2600 b5200 400 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 24, 513883, [src_79], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b5200 400 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b5200 400 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b5200 400 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b5200 400 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b5200 400 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2449 2600 b5200 400 301 400 12 1 0 :=
  (join (plain ⟨301, 400, 12, 1, 0, some 30, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 400, 12, 1, 31, none⟩ 128470 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b5200 400 50 400 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2449 2600 b5200 400 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 46, 256941, [src_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b5200 400 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 38, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b5200 400 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b5200 400 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2449 2600 b5200 400 301 400 12 2 0 :=
  (join (plain ⟨301, 400, 12, 2, 0, some 26, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 400, 12, 2, 27, none⟩ 256941 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b5200 400 50 400 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2449 2600 b5200 400 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 21, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 22, some 23, 385412, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 27, 385412, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 35, 385412, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 42, 385412, [src_82], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2449 2600 b5200 400 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 21, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 22, some 23, 385412, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 27, 385412, [src_83], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 34, 385412, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2449 2600 b5200 400 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b5200 400 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2449 2600 b5200 400 301 400 12 3 0 :=
  (join (plain ⟨301, 400, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 400, 12, 3, 1, none⟩ 385412 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b5200 400 50 400 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b5200 400 := by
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
end B5200

namespace B7450
private theorem band0_a1_sub0 : Tail 2449 2600 b7450 560 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b7450 560 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b7450 560 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b7450 560 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b7450 560 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b7450 560 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b7450 560 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b7450 560 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b7450 560 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b7450 560 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b7450 560 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b7450 560 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b7450 560 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b7450 560 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b7450 560 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2449 2600 b7450 560 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128470 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2449 2600 b7450 560 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b7450 560 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2449 2600 b7450 560 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 37, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 38, some 160, 256941, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256941 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2449 2600 b7450 560 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b7450 560 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2449 2600 b7450 560 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 20, some 42, 385412, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 43, some 180, 385412, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385412 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2449 2600 b7450 560 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b7450 560 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2449 2600 b7450 560 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 207, 513883, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 208, some 216, 513883, [src_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2449 2600 b7450 560 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b7450 560 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2449 2600 b7450 560 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642354, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642354 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2449 2600 b7450 560 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b7450 560 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2449 2600 b7450 560 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770825, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770825 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2449 2600 b7450 560 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b7450 560 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b7450 560 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b7450 560 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 37, some 112, 256941, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b7450 560 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b7450 560 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 20, some 24, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 55, 385412, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 56, some 136, 385412, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2449 2600 b7450 560 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b7450 560 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 96, 513883, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 97, some 146, 513883, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b7450 560 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b7450 560 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642354, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2449 2600 b7450 560 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b7450 560 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b7450 560 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b7450 560 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b7450 560 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b7450 560 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 37, some 72, 256941, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2449 2600 b7450 560 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 37, some 54, 256941, [src_96], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b7450 560 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 37, some 48, 256941, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b7450 560 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b7450 560 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 20, some 24, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 34, 385412, [src_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 35, some 78, 385412, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b7450 560 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 20, some 24, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 34, 385412, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 35, some 52, 385412, [src_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b7450 560 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 20, some 24, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 34, 385412, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 35, some 46, 385412, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2449 2600 b7450 560 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b7450 560 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 29, 513883, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 86, 513883, [src_100], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2449 2600 b7450 560 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 29, 513883, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 52, 513883, [src_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2449 2600 b7450 560 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 24, 513883, [src_102], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b7450 560 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b7450 560 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b7450 560 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b7450 560 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b7450 560 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2449 2600 b7450 560 301 560 12 1 0 :=
  (join (plain ⟨301, 560, 12, 1, 0, some 30, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 560, 12, 1, 31, none⟩ 128470 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b7450 560 50 560 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2449 2600 b7450 560 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 36, some 46, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b7450 560 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b7450 560 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b7450 560 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2449 2600 b7450 560 301 560 12 2 0 :=
  (join (plain ⟨301, 560, 12, 2, 0, some 26, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 560, 12, 2, 27, none⟩ 256941 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b7450 560 50 560 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2449 2600 b7450 560 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 20, some 24, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 34, 385412, [src_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 35, some 42, 385412, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2449 2600 b7450 560 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 20, some 24, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 33, 385412, [src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 34, 385412, [src_105], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2449 2600 b7450 560 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b7450 560 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2449 2600 b7450 560 301 560 12 3 0 :=
  (join (plain ⟨301, 560, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 560, 12, 3, 1, none⟩ 385412 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b7450 560 50 560 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b7450 560 := by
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
end B7450

namespace B8200
private theorem band0_a1_sub0 : Tail 2449 2600 b8200 600 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b8200 600 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b8200 600 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b8200 600 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b8200 600 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b8200 600 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b8200 600 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b8200 600 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b8200 600 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b8200 600 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b8200 600 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b8200 600 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b8200 600 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b8200 600 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b8200 600 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128470 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2449 2600 b8200 600 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128470 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2449 2600 b8200 600 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b8200 600 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 37, some 222, 256941, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256941 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2449 2600 b8200 600 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 37, some 160, 256941, [src_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256941 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2449 2600 b8200 600 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b8200 600 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 20, some 87, 385412, [src_108], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 88, some 290, 385412, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385412 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2449 2600 b8200 600 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 20, some 54, 385412, [src_108], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 55, some 180, 385412, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385412 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2449 2600 b8200 600 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b8200 600 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 300, 513883, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 301, some 444, 513883, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513883 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2449 2600 b8200 600 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513883, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2449 2600 b8200 600 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b8200 600 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 596, 642354, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 597, some 620, 642354, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642354 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide)))))
private theorem band1_a5_sub1 : Tail 2449 2600 b8200 600 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642354, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642354 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2449 2600 b8200 600 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b8200 600 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 874, 770825, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 875, some 1112, 770825, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770825 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2449 2600 b8200 600 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770825, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770825 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2449 2600 b8200 600 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b8200 600 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b8200 600 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b8200 600 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 37, some 112, 256941, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b8200 600 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b8200 600 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 20, some 26, 385412, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 91, 385412, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 92, some 136, 385412, [src_119], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2449 2600 b8200 600 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b8200 600 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 107, 513883, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 108, some 146, 513883, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b8200 600 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b8200 600 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642354, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2449 2600 b8200 600 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b8200 600 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b8200 600 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b8200 600 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b8200 600 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b8200 600 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 37, some 72, 256941, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2449 2600 b8200 600 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 37, some 54, 256941, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b8200 600 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b8200 600 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b8200 600 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 20, some 26, 385412, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 41, 385412, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 42, some 78, 385412, [src_122], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b8200 600 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 20, some 26, 385412, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 41, 385412, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 42, some 52, 385412, [src_123], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b8200 600 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 20, some 26, 385412, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 40, 385412, [src_124], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 41, some 46, 385412, [src_125], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2449 2600 b8200 600 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b8200 600 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 30, 513883, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 31, some 86, 513883, [src_127], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2449 2600 b8200 600 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 30, 513883, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 52, 513883, [src_128], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2449 2600 b8200 600 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513883, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b8200 600 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b8200 600 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b8200 600 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b8200 600 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b8200 600 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2449 2600 b8200 600 301 600 12 1 0 :=
  (join (plain ⟨301, 600, 12, 1, 0, some 30, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 600, 12, 1, 31, none⟩ 128470 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b8200 600 50 600 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2449 2600 b8200 600 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 36, some 46, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b8200 600 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b8200 600 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b8200 600 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2449 2600 b8200 600 301 600 12 2 0 :=
  (join (plain ⟨301, 600, 12, 2, 0, some 26, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 600, 12, 2, 27, none⟩ 256941 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b8200 600 50 600 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2449 2600 b8200 600 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 20, some 26, 385412, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 40, 385412, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 41, some 42, 385412, [src_125], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2449 2600 b8200 600 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 20, some 26, 385412, [src_130], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 34, 385412, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2449 2600 b8200 600 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b8200 600 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2449 2600 b8200 600 301 600 12 3 0 :=
  (join (plain ⟨301, 600, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 600, 12, 3, 1, none⟩ 385412 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b8200 600 50 600 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b8200 600 := by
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
end B8200

namespace B8700
private theorem band0_a1_sub0 : Tail 2449 2600 b8700 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b8700 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b8700 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b8700 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b8700 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b8700 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b8700 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b8700 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b8700 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b8700 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b8700 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b8700 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b8700 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b8700 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b8700 620 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128470 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2449 2600 b8700 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128470 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2449 2600 b8700 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b8700 620 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 37, some 222, 256941, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256941 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2449 2600 b8700 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 37, some 160, 256941, [src_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256941 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2449 2600 b8700 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b8700 620 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 81, 385412, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 82, some 290, 385412, [src_133], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385412 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2449 2600 b8700 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 47, 385412, [src_134], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 48, some 180, 385412, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385412 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2449 2600 b8700 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b8700 620 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 320, 513883, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 321, some 444, 513883, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513883 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2449 2600 b8700 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513883, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2449 2600 b8700 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b8700 620 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642354, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642354 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2449 2600 b8700 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642354, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642354 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2449 2600 b8700 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b8700 620 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 922, 770825, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 923, some 1112, 770825, [src_138], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770825 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2449 2600 b8700 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770825, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770825 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2449 2600 b8700 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b8700 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b8700 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b8700 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 37, some 112, 256941, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b8700 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b8700 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 25, 385412, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 83, 385412, [src_140], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 84, some 136, 385412, [src_141], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2449 2600 b8700 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b8700 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 118, 513883, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 119, some 146, 513883, [src_142], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b8700 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b8700 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642354, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2449 2600 b8700 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b8700 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b8700 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b8700 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b8700 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b8700 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 36, some 72, 256941, [src_143], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2449 2600 b8700 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 36, some 54, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b8700 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b8700 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b8700 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 25, 385412, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 39, 385412, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 40, some 78, 385412, [src_145], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b8700 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 25, 385412, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 39, 385412, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 40, some 52, 385412, [src_146], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b8700 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 25, 385412, [src_139], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 39, 385412, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 40, some 46, 385412, [src_147], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2449 2600 b8700 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b8700 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 31, 513883, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 32, some 86, 513883, [src_148], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2449 2600 b8700 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 30, 513883, [src_149], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 52, 513883, [src_150], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2449 2600 b8700 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513883, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b8700 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b8700 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b8700 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b8700 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b8700 620 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2449 2600 b8700 620 301 620 12 1 0 :=
  (join (plain ⟨301, 620, 12, 1, 0, some 30, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 1, 31, none⟩ 128470 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b8700 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2449 2600 b8700 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 36, some 46, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b8700 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b8700 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b8700 620 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2449 2600 b8700 620 301 620 12 2 0 :=
  (join (plain ⟨301, 620, 12, 2, 0, some 26, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 2, 27, none⟩ 256941 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b8700 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2449 2600 b8700 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 20, some 26, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 41, 385412, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 42, some 42, 385412, [src_151], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2449 2600 b8700 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 19, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 20, some 26, 385412, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 34, 385412, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2449 2600 b8700 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b8700 620 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2449 2600 b8700 620 301 620 12 3 0 :=
  (join (plain ⟨301, 620, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 620, 12, 3, 1, none⟩ 385412 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b8700 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b8700 620 := by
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

namespace B9150
private theorem band0_a1_sub0 : Tail 2449 2600 b9150 650 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b9150 650 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b9150 650 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b9150 650 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b9150 650 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b9150 650 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b9150 650 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b9150 650 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b9150 650 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b9150 650 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b9150 650 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b9150 650 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b9150 650 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b9150 650 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b9150 650 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128470 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2449 2600 b9150 650 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128470 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2449 2600 b9150 650 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b9150 650 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 36, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 37, some 222, 256941, [src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256941 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2449 2600 b9150 650 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 36, some 160, 256941, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256941 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2449 2600 b9150 650 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b9150 650 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 88, 385412, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 89, some 290, 385412, [src_153], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385412 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2449 2600 b9150 650 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 53, 385412, [src_134], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 54, some 180, 385412, [src_154], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385412 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2449 2600 b9150 650 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b9150 650 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 338, 513883, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 339, some 444, 513883, [src_155], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513883 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2449 2600 b9150 650 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513883, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2449 2600 b9150 650 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b9150 650 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642354, [src_156], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642354 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2449 2600 b9150 650 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642354, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642354 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2449 2600 b9150 650 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b9150 650 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 963, 770825, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 964, some 1112, 770825, [src_157], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770825 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2449 2600 b9150 650 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770825, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770825 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2449 2600 b9150 650 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b9150 650 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b9150 650 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b9150 650 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 36, some 112, 256941, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b9150 650 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b9150 650 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 25, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 88, 385412, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 89, some 136, 385412, [src_153], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2449 2600 b9150 650 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b9150 650 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 127, 513883, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 128, some 146, 513883, [src_161], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b9150 650 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b9150 650 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642354, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2449 2600 b9150 650 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b9150 650 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b9150 650 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b9150 650 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b9150 650 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b9150 650 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 36, some 72, 256941, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2449 2600 b9150 650 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 36, some 54, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b9150 650 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b9150 650 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b9150 650 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 25, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 40, 385412, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 41, some 78, 385412, [src_164], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b9150 650 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 25, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 40, 385412, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 41, some 52, 385412, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b9150 650 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 25, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 40, 385412, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 41, some 46, 385412, [src_125], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2449 2600 b9150 650 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b9150 650 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 33, 513883, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 34, some 86, 513883, [src_166], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2449 2600 b9150 650 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 31, 513883, [src_149], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 52, 513883, [src_167], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2449 2600 b9150 650 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513883, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b9150 650 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b9150 650 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b9150 650 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b9150 650 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b9150 650 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2449 2600 b9150 650 301 650 12 1 0 :=
  (join (plain ⟨301, 650, 12, 1, 0, some 30, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 650, 12, 1, 31, none⟩ 128470 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b9150 650 50 650 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2449 2600 b9150 650 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 35, some 46, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b9150 650 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 35, some 38, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b9150 650 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b9150 650 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2449 2600 b9150 650 301 650 12 2 0 :=
  (join (plain ⟨301, 650, 12, 2, 0, some 26, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 650, 12, 2, 27, none⟩ 256941 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b9150 650 50 650 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2449 2600 b9150 650 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 19, some 25, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 39, 385412, [src_144], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 40, some 42, 385412, [src_147], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2449 2600 b9150 650 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 19, some 25, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 34, 385412, [src_168], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2449 2600 b9150 650 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b9150 650 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2449 2600 b9150 650 301 650 12 3 0 :=
  (join (plain ⟨301, 650, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 650, 12, 3, 1, none⟩ 385412 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b9150 650 50 650 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b9150 650 := by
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
end B9150

namespace B9650
private theorem band0_a1_sub0 : Tail 2449 2600 b9650 660 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b9650 660 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b9650 660 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b9650 660 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b9650 660 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b9650 660 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b9650 660 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b9650 660 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b9650 660 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b9650 660 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b9650 660 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b9650 660 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b9650 660 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b9650 660 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b9650 660 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128470 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2449 2600 b9650 660 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128470 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2449 2600 b9650 660 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b9650 660 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 36, some 222, 256941, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256941 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2449 2600 b9650 660 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 36, some 160, 256941, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256941 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2449 2600 b9650 660 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b9650 660 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 97, 385412, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 98, some 290, 385412, [src_169], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385412 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2449 2600 b9650 660 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 59, 385412, [src_134], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 60, some 180, 385412, [src_170], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385412 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2449 2600 b9650 660 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b9650 660 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 358, 513883, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 359, some 444, 513883, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513883 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2449 2600 b9650 660 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513883, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2449 2600 b9650 660 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b9650 660 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642354, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642354 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2449 2600 b9650 660 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642354, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642354 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2449 2600 b9650 660 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b9650 660 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 1009, 770825, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 1010, some 1112, 770825, [src_173], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770825 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2449 2600 b9650 660 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770825, [src_174], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770825 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2449 2600 b9650 660 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b9650 660 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b9650 660 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b9650 660 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 36, some 112, 256941, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b9650 660 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b9650 660 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 26, 385412, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 109, 385412, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 110, some 136, 385412, [src_176], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2449 2600 b9650 660 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b9650 660 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 138, 513883, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 139, some 146, 513883, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2449 2600 b9650 660 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b9650 660 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642354, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2449 2600 b9650 660 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b9650 660 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b9650 660 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b9650 660 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b9650 660 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b9650 660 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 36, some 72, 256941, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2449 2600 b9650 660 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 36, some 54, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b9650 660 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 36, some 48, 256941, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b9650 660 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b9650 660 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 26, 385412, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 45, 385412, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 46, some 78, 385412, [src_178], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b9650 660 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 26, 385412, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 44, 385412, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 45, some 52, 385412, [src_179], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b9650 660 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 26, 385412, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 43, 385412, [src_124], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 44, some 46, 385412, [src_180], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2449 2600 b9650 660 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b9650 660 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 39, 513883, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 40, some 86, 513883, [src_181], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2449 2600 b9650 660 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 32, 513883, [src_137], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 52, 513883, [src_182], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2449 2600 b9650 660 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513883, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b9650 660 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b9650 660 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b9650 660 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b9650 660 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b9650 660 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2449 2600 b9650 660 301 660 12 1 0 :=
  (join (plain ⟨301, 660, 12, 1, 0, some 30, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 660, 12, 1, 31, none⟩ 128470 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b9650 660 50 660 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2449 2600 b9650 660 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 35, some 46, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b9650 660 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 33, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 34, some 38, 256941, [src_183], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b9650 660 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b9650 660 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2449 2600 b9650 660 301 660 12 2 0 :=
  (join (plain ⟨301, 660, 12, 2, 0, some 26, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 660, 12, 2, 27, none⟩ 256941 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b9650 660 50 660 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2449 2600 b9650 660 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 19, some 26, 385412, [src_175], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 42, 385412, [src_184], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2449 2600 b9650 660 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 19, some 26, 385412, [src_134], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 34, 385412, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2449 2600 b9650 660 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b9650 660 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2449 2600 b9650 660 301 660 12 3 0 :=
  (join (plain ⟨301, 660, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 660, 12, 3, 1, none⟩ 385412 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b9650 660 50 660 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b9650 660 := by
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
end B9650

namespace B10550
private theorem band0_a1_sub0 : Tail 2449 2600 b10550 700 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128470, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2449 2600 b10550 700 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2449 2600 b10550 700 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256941, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2449 2600 b10550 700 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2449 2600 b10550 700 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385412, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2449 2600 b10550 700 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2449 2600 b10550 700 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513883, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2449 2600 b10550 700 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2449 2600 b10550 700 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 642354, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2449 2600 b10550 700 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2449 2600 b10550 700 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770825, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2449 2600 b10550 700 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2449 2600 b10550 700 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 899296, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2449 2600 b10550 700 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2449 2600 b10550 700 24 25 10 1 0 :=
  (join (plain ⟨24, 25, 10, 1, 0, some 180, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 1, 181, none⟩ 128470 515820 15000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))
private theorem band1_a1_sub1 : Tail 2449 2600 b10550 700 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 122, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 123, none⟩ 128470 515820 15000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2449 2600 b10550 700 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2449 2600 b10550 700 24 25 10 2 0 :=
  (join (plain ⟨24, 25, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 2, 36, some 222, 256941, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 2, 223, none⟩ 256941 500820 30000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide))))
private theorem band1_a2_sub1 : Tail 2449 2600 b10550 700 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 36, some 160, 256941, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 161, none⟩ 256941 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2449 2600 b10550 700 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2449 2600 b10550 700 24 25 10 3 0 :=
  (join (plain ⟨24, 25, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 19, some 113, 385412, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 3, 114, some 290, 385412, [src_185], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 3, 291, none⟩ 385412 500820 30000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))))
private theorem band1_a3_sub1 : Tail 2449 2600 b10550 700 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 19, some 73, 385412, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 74, some 180, 385412, [src_186], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 181, none⟩ 385412 500820 30000 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2449 2600 b10550 700 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2449 2600 b10550 700 24 25 10 4 0 :=
  (join (plain ⟨24, 25, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 13, some 395, 513883, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 4, 396, some 444, 513883, [src_187], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 4, 445, none⟩ 513883 470820 60000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band1_a4_sub1 : Tail 2449 2600 b10550 700 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 13, some 216, 513883, [src_188], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 217, none⟩ 513883 500820 30000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2449 2600 b10550 700 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2449 2600 b10550 700 24 25 10 5 0 :=
  (join (plain ⟨24, 25, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 5, 10, some 620, 642354, [src_189], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 5, 621, none⟩ 642354 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide))))
private theorem band1_a5_sub1 : Tail 2449 2600 b10550 700 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 10, some 288, 642354, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 289, none⟩ 642354 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2449 2600 b10550 700 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2449 2600 b10550 700 24 25 10 6 0 :=
  (join (plain ⟨24, 25, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 8, some 1097, 770825, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨24, 25, 10, 6, 1098, some 1112, 770825, [src_190], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨24, 25, 10, 6, 1113, none⟩ 770825 430820 100000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))
private theorem band1_a6_sub1 : Tail 2449 2600 b10550 700 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 7, 770825, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 8, some 366, 770825, [src_174], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 367, none⟩ 770825 470820 60000 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2449 2600 b10550 700 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2449 2600 b10550 700 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 96, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 97, none⟩ 128470 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2449 2600 b10550 700 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2449 2600 b10550 700 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 35, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 36, some 112, 256941, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 113, none⟩ 256941 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2449 2600 b10550 700 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2449 2600 b10550 700 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 19, some 27, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 135, 385412, [src_191], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 136, some 136, 385412, [src_192], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 137, none⟩ 385412 500820 30000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2449 2600 b10550 700 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2449 2600 b10550 700 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 13, some 146, 513883, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 147, none⟩ 513883 500820 30000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide))))
theorem band2_a4 : Tail 2449 2600 b10550 700 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2449 2600 b10550 700 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 9, 642354, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 10, some 166, 642354, [src_193], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 167, none⟩ 642354 500820 30000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2449 2600 b10550 700 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2449 2600 b10550 700 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 70, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 71, none⟩ 128470 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2449 2600 b10550 700 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 54, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 55, none⟩ 128470 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2449 2600 b10550 700 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 50, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 51, none⟩ 128470 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2449 2600 b10550 700 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2449 2600 b10550 700 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 35, some 72, 256941, [src_194], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 73, none⟩ 256941 515820 15000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2449 2600 b10550 700 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 35, some 54, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 55, none⟩ 256941 515820 15000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2449 2600 b10550 700 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 35, some 48, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 49, none⟩ 256941 515820 15000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2449 2600 b10550 700 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2449 2600 b10550 700 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 19, some 27, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 62, 385412, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 63, some 78, 385412, [src_195], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 79, none⟩ 385412 515820 15000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2449 2600 b10550 700 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 19, some 27, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 48, 385412, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 49, some 52, 385412, [src_196], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 53, none⟩ 385412 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2449 2600 b10550 700 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 19, some 27, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 46, 385412, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 385412 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2449 2600 b10550 700 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2449 2600 b10550 700 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 13, some 49, 513883, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 50, some 86, 513883, [src_197], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 87, none⟩ 513883 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2449 2600 b10550 700 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 13, some 34, 513883, [src_126], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 35, some 52, 513883, [src_198], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 53, none⟩ 513883 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2449 2600 b10550 700 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 12, 513883, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 13, some 24, 513883, [src_129], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 513883 265410 265410 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2449 2600 b10550 700 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2449 2600 b10550 700 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 48, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 49, none⟩ 128470 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2449 2600 b10550 700 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 42, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 43, none⟩ 128470 515820 15000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2449 2600 b10550 700 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 36, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 37, none⟩ 128470 515820 15000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2449 2600 b10550 700 161 300 12 1 0 :=
  (join (plain ⟨161, 300, 12, 1, 0, some 32, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 1, 33, none⟩ 128470 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2449 2600 b10550 700 301 700 12 1 0 :=
  (join (plain ⟨301, 700, 12, 1, 0, some 30, 128470, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 700, 12, 1, 31, none⟩ 128470 515820 15000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2449 2600 b10550 700 50 700 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 301) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2449 2600 b10550 700 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 34, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 35, some 46, 256941, [src_103], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 47, none⟩ 256941 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2449 2600 b10550 700 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 33, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 34, some 38, 256941, [src_183], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 39, none⟩ 256941 515820 15000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2449 2600 b10550 700 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 32, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 33, none⟩ 256941 515820 15000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2449 2600 b10550 700 161 300 12 2 0 :=
  (join (plain ⟨161, 300, 12, 2, 0, some 28, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 2, 29, none⟩ 256941 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2449 2600 b10550 700 301 700 12 2 0 :=
  (join (plain ⟨301, 700, 12, 2, 0, some 26, 256941, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 700, 12, 2, 27, none⟩ 256941 515820 15000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2449 2600 b10550 700 50 700 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 301) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2449 2600 b10550 700 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 19, some 27, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 42, 385412, [src_199], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 43, none⟩ 385412 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2449 2600 b10550 700 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 18, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 19, some 27, 385412, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 34, 385412, [src_200], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 385412 515820 15000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2449 2600 b10550 700 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385412 265410 265410 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2449 2600 b10550 700 161 300 12 3 0 :=
  (join (plain ⟨161, 300, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 300, 12, 3, 1, none⟩ 385412 430820 100000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2449 2600 b10550 700 301 700 12 3 0 :=
  (join (plain ⟨301, 700, 12, 3, 0, some 0, 385412, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨301, 700, 12, 3, 1, none⟩ 385412 470820 60000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2449 2600 b10550 700 50 700 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 301) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2449 2600 b10550 700 := by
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
end B10550

end Koala6978.Band2429.BooksRoutes
