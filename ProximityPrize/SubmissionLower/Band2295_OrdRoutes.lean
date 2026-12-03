import ProximityPrize.SubmissionLower.Band2295_OrdSources

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6971.Band2295.OrdRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6971.Band2295.OrdinaryCell (Row)
open Koala6971.Band2295.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6971.Band2295.OrdSources

def book2242 : Book := ⟨224200000000000000, 4682, 110267996610960, 1810000000000⟩
def book2295 : Book := ⟨229500000000000000, 3601, 105000000000000, 1810000000000⟩
def book2320 : Book := ⟨232000000000000000, 3222, 103000000000000, 1810000000000⟩

namespace Book2242
private theorem band0_a1_sub0 : Tail 2295 2325 book2242 292 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2242 292 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2242 292 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2242 292 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2242 292 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2242 292 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2242 292 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2242 292 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2242 292 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2242 292 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2242 292 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2242 292 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2242 292 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2242 292 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2242 292 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2242 292 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 216, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 217, none⟩ 128745 500820 30000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2242 292 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2242 292 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2242 292 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 40, some 206, 257491, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 207, none⟩ 257491 500820 30000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2242 292 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2242 292 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2242 292 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 22, some 24, 386237, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 25, some 61, 386237, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 62, some 496, 386237, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 497, none⟩ 386237 430820 100000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide))))))
theorem band1_a3 : Tail 2295 2325 book2242 292 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2242 292 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2242 292 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 15, some 114, 514983, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 115, some 816, 514983, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 817, none⟩ 514983 380820 150000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2242 292 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2242 292 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2242 292 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1038, 643729, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1039, none⟩ 643729 265410 265410 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2242 292 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2242 292 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2242 292 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1039, 772475, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1040, none⟩ 772475 265410 265410 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2242 292 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2242 292 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 216, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 217, none⟩ 128745 470820 60000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2242 292 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2242 292 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 117, 257491, [src_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 118, none⟩ 257491 515820 15000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2242 292 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2242 292 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 22, some 22, 386237, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 24, 386237, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 28, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 61, 386237, [src_13], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 62, some 325, 386237, [src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 326, none⟩ 386237 430820 100000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide))))))))
theorem band2_a3 : Tail 2295 2325 book2242 292 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2242 292 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 15, some 43, 514983, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 44, some 237, 514983, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 238, none⟩ 514983 470820 60000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2242 292 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2242 292 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 136, 643729, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 137, some 601, 643729, [src_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 602, none⟩ 643729 265410 265410 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2295 2325 book2242 292 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2242 292 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 217, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 218, none⟩ 128745 470820 60000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2242 292 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 220, none⟩ 128745 430820 100000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2242 292 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 220, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 221, none⟩ 128745 430820 100000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2242 292 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2242 292 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 39, some 61, 257491, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 62, some 207, 257491, [src_18, src_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 208, none⟩ 257491 470820 60000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2242 292 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 39, some 60, 257491, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 61, none⟩ 257491 515820 15000 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2242 292 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 57, 257491, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2242 292 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2242 292 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 22, some 22, 386237, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 24, 386237, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 28, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 36, 386237, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 73, 386237, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 74, some 249, 386237, [src_22, src_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 250, none⟩ 386237 430820 100000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2242 292 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 22, some 22, 386237, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 24, 386237, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 28, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 36, 386237, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 37, some 54, 386237, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 55, none⟩ 386237 515820 15000 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2242 292 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 22, some 22, 386237, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 24, 386237, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 28, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 35, 386237, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 46, 386237, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2295 2325 book2242 292 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2242 292 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 15, some 23, 514983, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 24, some 35, 514983, [src_25], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 36, some 95, 514983, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 96, none⟩ 514983 500820 30000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2242 292 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 23, 514983, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 24, some 31, 514983, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 54, 514983, [src_27], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2242 292 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 23, 514983, [src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 24, none⟩ 514983 265410 265410 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2242 292 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2242 292 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 217, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 218, none⟩ 128745 430820 100000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2242 292 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 220, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 221, none⟩ 128745 380820 150000 (by decide) (by decide) rp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2242 292 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 228, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 229, none⟩ 128745 380820 150000 (by decide) (by decide) rp_29 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2242 292 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 240, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 241, none⟩ 128745 380820 150000 (by decide) (by decide) rp_32 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2242 292 50 292 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2295 2325 book2242 292 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 54, 257491, [src_30], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 55, none⟩ 257491 515820 15000 (by decide) (by decide) rp_24 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2242 292 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 49, 257491, [src_32, src_33], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 50, none⟩ 257491 515820 15000 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2242 292 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) rp_30 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2242 292 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2242 292 50 292 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2295 2325 book2242 292 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 22, some 22, 386237, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 24, 386237, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 28, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 35, 386237, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 44, 386237, [src_31], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 45, none⟩ 386237 515820 15000 (by decide) (by decide) rp_25 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2242 292 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 22, some 22, 386237, [src_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 24, 386237, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 28, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 34, 386237, [src_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) rp_28 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2242 292 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) rp_31 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2242 292 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) rp_34 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2242 292 50 292 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2242 292 := by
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
end Book2242

namespace Book2295
private theorem band0_a1_sub0 : Tail 2295 2325 book2295 292 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2295 292 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2295 292 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2295 292 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2295 292 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2295 292 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2295 292 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2295 292 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2295 292 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2295 292 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2295 292 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2295 292 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2295 292 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2295 292 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2295 292 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2295 292 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2295 2325 book2295 292 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2295 292 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2295 292 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2295 2325 book2295 292 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2295 292 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2295 292 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2295 2325 book2295 292 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2295 292 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2295 292 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2295 2325 book2295 292 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2295 292 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2295 292 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2295 2325 book2295 292 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2295 292 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2295 292 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2295 2325 book2295 292 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2295 292 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 205, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 206, none⟩ 128745 500820 30000 (by decide) (by decide) rp_35 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2295 292 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2295 292 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 42, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 43, some 140, 257491, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 141, none⟩ 257491 500820 30000 (by decide) (by decide) rp_36 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2295 292 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2295 292 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 24, 386237, [src_36], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 26, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 31, 386237, [src_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 32, some 76, 386237, [src_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 77, some 345, 386237, [src_39], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 346, none⟩ 386237 430820 100000 (by decide) (by decide) rp_37 (by decide) (by decide) (by decide))))))))
theorem band2_a3 : Tail 2295 2325 book2295 292 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2295 292 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 17, some 40, 514983, [src_40], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 41, some 193, 514983, [src_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 194, none⟩ 514983 500820 30000 (by decide) (by decide) rp_38 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2295 292 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2295 292 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 12, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 13, some 118, 643729, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 119, some 503, 643729, [src_43], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 504, none⟩ 643729 380820 150000 (by decide) (by decide) rp_39 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2295 2325 book2295 292 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2295 292 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 206, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 207, none⟩ 128745 470820 60000 (by decide) (by decide) rp_40 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2295 292 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 209, none⟩ 128745 430820 100000 (by decide) (by decide) rp_44 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2295 292 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 209, none⟩ 128745 430820 100000 (by decide) (by decide) rp_47 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2295 292 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2295 292 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 41, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 42, some 71, 257491, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 72, some 279, 257491, [src_45, src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 280, none⟩ 257491 430820 100000 (by decide) (by decide) rp_41 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2295 292 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 41, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 42, some 60, 257491, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 61, none⟩ 257491 515820 15000 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2295 292 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 40, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 41, some 57, 257491, [src_57], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2295 292 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2295 292 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 24, 386237, [src_36], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 26, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 29, 386237, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 35, 386237, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 36, some 55, 386237, [src_29], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 56, some 148, 386237, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 149, none⟩ 386237 470820 60000 (by decide) (by decide) rp_42 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2295 292 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 26, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 29, 386237, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 35, 386237, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 43, 386237, [src_31], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 44, some 71, 386237, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 72, none⟩ 386237 500820 30000 (by decide) (by decide) rp_45 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2295 292 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 26, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 29, 386237, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 35, 386237, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 43, 386237, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 44, some 51, 386237, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 52, none⟩ 386237 515820 15000 (by decide) (by decide) rp_48 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2295 2325 book2295 292 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2295 292 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 17, some 23, 514983, [src_40], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 24, some 29, 514983, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 53, 514983, [src_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 54, some 151, 514983, [src_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 152, none⟩ 514983 470820 60000 (by decide) (by decide) rp_43 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2295 292 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 17, some 23, 514983, [src_55], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 24, some 29, 514983, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 36, 514983, [src_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 37, some 64, 514983, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 65, none⟩ 514983 380820 150000 (by decide) (by decide) rp_46 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2295 292 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 17, some 23, 514983, [src_55], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 24, none⟩ 514983 265410 265410 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2295 292 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2295 292 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 206, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 207, none⟩ 128745 430820 100000 (by decide) (by decide) rp_49 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2295 292 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 209, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 210, none⟩ 128745 430820 100000 (by decide) (by decide) rp_52 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2295 292 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 217, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 218, none⟩ 128745 380820 150000 (by decide) (by decide) rp_55 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2295 292 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) rp_58 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2295 292 50 292 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2295 2325 book2295 292 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 40, some 53, 257491, [src_0], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) rp_50 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2295 292 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 38, some 50, 257491, [src_28, src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 51, none⟩ 257491 500820 30000 (by decide) (by decide) rp_53 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2295 292 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 36, none⟩ 257491 515820 15000 (by decide) (by decide) rp_56 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2295 292 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2295 292 50 292 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2295 2325 book2295 292 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 26, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 29, 386237, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 34, 386237, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 35, some 41, 386237, [src_58], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 42, some 46, 386237, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) rp_51 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2295 292 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 26, 386237, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 29, 386237, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 30, some 33, 386237, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 38, 386237, [src_63, src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 39, none⟩ 386237 500820 30000 (by decide) (by decide) rp_54 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2295 292 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 25, none⟩ 386237 265410 265410 (by decide) (by decide) rp_57 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2295 292 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 25, none⟩ 386237 265410 265410 (by decide) (by decide) rp_59 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2295 292 50 292 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2295 292 := by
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
end Book2295

namespace Book2320
private theorem band0_a1_sub0 : Tail 2295 2325 book2320 292 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2320 292 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2320 292 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2320 292 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2320 292 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2320 292 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2320 292 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2320 292 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2320 292 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2320 292 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2320 292 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2320 292 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2320 292 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2320 292 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2320 292 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2320 292 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2295 2325 book2320 292 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2320 292 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2320 292 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2295 2325 book2320 292 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2320 292 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2320 292 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2295 2325 book2320 292 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2320 292 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2320 292 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2295 2325 book2320 292 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2320 292 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2320 292 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2295 2325 book2320 292 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2320 292 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2320 292 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2295 2325 book2320 292 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2320 292 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 199, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 200, none⟩ 128745 500820 30000 (by decide) (by decide) rp_60 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2320 292 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2320 292 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 43, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 44, some 142, 257491, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 143, none⟩ 257491 500820 30000 (by decide) (by decide) rp_61 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2320 292 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2320 292 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 27, 386237, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 36, 386237, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 37, some 114, 386237, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 115, some 486, 386237, [src_68, src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 487, none⟩ 386237 380820 150000 (by decide) (by decide) rp_62 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2295 2325 book2320 292 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2320 292 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 17, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 18, some 38, 514983, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 39, some 166, 514983, [src_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 167, none⟩ 514983 500820 30000 (by decide) (by decide) rp_63 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2320 292 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2320 292 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 12, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 13, some 107, 643729, [src_42], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 108, some 451, 643729, [src_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 452, none⟩ 643729 380820 150000 (by decide) (by decide) rp_64 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2295 2325 book2320 292 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2320 292 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 200, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 201, none⟩ 128745 470820 60000 (by decide) (by decide) rp_65 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2320 292 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 202, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 203, none⟩ 128745 470820 60000 (by decide) (by decide) rp_69 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2320 292 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 203, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 204, none⟩ 128745 430820 100000 (by decide) (by decide) rp_73 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2320 292 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2320 292 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 42, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 43, some 66, 257491, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 67, some 230, 257491, [src_73, src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 231, none⟩ 257491 430820 100000 (by decide) (by decide) rp_66 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2320 292 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 42, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 43, some 59, 257491, [src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) rp_70 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2320 292 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 41, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 42, some 57, 257491, [src_52], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2320 292 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2320 292 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 27, 386237, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 30, 386237, [src_75], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 31, some 36, 386237, [src_76], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 56, 386237, [src_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 57, some 143, 386237, [src_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 144, none⟩ 386237 470820 60000 (by decide) (by decide) rp_67 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2320 292 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 27, 386237, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 30, 386237, [src_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 31, some 35, 386237, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 42, 386237, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 43, some 64, 386237, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 65, none⟩ 386237 500820 30000 (by decide) (by decide) rp_71 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2320 292 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 27, 386237, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 30, 386237, [src_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 31, some 35, 386237, [src_76], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 42, 386237, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 43, some 48, 386237, [src_82], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 49, none⟩ 386237 515820 15000 (by decide) (by decide) rp_74 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2295 2325 book2320 292 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2320 292 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 17, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 18, some 23, 514983, [src_78], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 24, some 28, 514983, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 29, some 43, 514983, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 44, some 107, 514983, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 108, none⟩ 514983 500820 30000 (by decide) (by decide) rp_68 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2320 292 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 17, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 18, some 23, 514983, [src_78], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 24, some 28, 514983, [src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 29, some 32, 514983, [src_83], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 43, 514983, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 44, some 83, 514983, [src_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 84, none⟩ 514983 380820 150000 (by decide) (by decide) rp_72 (by decide) (by decide) (by decide))))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2320 292 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 17, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 18, some 23, 514983, [src_78], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 24, none⟩ 514983 265410 265410 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2320 292 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2320 292 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 201, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 202, none⟩ 128745 430820 100000 (by decide) (by decide) rp_75 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2320 292 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 204, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 205, none⟩ 128745 430820 100000 (by decide) (by decide) rp_77 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2320 292 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 212, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 213, none⟩ 128745 380820 150000 (by decide) (by decide) rp_79 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2320 292 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 224, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 225, none⟩ 128745 380820 150000 (by decide) (by decide) rp_81 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2320 292 50 292 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2295 2325 book2320 292 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 40, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 41, some 53, 257491, [src_57, src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) rp_50 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2320 292 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 38, some 49, 257491, [src_28, src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 50, none⟩ 257491 515820 15000 (by decide) (by decide) rp_27 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2320 292 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 36, none⟩ 257491 515820 15000 (by decide) (by decide) rp_56 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2320 292 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) rp_33 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2320 292 50 292 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2295 2325 book2320 292 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 27, 386237, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 30, 386237, [src_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 31, some 35, 386237, [src_76], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 41, 386237, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 42, some 45, 386237, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 46, none⟩ 386237 515820 15000 (by decide) (by decide) rp_76 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2320 292 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 27, 386237, [src_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 30, 386237, [src_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 31, some 33, 386237, [src_81], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 37, 386237, [src_63, src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 38, none⟩ 386237 500820 30000 (by decide) (by decide) rp_78 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2320 292 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 26, none⟩ 386237 265410 265410 (by decide) (by decide) rp_80 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2320 292 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 25, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 26, none⟩ 386237 265410 265410 (by decide) (by decide) rp_82 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2320 292 50 292 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2320 292 := by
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
end Book2320

end Koala6971.Band2295.OrdRoutes
