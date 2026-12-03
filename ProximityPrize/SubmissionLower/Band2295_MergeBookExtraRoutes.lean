import ProximityPrize.SubmissionLower.Band2295_MergeBookSrc

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6971.Band2295.MergeBookExtraRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6971.Band2295.OrdinaryCell (Row)
open Koala6971.Band2295.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6971.Band2295.MergeBookSrc

def book2147_m5640 : Book := ⟨214700000000000000, 5640, 105300000000000, 1635000000000⟩
def book2080_m6420 : Book := ⟨208000000000000000, 6420, 105300000000000, 1635000000000⟩
def book2070_m6530 : Book := ⟨207000000000000000, 6530, 105300000000000, 1635000000000⟩
def book2046_m6780 : Book := ⟨204600000000000000, 6780, 105300000000000, 1635000000000⟩
def book2012_m7100 : Book := ⟨201200000000000000, 7100, 105300000000000, 1635000000000⟩
def book1976_m7440 : Book := ⟨197600000000000000, 7440, 105300000000000, 1635000000000⟩
def book1962_m7580 : Book := ⟨196200000000000000, 7580, 105300000000000, 1635000000000⟩
def book1951_m7680 : Book := ⟨195100000000000000, 7680, 105300000000000, 1635000000000⟩
def book1945_m7740 : Book := ⟨194500000000000000, 7740, 105300000000000, 1635000000000⟩
def book1930_m7880 : Book := ⟨193000000000000000, 7880, 105300000000000, 1635000000000⟩
def book1923_m7950 : Book := ⟨192300000000000000, 7950, 105300000000000, 1635000000000⟩
def book1913_m8050 : Book := ⟨191300000000000000, 8050, 105300000000000, 1635000000000⟩

namespace Book2147_m5640
private theorem band0_a1_sub0 : Tail 2295 2325 book2147_m5640 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2147_m5640 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2147_m5640 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2147_m5640 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2147_m5640 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2147_m5640 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2147_m5640 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2147_m5640 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2147_m5640 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2147_m5640 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2147_m5640 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2147_m5640 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2147_m5640 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2147_m5640 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2147_m5640 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2147_m5640 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2147_m5640 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2147_m5640 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2147_m5640 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 210, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 211, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_62 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2147_m5640 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2147_m5640 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2147_m5640 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 29, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 30, some 158, 386237, [msrc_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 159, some 184, 386237, [msrc_78], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide))))))
theorem band1_a3 : Tail 2295 2325 book2147_m5640 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2147_m5640 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2147_m5640 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 143, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 144, some 214, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2147_m5640 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2147_m5640 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2147_m5640 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2147_m5640 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2147_m5640 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2147_m5640 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2147_m5640 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2147_m5640 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2147_m5640 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2147_m5640 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2147_m5640 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2147_m5640 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 23, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 28, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 79, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 80, some 249, 386237, [msrc_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2295 2325 book2147_m5640 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2147_m5640 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 61, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 62, some 177, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2147_m5640 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2147_m5640 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 171, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 172, none⟩ 643729 500820 30000 (by decide) (by decide) mrp_132 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2147_m5640 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2147_m5640 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2147_m5640 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2147_m5640 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2147_m5640 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2147_m5640 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 66, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 67, some 95, 257491, [msrc_75, msrc_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2147_m5640 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 63, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 64, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_109 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2147_m5640 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 57, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_46 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2147_m5640 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2147_m5640 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 23, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 28, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 39, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 40, some 106, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 107, some 110, 386237, [msrc_52, msrc_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2147_m5640 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 23, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 28, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 39, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 40, some 55, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2147_m5640 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 23, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 28, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 39, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 40, some 46, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2295 2325 book2147_m5640 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2147_m5640 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 25, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 26, some 52, 514983, [msrc_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 53, some 99, 514983, [msrc_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2147_m5640 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 26, 514983, [msrc_42], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 27, some 46, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 47, some 54, 514983, [msrc_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2147_m5640 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 26, 514983, [msrc_42], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 27, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_142 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2147_m5640 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2147_m5640 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2147_m5640 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2147_m5640 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2147_m5640 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2147_m5640 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2147_m5640 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2147_m5640 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 58, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 59, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_144 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2147_m5640 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 52, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 53, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_147 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2147_m5640 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2147_m5640 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2147_m5640 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2147_m5640 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2147_m5640 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 23, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 28, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 38, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 39, some 43, 386237, [msrc_14], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 44, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_50 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2147_m5640 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 23, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 28, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 37, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 38, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_181 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2147_m5640 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_119 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2147_m5640 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2147_m5640 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2147_m5640 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2147_m5640 620 := by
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
end Book2147_m5640

namespace Book2080_m6420
private theorem band0_a1_sub0 : Tail 2295 2325 book2080_m6420 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2080_m6420 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2080_m6420 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2080_m6420 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2080_m6420 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2080_m6420 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2080_m6420 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2080_m6420 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2080_m6420 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2080_m6420 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2080_m6420 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2080_m6420 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2080_m6420 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2080_m6420 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2080_m6420 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2080_m6420 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2080_m6420 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2080_m6420 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2080_m6420 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 210, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 211, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_62 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2080_m6420 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2080_m6420 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2080_m6420 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 42, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 43, some 184, 386237, [msrc_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2080_m6420 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2080_m6420 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2080_m6420 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 171, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 172, some 214, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2080_m6420 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2080_m6420 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2080_m6420 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2080_m6420 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2080_m6420 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2080_m6420 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2080_m6420 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2080_m6420 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2080_m6420 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2080_m6420 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 38, some 143, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 144, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_129 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2080_m6420 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2080_m6420 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 45, 386237, [msrc_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 46, some 249, 386237, [msrc_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2080_m6420 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2080_m6420 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 80, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 81, some 177, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2080_m6420 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2080_m6420 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 171, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 172, none⟩ 643729 500820 30000 (by decide) (by decide) mrp_132 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2080_m6420 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2080_m6420 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2080_m6420 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2080_m6420 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2080_m6420 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2080_m6420 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 77, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 78, some 95, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2080_m6420 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 59, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2080_m6420 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 65, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 66, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_205 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2080_m6420 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2080_m6420 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 33, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 34, some 79, 386237, [msrc_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 80, some 110, 386237, [msrc_5, msrc_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2080_m6420 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 33, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 34, some 55, 386237, [msrc_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2080_m6420 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 33, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 34, some 46, 386237, [msrc_31], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2080_m6420 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2080_m6420 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 27, 514983, [msrc_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 28, some 78, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 79, some 99, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2080_m6420 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 27, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 28, some 54, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2080_m6420 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 27, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 28, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_175 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2080_m6420 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2080_m6420 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2080_m6420 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2080_m6420 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2080_m6420 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2080_m6420 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2080_m6420 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2080_m6420 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 53, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_18 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2080_m6420 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 49, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 50, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_87 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2080_m6420 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2080_m6420 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2080_m6420 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2080_m6420 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2080_m6420 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 32, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 33, some 46, 386237, [msrc_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_19 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2080_m6420 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 32, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 33, some 43, 386237, [msrc_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 44, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_210 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2080_m6420 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2080_m6420 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2080_m6420 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2080_m6420 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2080_m6420 620 := by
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
end Book2080_m6420

namespace Book2070_m6530
private theorem band0_a1_sub0 : Tail 2295 2325 book2070_m6530 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2070_m6530 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2070_m6530 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2070_m6530 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2070_m6530 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2070_m6530 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2070_m6530 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2070_m6530 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2070_m6530 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2070_m6530 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2070_m6530 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2070_m6530 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2070_m6530 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2070_m6530 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2070_m6530 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2070_m6530 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2070_m6530 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2070_m6530 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2070_m6530 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 210, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 211, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_62 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2070_m6530 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2070_m6530 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2070_m6530 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 44, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 45, some 184, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2070_m6530 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2070_m6530 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2070_m6530 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 175, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 176, some 214, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2070_m6530 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2070_m6530 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2070_m6530 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2070_m6530 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2070_m6530 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2070_m6530 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2070_m6530 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2070_m6530 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2070_m6530 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2070_m6530 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 38, some 127, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2070_m6530 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2070_m6530 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 25, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 58, 386237, [msrc_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 59, some 249, 386237, [msrc_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2070_m6530 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2070_m6530 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 83, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 84, some 177, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2070_m6530 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2070_m6530 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 171, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 172, none⟩ 643729 500820 30000 (by decide) (by decide) mrp_132 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2070_m6530 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2070_m6530 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2070_m6530 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2070_m6530 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2070_m6530 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2070_m6530 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 78, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 79, some 95, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2070_m6530 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 59, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2070_m6530 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 66, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 67, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_235 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2070_m6530 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2070_m6530 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 25, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 35, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 36, some 96, 386237, [msrc_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 97, some 110, 386237, [msrc_52, msrc_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2070_m6530 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 25, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 35, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 55, 386237, [msrc_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2070_m6530 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 25, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 35, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 46, 386237, [msrc_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2070_m6530 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2070_m6530 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 29, some 96, 514983, [msrc_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 97, some 99, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2070_m6530 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 29, some 54, 514983, [msrc_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2070_m6530 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 29, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_237 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2070_m6530 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2070_m6530 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2070_m6530 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2070_m6530 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2070_m6530 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2070_m6530 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2070_m6530 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2070_m6530 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 53, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_18 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2070_m6530 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 49, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 50, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_87 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2070_m6530 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2070_m6530 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2070_m6530 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2070_m6530 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2070_m6530 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 25, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 35, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 43, 386237, [msrc_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 44, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_50 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2070_m6530 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 25, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 34, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_88 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2070_m6530 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2070_m6530 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2070_m6530 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2070_m6530 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2070_m6530 620 := by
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
end Book2070_m6530

namespace Book2046_m6780
private theorem band0_a1_sub0 : Tail 2295 2325 book2046_m6780 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2046_m6780 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2046_m6780 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2046_m6780 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2046_m6780 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2046_m6780 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2046_m6780 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2046_m6780 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2046_m6780 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2046_m6780 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2046_m6780 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2046_m6780 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2046_m6780 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2046_m6780 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2046_m6780 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2046_m6780 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2046_m6780 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2046_m6780 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2046_m6780 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 210, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 211, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_62 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2046_m6780 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2046_m6780 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2046_m6780 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 49, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 50, some 184, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2046_m6780 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2046_m6780 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2046_m6780 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 185, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 186, some 214, 514983, [msrc_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2046_m6780 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2046_m6780 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2046_m6780 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2046_m6780 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2046_m6780 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2046_m6780 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2046_m6780 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2046_m6780 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2046_m6780 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2046_m6780 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 38, some 127, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2046_m6780 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2046_m6780 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 62, 386237, [msrc_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 63, some 249, 386237, [msrc_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2046_m6780 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2046_m6780 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 90, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 91, some 177, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2046_m6780 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2046_m6780 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2046_m6780 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2046_m6780 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2046_m6780 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2046_m6780 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2046_m6780 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2046_m6780 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 82, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 83, some 95, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2046_m6780 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 68, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 69, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_231 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2046_m6780 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 57, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_46 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2046_m6780 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2046_m6780 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 36, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 110, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2046_m6780 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 36, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 37, some 55, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2046_m6780 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 36, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 37, some 46, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2046_m6780 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2046_m6780 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 29, some 99, 514983, [msrc_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2046_m6780 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 29, some 54, 514983, [msrc_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2046_m6780 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 29, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_237 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2046_m6780 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2046_m6780 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2046_m6780 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2046_m6780 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2046_m6780 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2046_m6780 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2046_m6780 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2046_m6780 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 62, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 63, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_239 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2046_m6780 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 56, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 57, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_242 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2046_m6780 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2046_m6780 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2046_m6780 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2046_m6780 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2046_m6780 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 35, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 52, 386237, [msrc_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 53, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_240 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2046_m6780 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 34, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_88 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2046_m6780 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2046_m6780 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2046_m6780 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2046_m6780 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2046_m6780 620 := by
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
end Book2046_m6780

namespace Book2012_m7100
private theorem band0_a1_sub0 : Tail 2295 2325 book2012_m7100 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2012_m7100 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2012_m7100 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2012_m7100 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2012_m7100 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2012_m7100 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2012_m7100 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2012_m7100 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2012_m7100 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2012_m7100 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2012_m7100 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2012_m7100 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2012_m7100 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2012_m7100 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2012_m7100 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2012_m7100 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2012_m7100 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2012_m7100 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2012_m7100 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2012_m7100 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2012_m7100 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2012_m7100 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 56, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 57, some 456, 386237, [msrc_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 457, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_278 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2012_m7100 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2012_m7100 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2012_m7100 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 199, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 200, some 214, 514983, [msrc_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2012_m7100 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2012_m7100 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2012_m7100 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2012_m7100 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2012_m7100 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2012_m7100 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2012_m7100 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2012_m7100 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2012_m7100 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2012_m7100 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 38, some 127, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2012_m7100 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2012_m7100 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 82, 386237, [msrc_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 83, some 249, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2012_m7100 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2012_m7100 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 100, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 101, some 177, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2012_m7100 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2012_m7100 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2012_m7100 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2012_m7100 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2012_m7100 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 260, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 261, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_290 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2012_m7100 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2012_m7100 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2012_m7100 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 87, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 88, some 95, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2012_m7100 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 70, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 71, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_291 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2012_m7100 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 68, 257491, [msrc_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 69, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_266 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2012_m7100 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2012_m7100 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 39, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 40, some 110, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2012_m7100 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 39, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 40, some 55, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2012_m7100 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 39, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 40, some 46, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2012_m7100 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2012_m7100 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 99, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2012_m7100 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 54, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2012_m7100 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 30, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_268 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2012_m7100 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2012_m7100 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2012_m7100 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 257, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 258, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_299 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2012_m7100 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2012_m7100 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2012_m7100 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 295, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 296, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_302 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2012_m7100 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2012_m7100 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 64, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 65, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_297 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2012_m7100 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 57, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_273 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2012_m7100 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2012_m7100 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2012_m7100 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2012_m7100 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2012_m7100 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 38, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 39, some 56, 386237, [msrc_14], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 57, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_298 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2012_m7100 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 37, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 38, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_181 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2012_m7100 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2012_m7100 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2012_m7100 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2012_m7100 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2012_m7100 620 := by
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
end Book2012_m7100

namespace Book1976_m7440
private theorem band0_a1_sub0 : Tail 2295 2325 book1976_m7440 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1976_m7440 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1976_m7440 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1976_m7440 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1976_m7440 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1976_m7440 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1976_m7440 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1976_m7440 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1976_m7440 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1976_m7440 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1976_m7440 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1976_m7440 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1976_m7440 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1976_m7440 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1976_m7440 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1976_m7440 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1976_m7440 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1976_m7440 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1976_m7440 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1976_m7440 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1976_m7440 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1976_m7440 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 63, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 64, some 512, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 513, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_333 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1976_m7440 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1976_m7440 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1976_m7440 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1976_m7440 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1976_m7440 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1976_m7440 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1976_m7440 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1976_m7440 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1976_m7440 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1976_m7440 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1976_m7440 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1976_m7440 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1976_m7440 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1976_m7440 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1976_m7440 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 100, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 101, some 249, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1976_m7440 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1976_m7440 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 110, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 111, some 177, 514983, [msrc_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1976_m7440 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1976_m7440 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1976_m7440 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1976_m7440 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1976_m7440 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 266, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 267, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_345 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1976_m7440 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1976_m7440 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1976_m7440 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 93, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 94, some 95, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1976_m7440 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 72, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 73, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_346 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1976_m7440 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 70, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 71, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_350 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1976_m7440 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1976_m7440 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 43, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 44, some 110, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1976_m7440 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 44, some 55, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1976_m7440 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 44, some 46, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book1976_m7440 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1976_m7440 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 31, some 99, 514983, [msrc_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1976_m7440 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 54, 514983, [msrc_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1976_m7440 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 31, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_324 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1976_m7440 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1976_m7440 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 260, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 261, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_352 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1976_m7440 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1976_m7440 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 269, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 270, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_358 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1976_m7440 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 279, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 280, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_359 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1976_m7440 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 300, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 301, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_360 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1976_m7440 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1976_m7440 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 65, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 66, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_353 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1976_m7440 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 59, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 60, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_356 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1976_m7440 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1976_m7440 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1976_m7440 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1976_m7440 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1976_m7440 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 42, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 43, some 62, 386237, [msrc_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 63, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_383 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1976_m7440 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 27, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 40, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 41, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_357 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1976_m7440 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1976_m7440 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1976_m7440 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1976_m7440 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1976_m7440 620 := by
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
end Book1976_m7440

namespace Book1962_m7580
private theorem band0_a1_sub0 : Tail 2295 2325 book1962_m7580 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1962_m7580 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1962_m7580 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1962_m7580 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1962_m7580 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1962_m7580 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1962_m7580 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1962_m7580 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1962_m7580 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1962_m7580 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1962_m7580 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1962_m7580 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1962_m7580 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1962_m7580 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1962_m7580 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1962_m7580 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1962_m7580 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1962_m7580 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1962_m7580 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1962_m7580 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1962_m7580 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1962_m7580 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 66, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 67, some 536, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 537, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_362 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1962_m7580 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1962_m7580 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1962_m7580 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1962_m7580 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1962_m7580 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1962_m7580 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1962_m7580 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1962_m7580 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1962_m7580 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1962_m7580 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1962_m7580 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 266, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 267, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_366 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1962_m7580 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1962_m7580 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1962_m7580 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1962_m7580 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 102, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 103, some 249, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1962_m7580 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1962_m7580 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 114, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 115, some 177, 514983, [msrc_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1962_m7580 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1962_m7580 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1962_m7580 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1962_m7580 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 267, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 268, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_370 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1962_m7580 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1962_m7580 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 269, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 270, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_378 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1962_m7580 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1962_m7580 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 95, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1962_m7580 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 73, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 74, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_375 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1962_m7580 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 71, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 72, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_379 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1962_m7580 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1962_m7580 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 44, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 45, some 110, 386237, [msrc_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1962_m7580 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 44, some 141, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 142, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_202 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1962_m7580 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 44, some 106, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 107, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_380 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book1962_m7580 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1962_m7580 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 32, some 99, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1962_m7580 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 54, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1962_m7580 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 32, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_406 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1962_m7580 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1962_m7580 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1962_m7580 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1962_m7580 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 271, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 272, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_385 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1962_m7580 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 281, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 282, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_386 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1962_m7580 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 302, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 303, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_387 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1962_m7580 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1962_m7580 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 66, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 67, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_382 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1962_m7580 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 59, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 60, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_356 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1962_m7580 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1962_m7580 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1962_m7580 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1962_m7580 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1962_m7580 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 42, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 43, some 62, 386237, [msrc_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 63, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_383 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1962_m7580 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 34, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_88 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1962_m7580 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1962_m7580 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1962_m7580 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1962_m7580 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1962_m7580 620 := by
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
end Book1962_m7580

namespace Book1951_m7680
private theorem band0_a1_sub0 : Tail 2295 2325 book1951_m7680 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1951_m7680 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1951_m7680 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1951_m7680 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1951_m7680 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1951_m7680 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1951_m7680 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1951_m7680 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1951_m7680 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1951_m7680 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1951_m7680 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1951_m7680 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1951_m7680 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1951_m7680 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1951_m7680 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1951_m7680 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1951_m7680 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1951_m7680 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1951_m7680 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1951_m7680 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1951_m7680 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1951_m7680 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 69, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 70, some 184, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1951_m7680 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1951_m7680 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1951_m7680 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1951_m7680 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1951_m7680 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1951_m7680 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1951_m7680 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1951_m7680 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1951_m7680 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1951_m7680 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1951_m7680 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1951_m7680 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1951_m7680 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1951_m7680 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1951_m7680 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 118, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 119, some 249, 386237, [msrc_78, msrc_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1951_m7680 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1951_m7680 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 117, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 118, some 177, 514983, [msrc_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1951_m7680 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1951_m7680 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1951_m7680 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1951_m7680 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1951_m7680 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1951_m7680 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1951_m7680 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1951_m7680 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 95, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1951_m7680 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 59, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1951_m7680 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 71, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 72, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_379 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1951_m7680 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1951_m7680 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 55, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 56, some 110, 386237, [msrc_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1951_m7680 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 47, some 55, 386237, [msrc_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1951_m7680 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2295 2325 book1951_m7680 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1951_m7680 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 31, 514983, [msrc_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 32, some 99, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1951_m7680 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 54, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1951_m7680 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 32, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_406 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1951_m7680 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1951_m7680 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1951_m7680 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1951_m7680 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1951_m7680 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1951_m7680 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1951_m7680 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1951_m7680 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 66, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 67, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_382 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1951_m7680 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 60, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 61, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_410 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1951_m7680 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1951_m7680 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1951_m7680 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1951_m7680 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1951_m7680 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 45, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 46, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_85 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1951_m7680 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 43, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 44, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_210 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1951_m7680 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1951_m7680 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1951_m7680 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1951_m7680 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1951_m7680 620 := by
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
end Book1951_m7680

namespace Book1945_m7740
private theorem band0_a1_sub0 : Tail 2295 2325 book1945_m7740 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1945_m7740 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1945_m7740 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1945_m7740 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1945_m7740 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1945_m7740 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1945_m7740 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1945_m7740 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1945_m7740 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1945_m7740 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1945_m7740 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1945_m7740 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1945_m7740 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1945_m7740 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1945_m7740 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1945_m7740 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1945_m7740 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1945_m7740 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1945_m7740 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1945_m7740 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1945_m7740 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1945_m7740 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 70, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 71, some 184, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1945_m7740 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1945_m7740 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1945_m7740 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_105], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1945_m7740 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1945_m7740 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1945_m7740 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1945_m7740 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1945_m7740 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1945_m7740 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1945_m7740 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1945_m7740 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1945_m7740 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1945_m7740 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1945_m7740 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1945_m7740 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 119, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 120, some 249, 386237, [msrc_78, msrc_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1945_m7740 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1945_m7740 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 119, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 120, some 177, 514983, [msrc_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1945_m7740 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1945_m7740 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1945_m7740 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1945_m7740 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1945_m7740 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1945_m7740 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1945_m7740 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1945_m7740 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 95, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1945_m7740 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 59, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1945_m7740 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 72, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 73, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_405 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1945_m7740 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1945_m7740 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 56, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 57, some 110, 386237, [msrc_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1945_m7740 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 47, some 55, 386237, [msrc_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1945_m7740 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2295 2325 book1945_m7740 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1945_m7740 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 32, 514983, [msrc_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 33, some 99, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1945_m7740 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 54, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1945_m7740 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 32, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_406 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1945_m7740 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1945_m7740 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1945_m7740 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1945_m7740 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1945_m7740 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1945_m7740 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1945_m7740 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1945_m7740 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 53, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_18 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1945_m7740 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 60, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 61, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_410 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1945_m7740 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1945_m7740 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1945_m7740 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1945_m7740 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1945_m7740 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 45, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 46, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_85 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1945_m7740 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 43, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 44, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_210 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1945_m7740 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1945_m7740 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1945_m7740 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1945_m7740 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1945_m7740 620 := by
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
end Book1945_m7740

namespace Book1930_m7880
private theorem band0_a1_sub0 : Tail 2295 2325 book1930_m7880 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1930_m7880 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1930_m7880 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1930_m7880 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1930_m7880 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1930_m7880 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1930_m7880 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1930_m7880 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1930_m7880 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1930_m7880 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1930_m7880 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1930_m7880 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1930_m7880 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1930_m7880 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1930_m7880 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1930_m7880 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1930_m7880 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1930_m7880 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1930_m7880 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1930_m7880 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1930_m7880 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1930_m7880 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 73, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 74, some 184, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1930_m7880 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1930_m7880 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1930_m7880 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_105], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1930_m7880 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1930_m7880 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1930_m7880 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1930_m7880 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1930_m7880 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1930_m7880 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1930_m7880 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1930_m7880 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 271, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 272, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_392 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1930_m7880 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1930_m7880 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1930_m7880 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1930_m7880 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 122, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 123, some 249, 386237, [msrc_78, msrc_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1930_m7880 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1930_m7880 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 123, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 124, some 177, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1930_m7880 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1930_m7880 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1930_m7880 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1930_m7880 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 272, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 273, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_396 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1930_m7880 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1930_m7880 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 274, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 275, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_404 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1930_m7880 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1930_m7880 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 95, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1930_m7880 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 59, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1930_m7880 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 72, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 73, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_405 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1930_m7880 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1930_m7880 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 58, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 59, some 110, 386237, [msrc_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1930_m7880 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 47, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 48, some 55, 386237, [msrc_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1930_m7880 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2295 2325 book1930_m7880 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1930_m7880 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 34, 514983, [msrc_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 35, some 99, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1930_m7880 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 31, 514983, [msrc_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 54, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1930_m7880 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 31, 514983, [msrc_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 32, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_406 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1930_m7880 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1930_m7880 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 267, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 268, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_407 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1930_m7880 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1930_m7880 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1930_m7880 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1930_m7880 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 306, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 307, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_413 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1930_m7880 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1930_m7880 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 53, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_18 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1930_m7880 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 60, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 61, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_410 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1930_m7880 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1930_m7880 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1930_m7880 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1930_m7880 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1930_m7880 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 45, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 46, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_85 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1930_m7880 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 43, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 44, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_210 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1930_m7880 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1930_m7880 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1930_m7880 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1930_m7880 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1930_m7880 620 := by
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
end Book1930_m7880

namespace Book1923_m7950
private theorem band0_a1_sub0 : Tail 2295 2325 book1923_m7950 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1923_m7950 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1923_m7950 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1923_m7950 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1923_m7950 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1923_m7950 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1923_m7950 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1923_m7950 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1923_m7950 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1923_m7950 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1923_m7950 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1923_m7950 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1923_m7950 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1923_m7950 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1923_m7950 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1923_m7950 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1923_m7950 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1923_m7950 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1923_m7950 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1923_m7950 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1923_m7950 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1923_m7950 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 74, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 75, some 184, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1923_m7950 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1923_m7950 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1923_m7950 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_105], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1923_m7950 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1923_m7950 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1923_m7950 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1923_m7950 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1923_m7950 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1923_m7950 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1923_m7950 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1923_m7950 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1923_m7950 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1923_m7950 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1923_m7950 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1923_m7950 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 123, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 124, some 249, 386237, [msrc_78, msrc_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1923_m7950 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1923_m7950 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 125, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 126, some 177, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1923_m7950 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1923_m7950 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1923_m7950 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1923_m7950 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1923_m7950 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1923_m7950 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1923_m7950 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1923_m7950 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 95, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1923_m7950 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 59, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1923_m7950 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 57, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_46 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1923_m7950 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1923_m7950 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 59, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 60, some 110, 386237, [msrc_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1923_m7950 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 47, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 48, some 55, 386237, [msrc_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1923_m7950 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2295 2325 book1923_m7950 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1923_m7950 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 35, 514983, [msrc_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 36, some 99, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1923_m7950 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 32, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 54, 514983, [msrc_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1923_m7950 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 23, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 24, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1923_m7950 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1923_m7950 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1923_m7950 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1923_m7950 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1923_m7950 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1923_m7950 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1923_m7950 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1923_m7950 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 53, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_18 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1923_m7950 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 49, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 50, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_87 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1923_m7950 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1923_m7950 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1923_m7950 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1923_m7950 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1923_m7950 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_19 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1923_m7950 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 43, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 44, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_210 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1923_m7950 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1923_m7950 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1923_m7950 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1923_m7950 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1923_m7950 620 := by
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
end Book1923_m7950

namespace Book1913_m8050
private theorem band0_a1_sub0 : Tail 2295 2325 book1913_m8050 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1913_m8050 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1913_m8050 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1913_m8050 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1913_m8050 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1913_m8050 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1913_m8050 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1913_m8050 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1913_m8050 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1913_m8050 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1913_m8050 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1913_m8050 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1913_m8050 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1913_m8050 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1913_m8050 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1913_m8050 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1913_m8050 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1913_m8050 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1913_m8050 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1913_m8050 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1913_m8050 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1913_m8050 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 76, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 77, some 184, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1913_m8050 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1913_m8050 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1913_m8050 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_105], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1913_m8050 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1913_m8050 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1913_m8050 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1913_m8050 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1913_m8050 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1913_m8050 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1913_m8050 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1913_m8050 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1913_m8050 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1913_m8050 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 127, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1913_m8050 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1913_m8050 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 29, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 30, some 146, 386237, [msrc_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 147, some 249, 386237, [msrc_78, msrc_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1913_m8050 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1913_m8050 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 128, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 129, some 177, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1913_m8050 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1913_m8050 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1913_m8050 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1913_m8050 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1913_m8050 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1913_m8050 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1913_m8050 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1913_m8050 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 95, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1913_m8050 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 59, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1913_m8050 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 57, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_46 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1913_m8050 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1913_m8050 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 29, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 70, 386237, [msrc_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 71, some 110, 386237, [msrc_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1913_m8050 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 29, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 49, 386237, [msrc_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 50, some 55, 386237, [msrc_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1913_m8050 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 29, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 46, 386237, [msrc_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2295 2325 book1913_m8050 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1913_m8050 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 37, 514983, [msrc_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 38, some 99, 514983, [msrc_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1913_m8050 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 32, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 54, 514983, [msrc_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1913_m8050 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 23, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 24, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1913_m8050 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1913_m8050 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1913_m8050 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1913_m8050 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1913_m8050 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1913_m8050 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1913_m8050 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1913_m8050 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 53, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_18 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1913_m8050 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 49, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 50, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_87 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1913_m8050 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1913_m8050 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1913_m8050 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1913_m8050 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1913_m8050 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 29, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 43, 386237, [msrc_36], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 44, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_50 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1913_m8050 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 34, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_88 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1913_m8050 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1913_m8050 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1913_m8050 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1913_m8050 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1913_m8050 620 := by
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
end Book1913_m8050

end Koala6971.Band2295.MergeBookExtraRoutes
