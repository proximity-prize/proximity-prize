import ProximityPrize.SubmissionLower.Band2295_MergeBookSrc

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6971.Band2295.MergeBookRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6971.Band2295.OrdinaryCell (Row)
open Koala6971.Band2295.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6971.Band2295.MergeBookSrc

def book2285_m3660 : Book := ⟨228500000000000000, 3660, 105300000000000, 1635000000000⟩
def book2260_m4200 : Book := ⟨226000000000000000, 4200, 105300000000000, 1635000000000⟩
def book2225_m4682 : Book := ⟨222500000000000000, 4682, 105300000000000, 1635000000000⟩
def book2190_m5100 : Book := ⟨219000000000000000, 5100, 105300000000000, 1635000000000⟩
def book2155_m5500 : Book := ⟨215500000000000000, 5500, 105300000000000, 1635000000000⟩
def book2130_m5800 : Book := ⟨213000000000000000, 5800, 105300000000000, 1635000000000⟩
def book2095_m6250 : Book := ⟨209500000000000000, 6250, 105300000000000, 1635000000000⟩
def book2055_m6650 : Book := ⟨205500000000000000, 6650, 105300000000000, 1635000000000⟩
def book2025_m6950 : Book := ⟨202500000000000000, 6950, 105300000000000, 1635000000000⟩
def book2015_m7050 : Book := ⟨201500000000000000, 7050, 105300000000000, 1635000000000⟩
def book2000_m7200 : Book := ⟨200000000000000000, 7200, 105300000000000, 1635000000000⟩
def book1980_m7400 : Book := ⟨198000000000000000, 7400, 105300000000000, 1635000000000⟩
def book1965_m7550 : Book := ⟨196500000000000000, 7550, 105300000000000, 1635000000000⟩
def book1935_m7800 : Book := ⟨193500000000000000, 7800, 105300000000000, 1635000000000⟩

namespace Book2285_m3660
private theorem band0_a1_sub0 : Tail 2295 2325 book2285_m3660 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2285_m3660 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2285_m3660 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2285_m3660 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2285_m3660 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2285_m3660 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2285_m3660 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2285_m3660 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2285_m3660 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2285_m3660 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2285_m3660 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2285_m3660 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2285_m3660 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2285_m3660 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2285_m3660 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2285_m3660 620 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2295 2325 book2285_m3660 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2285_m3660 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2285_m3660 620 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2295 2325 book2285_m3660 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2285_m3660 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2285_m3660 620 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2295 2325 book2285_m3660 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2285_m3660 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2285_m3660 620 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2295 2325 book2285_m3660 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2285_m3660 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2285_m3660 620 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2295 2325 book2285_m3660 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2285_m3660 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2285_m3660 620 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2295 2325 book2285_m3660 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2285_m3660 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 208, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_0 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2285_m3660 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2285_m3660 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 42, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 43, some 142, 257491, [msrc_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 143, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_1 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2285_m3660 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2285_m3660 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 24, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 26, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 31, 386237, [msrc_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 32, some 77, 386237, [msrc_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 78, some 349, 386237, [msrc_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 350, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_2 (by decide) (by decide) (by decide))))))))
theorem band2_a3 : Tail 2295 2325 book2285_m3660 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2285_m3660 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 17, some 41, 514983, [msrc_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 42, some 196, 514983, [msrc_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 197, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_3 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2285_m3660 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2285_m3660 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 12, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 13, some 121, 643729, [msrc_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 122, some 509, 643729, [msrc_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 510, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_4 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2295 2325 book2285_m3660 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2285_m3660 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 208, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 209, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_5 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2285_m3660 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 211, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_9 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2285_m3660 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 211, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 212, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_13 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2285_m3660 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2285_m3660 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 41, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 42, some 72, 257491, [msrc_10], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 73, some 282, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 283, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_6 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2285_m3660 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 41, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 42, some 61, 257491, [msrc_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 62, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_10 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2285_m3660 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 40, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 41, some 58, 257491, [msrc_22], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 59, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_14 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2285_m3660 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2285_m3660 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 24, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 26, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 30, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 31, some 37, 386237, [msrc_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 38, some 67, 386237, [msrc_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 68, some 169, 386237, [msrc_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 170, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_7 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2285_m3660 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 24, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 26, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 30, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 31, some 37, 386237, [msrc_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 38, some 49, 386237, [msrc_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 50, some 92, 386237, [msrc_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 93, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_11 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2285_m3660 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 24, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 26, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 30, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 31, some 37, 386237, [msrc_13], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 38, some 45, 386237, [msrc_14], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 46, some 56, 386237, [msrc_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 57, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_15 (by decide) (by decide) (by decide)))))))))
theorem band3_a3 : Tail 2295 2325 book2285_m3660 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2285_m3660 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 17, some 23, 514983, [msrc_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 24, some 29, 514983, [msrc_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 55, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 56, some 153, 514983, [msrc_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 154, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_8 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2285_m3660 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 17, some 23, 514983, [msrc_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 24, some 29, 514983, [msrc_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 37, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 38, some 66, 514983, [msrc_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 67, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_12 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2285_m3660 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 16, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 17, some 23, 514983, [msrc_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 24, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2285_m3660 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2285_m3660 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 207, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 208, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_17 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2285_m3660 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 210, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 211, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_20 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2285_m3660 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 219, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_23 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2285_m3660 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 230, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 231, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_26 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2285_m3660 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 256, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_29 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2285_m3660 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2285_m3660 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 40, some 53, 257491, [msrc_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_18 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2285_m3660 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 38, some 50, 257491, [msrc_29, msrc_30], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 51, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2285_m3660 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 36, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_24 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2285_m3660 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2285_m3660 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2285_m3660 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2285_m3660 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 24, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 26, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 29, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 34, 386237, [msrc_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 35, some 41, 386237, [msrc_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 42, some 46, 386237, [msrc_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_19 (by decide) (by decide) (by decide)))))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2285_m3660 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 26, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 29, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 30, some 33, 386237, [msrc_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 38, 386237, [msrc_31, msrc_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 39, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_22 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2285_m3660 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 25, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_25 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2285_m3660 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 25, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_28 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2285_m3660 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 24, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 25, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_31 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2285_m3660 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2285_m3660 620 := by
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
end Book2285_m3660

namespace Book2260_m4200
private theorem band0_a1_sub0 : Tail 2295 2325 book2260_m4200 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2260_m4200 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2260_m4200 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2260_m4200 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2260_m4200 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2260_m4200 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2260_m4200 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2260_m4200 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2260_m4200 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2260_m4200 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2260_m4200 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2260_m4200 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2260_m4200 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2260_m4200 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2260_m4200 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2260_m4200 620 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2295 2325 book2260_m4200 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2260_m4200 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2260_m4200 620 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2295 2325 book2260_m4200 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2260_m4200 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2260_m4200 620 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2295 2325 book2260_m4200 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2260_m4200 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2260_m4200 620 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2295 2325 book2260_m4200 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2260_m4200 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2260_m4200 620 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2295 2325 book2260_m4200 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2260_m4200 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2260_m4200 620 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2295 2325 book2260_m4200 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2260_m4200 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 212, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 213, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_32 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2260_m4200 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2260_m4200 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 40, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 41, some 127, 257491, [msrc_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 128, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_33 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2260_m4200 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2260_m4200 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 23, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 25, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 29, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 30, some 65, 386237, [msrc_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 66, some 309, 386237, [msrc_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 310, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_34 (by decide) (by decide) (by decide))))))))
theorem band2_a3 : Tail 2295 2325 book2260_m4200 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2260_m4200 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 15, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 16, some 37, 514983, [msrc_37], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 38, some 177, 514983, [msrc_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 178, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_35 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2260_m4200 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2260_m4200 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 11, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 12, some 125, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 126, some 537, 643729, [msrc_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 538, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_36 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2295 2325 book2260_m4200 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2260_m4200 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 213, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 214, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_37 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2260_m4200 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 215, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 216, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_41 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2260_m4200 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 216, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 217, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_45 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2260_m4200 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2260_m4200 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 40, some 61, 257491, [msrc_24], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 62, some 196, 257491, [msrc_39, msrc_40], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 197, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_38 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2260_m4200 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 40, some 59, 257491, [msrc_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_42 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2260_m4200 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 39, some 57, 257491, [msrc_46], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_46 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2260_m4200 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2260_m4200 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 23, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 25, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 29, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 36, 386237, [msrc_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 68, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 69, some 179, 386237, [msrc_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 180, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_39 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2260_m4200 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 23, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 25, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 29, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 36, 386237, [msrc_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 37, some 50, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 51, some 98, 386237, [msrc_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 99, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_43 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2260_m4200 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 23, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 25, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 29, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 36, 386237, [msrc_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 37, some 46, 386237, [msrc_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2295 2325 book2260_m4200 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2260_m4200 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 15, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 16, some 22, 514983, [msrc_42], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 23, some 29, 514983, [msrc_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 60, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 61, some 179, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 180, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_40 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2260_m4200 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 15, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 16, some 22, 514983, [msrc_42], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 23, some 29, 514983, [msrc_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 41, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 42, some 88, 514983, [msrc_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 89, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_44 (by decide) (by decide) (by decide)))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2260_m4200 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 15, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 16, some 23, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 24, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_16 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2260_m4200 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2260_m4200 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 212, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 213, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_48 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2260_m4200 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 215, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 216, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_51 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2260_m4200 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 222, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 223, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_54 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2260_m4200 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 234, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 235, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_57 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2260_m4200 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 259, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 260, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_59 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2260_m4200 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2260_m4200 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 39, some 54, 257491, [msrc_46], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 55, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_49 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2260_m4200 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 37, some 51, 257491, [msrc_48, msrc_30], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 52, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_52 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2260_m4200 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2260_m4200 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2260_m4200 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2260_m4200 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2260_m4200 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 23, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 25, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 29, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 35, 386237, [msrc_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 43, 386237, [msrc_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 44, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_50 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2260_m4200 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 23, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 25, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 28, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 33, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 34, some 39, 386237, [msrc_31, msrc_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 40, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_53 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2260_m4200 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_56 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2260_m4200 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 24, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_58 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2260_m4200 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 24, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_60 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2260_m4200 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2260_m4200 620 := by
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
end Book2260_m4200

namespace Book2225_m4682
private theorem band0_a1_sub0 : Tail 2295 2325 book2225_m4682 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2225_m4682 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2225_m4682 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2225_m4682 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2225_m4682 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2225_m4682 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2225_m4682 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2225_m4682 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2225_m4682 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2225_m4682 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2225_m4682 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2225_m4682 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2225_m4682 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2225_m4682 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2225_m4682 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2225_m4682 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 220, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_61 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2225_m4682 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2225_m4682 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2225_m4682 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 40, some 210, 257491, [msrc_24], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 211, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_62 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2225_m4682 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2225_m4682 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2225_m4682 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 22, some 26, 386237, [msrc_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 27, some 89, 386237, [msrc_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 90, some 653, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 654, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_63 (by decide) (by decide) (by decide))))))
theorem band1_a3 : Tail 2295 2325 book2225_m4682 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2225_m4682 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2225_m4682 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 15, some 117, 514983, [msrc_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 118, some 829, 514983, [msrc_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 830, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_64 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2225_m4682 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2225_m4682 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2225_m4682 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1054, 643729, [msrc_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1055, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_65 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2225_m4682 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2225_m4682 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2225_m4682 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1058, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1059, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_66 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2225_m4682 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2225_m4682 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 219, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 220, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_67 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2225_m4682 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2225_m4682 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 40, some 132, 257491, [msrc_24], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 133, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_68 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2225_m4682 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2225_m4682 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 22, some 22, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 24, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 28, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 63, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 64, some 332, 386237, [msrc_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 333, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_69 (by decide) (by decide) (by decide))))))))
theorem band2_a3 : Tail 2295 2325 book2225_m4682 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2225_m4682 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 15, some 46, 514983, [msrc_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 47, some 242, 514983, [msrc_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 243, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_70 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2225_m4682 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2225_m4682 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 140, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 141, some 613, 643729, [msrc_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 614, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_71 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2295 2325 book2225_m4682 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2225_m4682 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 220, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 221, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_72 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2225_m4682 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 222, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 223, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_76 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2225_m4682 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 223, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 224, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_79 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2225_m4682 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2225_m4682 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 39, some 62, 257491, [msrc_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 63, some 212, 257491, [msrc_39, msrc_40], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 213, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_73 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2225_m4682 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 39, some 61, 257491, [msrc_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 62, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_10 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2225_m4682 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 39, some 59, 257491, [msrc_46], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_80 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2225_m4682 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2225_m4682 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 22, some 22, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 24, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 28, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 36, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 75, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 76, some 256, 386237, [msrc_63, msrc_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 257, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_74 (by decide) (by decide) (by decide)))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2225_m4682 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 22, some 22, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 24, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 28, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 36, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 37, some 56, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 57, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_77 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2225_m4682 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 22, some 22, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 24, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 28, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 36, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 37, some 48, 386237, [msrc_41], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 49, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_81 (by decide) (by decide) (by decide))))))))
theorem band3_a3 : Tail 2295 2325 book2225_m4682 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2225_m4682 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 15, some 24, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 25, some 37, 514983, [msrc_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 38, some 104, 514983, [msrc_21], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 105, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_75 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2225_m4682 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 24, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 25, some 32, 514983, [msrc_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 33, some 60, 514983, [msrc_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 61, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_78 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2225_m4682 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 24, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 25, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_82 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2225_m4682 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2225_m4682 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 218, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 219, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_83 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2225_m4682 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 221, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 222, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_86 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2225_m4682 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 229, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 230, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_89 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2225_m4682 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 240, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 241, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_90 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2225_m4682 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 264, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 265, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_92 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2225_m4682 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2225_m4682 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 55, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 56, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_84 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2225_m4682 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 49, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 50, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_87 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2225_m4682 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2225_m4682 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2225_m4682 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2225_m4682 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2225_m4682 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 22, some 22, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 24, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 28, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 35, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 45, 386237, [msrc_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 46, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_85 (by decide) (by decide) (by decide))))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2225_m4682 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 22, some 22, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 23, some 24, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 28, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 34, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_88 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2225_m4682 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_56 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2225_m4682 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_91 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2225_m4682 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 24, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_60 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2225_m4682 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2225_m4682 620 := by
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
end Book2225_m4682

namespace Book2190_m5100
private theorem band0_a1_sub0 : Tail 2295 2325 book2190_m5100 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2190_m5100 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2190_m5100 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2190_m5100 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2190_m5100 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2190_m5100 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2190_m5100 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2190_m5100 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2190_m5100 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2190_m5100 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2190_m5100 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2190_m5100 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2190_m5100 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2190_m5100 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2190_m5100 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2190_m5100 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 226, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 227, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_93 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2190_m5100 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2190_m5100 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2190_m5100 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 39, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 40, some 229, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 230, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_94 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2190_m5100 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2190_m5100 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2190_m5100 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 22, some 33, 386237, [msrc_50], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 34, some 192, 386237, [msrc_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 193, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_95 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2190_m5100 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2190_m5100 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2190_m5100 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 15, some 131, 514983, [msrc_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 132, some 919, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 920, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_96 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2190_m5100 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2190_m5100 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2190_m5100 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1124, 643729, [msrc_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1125, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_97 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2190_m5100 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2190_m5100 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2190_m5100 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1130, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1131, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_98 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2190_m5100 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2190_m5100 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 226, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 227, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_99 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2190_m5100 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2190_m5100 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 130, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 131, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_100 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2190_m5100 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2190_m5100 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 22, some 23, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 27, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 60, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 61, some 335, 386237, [msrc_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 336, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_101 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2295 2325 book2190_m5100 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2190_m5100 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 15, some 56, 514983, [msrc_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 57, some 325, 514983, [msrc_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 326, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_102 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2190_m5100 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2190_m5100 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 156, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 157, some 655, 643729, [msrc_61], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 656, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_103 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2295 2325 book2190_m5100 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2190_m5100 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 227, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 228, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_104 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2190_m5100 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 229, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 230, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_108 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2190_m5100 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 229, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 230, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_112 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2190_m5100 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2190_m5100 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 39, some 68, 257491, [msrc_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 69, some 303, 257491, [msrc_75, msrc_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 304, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_105 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2190_m5100 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 39, some 63, 257491, [msrc_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 64, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_109 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2190_m5100 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 60, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 61, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_113 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2190_m5100 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2190_m5100 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 22, some 23, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 27, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 36, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 83, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 84, some 293, 386237, [msrc_52, msrc_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 294, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_106 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2190_m5100 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 22, some 23, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 27, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 35, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 36, some 55, 386237, [msrc_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 56, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_110 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2190_m5100 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 22, some 23, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 27, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 35, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 36, some 48, 386237, [msrc_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 49, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_81 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2295 2325 book2190_m5100 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2190_m5100 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 15, some 25, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 26, some 44, 514983, [msrc_17], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 45, some 147, 514983, [msrc_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 148, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_107 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2190_m5100 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 25, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 26, some 33, 514983, [msrc_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 34, some 67, 514983, [msrc_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 68, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_111 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2190_m5100 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 25, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 26, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_114 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2190_m5100 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2190_m5100 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 224, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 225, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_115 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2190_m5100 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 227, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 228, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_117 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2190_m5100 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 235, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 236, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_118 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2190_m5100 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 246, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 247, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_120 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2190_m5100 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 270, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 271, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_121 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2190_m5100 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2190_m5100 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 56, 257491, [msrc_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 57, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_116 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2190_m5100 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 50, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 51, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_21 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2190_m5100 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2190_m5100 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2190_m5100 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2190_m5100 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2190_m5100 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 22, some 23, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 27, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 35, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 46, 386237, [msrc_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_19 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2190_m5100 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 22, some 23, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 27, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 34, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_88 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2190_m5100 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_119 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2190_m5100 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_91 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2190_m5100 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 23, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 24, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_60 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2190_m5100 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2190_m5100 620 := by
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
end Book2190_m5100

namespace Book2155_m5500
private theorem band0_a1_sub0 : Tail 2295 2325 book2155_m5500 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2155_m5500 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2155_m5500 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2155_m5500 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2155_m5500 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2155_m5500 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2155_m5500 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2155_m5500 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2155_m5500 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2155_m5500 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2155_m5500 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2155_m5500 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2155_m5500 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2155_m5500 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2155_m5500 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2155_m5500 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 232, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 233, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_122 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2155_m5500 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2155_m5500 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2155_m5500 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 248, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 249, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_123 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2155_m5500 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2155_m5500 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2155_m5500 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 27, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 28, some 120, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 121, some 926, 386237, [msrc_78], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 927, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_124 (by decide) (by decide) (by decide))))))
theorem band1_a3 : Tail 2295 2325 book2155_m5500 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2155_m5500 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2155_m5500 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 140, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 141, some 976, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 977, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_125 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2155_m5500 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2155_m5500 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2155_m5500 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1194, 643729, [msrc_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1195, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_126 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2155_m5500 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2155_m5500 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2155_m5500 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1201, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1202, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_127 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2155_m5500 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2155_m5500 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 233, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 234, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_128 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2155_m5500 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2155_m5500 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 143, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 144, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_129 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2155_m5500 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2155_m5500 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 22, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 23, some 26, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 55, 386237, [msrc_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 56, some 342, 386237, [msrc_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 343, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_130 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2295 2325 book2155_m5500 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2155_m5500 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 15, some 65, 514983, [msrc_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 66, some 378, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 379, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_131 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2155_m5500 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2155_m5500 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 171, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 172, none⟩ 643729 500820 30000 (by decide) (by decide) mrp_132 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2155_m5500 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2155_m5500 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 234, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 235, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_133 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2155_m5500 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 235, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 236, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_137 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2155_m5500 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 236, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 237, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_140 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2155_m5500 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2155_m5500 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 39, some 74, 257491, [msrc_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 75, some 365, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 366, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_134 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2155_m5500 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 39, some 65, 257491, [msrc_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 66, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_138 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2155_m5500 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 61, 257491, [msrc_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 62, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_141 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2155_m5500 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2155_m5500 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 22, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 23, some 26, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 34, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 35, some 76, 386237, [msrc_27], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 77, some 303, 386237, [msrc_5, msrc_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 304, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_135 (by decide) (by decide) (by decide))))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2155_m5500 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 22, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 23, some 26, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 34, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 35, some 56, 386237, [msrc_27], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 57, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_77 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2155_m5500 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 22, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 23, some 26, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 34, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 35, some 48, 386237, [msrc_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 49, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_81 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2295 2325 book2155_m5500 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2155_m5500 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 15, some 26, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 27, some 65, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 66, some 222, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 223, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_136 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2155_m5500 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 26, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 27, some 44, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 45, some 125, 514983, [msrc_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 126, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_139 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2155_m5500 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 26, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 27, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_142 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2155_m5500 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2155_m5500 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 231, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 232, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_143 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2155_m5500 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 233, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 234, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_146 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2155_m5500 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 241, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 242, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_148 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2155_m5500 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 252, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 253, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_149 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2155_m5500 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 275, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 276, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_151 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2155_m5500 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2155_m5500 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 58, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 59, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_144 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2155_m5500 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 52, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 53, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_147 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2155_m5500 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2155_m5500 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2155_m5500 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2155_m5500 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2155_m5500 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 22, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 23, some 26, 386237, [msrc_34], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 34, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 35, some 47, 386237, [msrc_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 48, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_145 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2155_m5500 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 22, some 24, 386237, [msrc_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 30, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 31, some 39, 386237, [msrc_83], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 40, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_53 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2155_m5500 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_119 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2155_m5500 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2155_m5500 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2155_m5500 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2155_m5500 620 := by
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
end Book2155_m5500

namespace Book2130_m5800
private theorem band0_a1_sub0 : Tail 2295 2325 book2130_m5800 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2130_m5800 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2130_m5800 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2130_m5800 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2130_m5800 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2130_m5800 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2130_m5800 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2130_m5800 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2130_m5800 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2130_m5800 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2130_m5800 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2130_m5800 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2130_m5800 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2130_m5800 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2130_m5800 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2130_m5800 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 237, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 238, none⟩ 128745 500820 30000 (by decide) (by decide) mrp_153 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2130_m5800 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2130_m5800 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2130_m5800 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 262, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 263, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_154 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2130_m5800 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2130_m5800 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2130_m5800 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 32, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 33, some 184, 386237, [msrc_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 185, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_155 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2130_m5800 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2130_m5800 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2130_m5800 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 150, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 151, some 1017, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 1018, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_156 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2130_m5800 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2130_m5800 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2130_m5800 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1244, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1245, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_157 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2130_m5800 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2130_m5800 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2130_m5800 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1252, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1253, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_158 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2130_m5800 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2130_m5800 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 237, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 238, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_159 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2130_m5800 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2130_m5800 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 152, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 153, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_160 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2130_m5800 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2130_m5800 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 23, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 24, some 29, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 30, some 95, 386237, [msrc_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 96, some 510, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 511, none⟩ 386237 380820 150000 (by decide) (by decide) mrp_161 (by decide) (by decide) (by decide)))))))
theorem band2_a3 : Tail 2295 2325 book2130_m5800 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2130_m5800 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 66, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 67, some 395, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 396, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_162 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2130_m5800 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2130_m5800 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 183, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 184, none⟩ 643729 500820 30000 (by decide) (by decide) mrp_163 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2130_m5800 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2130_m5800 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 238, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 239, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_164 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2130_m5800 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 240, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 241, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_168 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2130_m5800 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 240, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 241, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_172 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2130_m5800 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2130_m5800 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 39, some 79, 257491, [msrc_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 80, some 381, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 382, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_165 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2130_m5800 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 64, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 65, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_169 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2130_m5800 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 63, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 64, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_173 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2130_m5800 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2130_m5800 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 23, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 24, some 29, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 30, some 41, 386237, [msrc_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 42, some 117, 386237, [msrc_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 118, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_166 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2130_m5800 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 23, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 24, some 29, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 30, some 41, 386237, [msrc_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 42, some 91, 386237, [msrc_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 92, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_170 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2130_m5800 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 23, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 24, some 29, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 30, some 41, 386237, [msrc_45], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 42, some 67, 386237, [msrc_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 68, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_174 (by decide) (by decide) (by decide)))))))
theorem band3_a3 : Tail 2295 2325 book2130_m5800 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2130_m5800 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 26, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 27, some 69, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 70, some 233, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 234, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_167 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2130_m5800 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 15, some 27, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 28, some 48, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 49, some 131, 514983, [msrc_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 132, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_171 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2130_m5800 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 14, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 15, some 27, 514983, [msrc_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 28, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_175 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2130_m5800 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2130_m5800 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 235, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 236, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_176 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2130_m5800 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 238, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 239, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_179 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2130_m5800 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 245, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 246, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_182 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2130_m5800 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 256, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 257, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_183 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2130_m5800 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 278, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 279, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_184 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2130_m5800 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2130_m5800 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 59, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 60, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_177 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2130_m5800 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 53, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 54, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_180 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2130_m5800 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2130_m5800 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2130_m5800 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2130_m5800 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2130_m5800 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 23, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 24, some 29, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 30, some 40, 386237, [msrc_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 41, some 53, 386237, [msrc_86], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 54, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_178 (by decide) (by decide) (by decide)))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2130_m5800 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 23, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 24, some 28, 386237, [msrc_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 37, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 38, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_181 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2130_m5800 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_119 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2130_m5800 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2130_m5800 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2130_m5800 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2130_m5800 620 := by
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
end Book2130_m5800

namespace Book2095_m6250
private theorem band0_a1_sub0 : Tail 2295 2325 book2095_m6250 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2095_m6250 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2095_m6250 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2095_m6250 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2095_m6250 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2095_m6250 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2095_m6250 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2095_m6250 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2095_m6250 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2095_m6250 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2095_m6250 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2095_m6250 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2095_m6250 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2095_m6250 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2095_m6250 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2095_m6250 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 243, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 244, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_185 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2095_m6250 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2095_m6250 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2095_m6250 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 281, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 282, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_186 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2095_m6250 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2095_m6250 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2095_m6250 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 39, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 40, some 320, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 321, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_187 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2095_m6250 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2095_m6250 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2095_m6250 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 165, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 166, some 1075, 514983, [msrc_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 1076, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_188 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2095_m6250 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2095_m6250 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2095_m6250 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1315, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1316, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_189 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2095_m6250 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2095_m6250 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2095_m6250 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1324, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1325, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_190 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2095_m6250 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2095_m6250 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 244, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 245, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_191 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2095_m6250 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2095_m6250 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 38, some 139, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 140, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_192 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2095_m6250 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2095_m6250 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 24, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 25, some 43, 386237, [msrc_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 44, some 249, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 250, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_193 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2095_m6250 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2095_m6250 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 76, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 77, some 418, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 419, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_194 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2095_m6250 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2095_m6250 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 198, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 199, none⟩ 643729 500820 30000 (by decide) (by decide) mrp_195 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2095_m6250 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2095_m6250 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 244, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 245, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_196 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2095_m6250 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 246, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 247, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_200 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2095_m6250 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 247, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 248, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_204 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2095_m6250 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2095_m6250 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 74, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 75, some 403, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 404, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_197 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2095_m6250 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 66, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 67, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_201 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2095_m6250 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 65, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 66, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_205 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2095_m6250 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2095_m6250 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 25, some 32, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 33, some 61, 386237, [msrc_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 62, some 247, 386237, [msrc_15], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 248, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_198 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2095_m6250 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 25, some 32, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 33, some 47, 386237, [msrc_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 48, some 141, 386237, [msrc_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 142, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_202 (by decide) (by decide) (by decide)))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2095_m6250 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 25, some 32, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 33, some 46, 386237, [msrc_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2095_m6250 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2095_m6250 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 27, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 28, some 76, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 77, some 247, 514983, [msrc_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 248, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_199 (by decide) (by decide) (by decide))))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2095_m6250 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 27, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 28, some 54, 514983, [msrc_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 55, none⟩ 514983 470820 60000 (by decide) (by decide) mrp_203 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2095_m6250 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 27, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 28, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_175 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2095_m6250 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2095_m6250 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 241, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 242, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_206 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2095_m6250 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 244, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 245, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_208 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2095_m6250 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 250, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 251, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_211 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2095_m6250 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 261, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 262, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_213 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2095_m6250 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 283, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 284, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_214 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2095_m6250 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2095_m6250 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 60, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 61, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_207 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2095_m6250 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 54, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 55, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_209 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2095_m6250 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2095_m6250 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2095_m6250 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 29, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 30, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_30 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2095_m6250 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2095_m6250 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 25, some 32, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 33, some 45, 386237, [msrc_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 46, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_85 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2095_m6250 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 24, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 25, some 31, 386237, [msrc_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 32, some 43, 386237, [msrc_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 44, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_210 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2095_m6250 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2095_m6250 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2095_m6250 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2095_m6250 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2095_m6250 620 := by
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
end Book2095_m6250

namespace Book2055_m6650
private theorem band0_a1_sub0 : Tail 2295 2325 book2055_m6650 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2055_m6650 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2055_m6650 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2055_m6650 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2055_m6650 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2055_m6650 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2055_m6650 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2055_m6650 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2055_m6650 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2055_m6650 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2055_m6650 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2055_m6650 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2055_m6650 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2055_m6650 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2055_m6650 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2055_m6650 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 250, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 251, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_215 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2055_m6650 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2055_m6650 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2055_m6650 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 302, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 303, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_216 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2055_m6650 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2055_m6650 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2055_m6650 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 47, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 48, some 384, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 385, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_217 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2055_m6650 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2055_m6650 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2055_m6650 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 181, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 182, some 1316, 514983, [msrc_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 1317, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_218 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2055_m6650 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2055_m6650 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2055_m6650 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1396, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1397, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_219 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2055_m6650 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2055_m6650 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2055_m6650 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1406, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1407, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_220 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2055_m6650 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2055_m6650 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 251, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 252, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_221 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2055_m6650 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2055_m6650 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 180, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 181, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_222 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2055_m6650 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2055_m6650 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 26, some 61, 386237, [msrc_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 62, some 447, 386237, [msrc_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 448, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_223 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2055_m6650 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2055_m6650 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 87, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 88, some 616, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 617, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_224 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2055_m6650 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2055_m6650 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_38], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2055_m6650 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2055_m6650 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 252, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 253, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_226 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2055_m6650 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 253, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 254, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_230 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2055_m6650 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 254, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 255, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_234 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2055_m6650 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2055_m6650 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 81, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 82, some 429, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 430, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_227 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2055_m6650 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 68, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 69, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_231 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2055_m6650 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 66, 257491, [msrc_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 67, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_235 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2055_m6650 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2055_m6650 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 26, some 36, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 37, some 110, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 111, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_228 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2055_m6650 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 26, some 36, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 37, some 84, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 85, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_232 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2055_m6650 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 26, some 36, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 37, some 60, 386237, [msrc_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 61, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_236 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2055_m6650 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2055_m6650 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 29, some 99, 514983, [msrc_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 100, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_229 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2055_m6650 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 29, some 72, 514983, [msrc_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 73, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_233 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2055_m6650 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 28, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 29, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_237 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2055_m6650 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2055_m6650 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 248, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 249, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_238 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2055_m6650 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 250, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 251, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_241 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2055_m6650 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 257, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 258, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_243 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2055_m6650 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 267, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 268, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_244 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2055_m6650 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 289, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 290, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_245 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2055_m6650 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2055_m6650 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 62, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 63, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_239 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2055_m6650 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 56, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 57, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_242 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2055_m6650 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2055_m6650 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2055_m6650 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2055_m6650 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2055_m6650 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 26, some 35, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 36, some 52, 386237, [msrc_67], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 53, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_240 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2055_m6650 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 25, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 26, some 34, 386237, [msrc_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 35, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_88 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2055_m6650 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2055_m6650 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2055_m6650 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2055_m6650 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2055_m6650 620 := by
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
end Book2055_m6650

namespace Book2025_m6950
private theorem band0_a1_sub0 : Tail 2295 2325 book2025_m6950 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2025_m6950 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2025_m6950 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2025_m6950 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2025_m6950 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2025_m6950 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2025_m6950 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2025_m6950 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2025_m6950 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2025_m6950 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2025_m6950 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2025_m6950 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2025_m6950 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2025_m6950 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2025_m6950 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2025_m6950 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 256, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_247 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2025_m6950 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2025_m6950 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2025_m6950 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2025_m6950 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2025_m6950 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2025_m6950 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 54, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 55, some 440, 386237, [msrc_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 441, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_249 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2025_m6950 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2025_m6950 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2025_m6950 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 194, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 195, some 1373, 514983, [msrc_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 1374, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_250 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2025_m6950 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2025_m6950 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2025_m6950 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1457, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1458, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_251 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2025_m6950 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2025_m6950 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2025_m6950 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1467, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1468, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_252 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2025_m6950 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2025_m6950 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 256, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 257, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_253 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2025_m6950 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2025_m6950 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 191, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 192, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_254 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2025_m6950 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2025_m6950 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 26, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 80, 386237, [msrc_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 81, some 551, 386237, [msrc_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 552, none⟩ 386237 380820 150000 (by decide) (by decide) mrp_255 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2025_m6950 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2025_m6950 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 96, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 97, some 643, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 644, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_256 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2025_m6950 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2025_m6950 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2025_m6950 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2025_m6950 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 257, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 258, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_257 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2025_m6950 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 258, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 259, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_261 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2025_m6950 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 259, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 260, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_265 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2025_m6950 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2025_m6950 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 85, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 86, some 448, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 449, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_258 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2025_m6950 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 69, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 70, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_262 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2025_m6950 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 68, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 69, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_266 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2025_m6950 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2025_m6950 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 26, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 39, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 40, some 133, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 134, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_259 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2025_m6950 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 26, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 39, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 40, some 104, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 105, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_263 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2025_m6950 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 26, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 39, 386237, [msrc_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 40, some 77, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 78, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_267 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2025_m6950 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2025_m6950 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 110, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 111, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_260 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2025_m6950 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 82, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 83, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_264 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2025_m6950 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 30, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_268 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2025_m6950 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2025_m6950 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 253, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 254, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_269 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2025_m6950 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 255, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 256, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_272 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2025_m6950 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 262, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 263, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_274 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2025_m6950 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 272, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 273, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_275 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2025_m6950 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 293, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 294, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_276 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2025_m6950 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2025_m6950 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 63, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 64, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_270 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2025_m6950 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 57, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_273 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2025_m6950 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2025_m6950 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2025_m6950 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2025_m6950 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2025_m6950 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 26, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 38, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 39, some 55, 386237, [msrc_14], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 56, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_271 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2025_m6950 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 26, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 37, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 38, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_181 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2025_m6950 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2025_m6950 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2025_m6950 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 22, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 23, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_152 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2025_m6950 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2025_m6950 620 := by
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
end Book2025_m6950

namespace Book2015_m7050
private theorem band0_a1_sub0 : Tail 2295 2325 book2015_m7050 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2015_m7050 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2015_m7050 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2015_m7050 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2015_m7050 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2015_m7050 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2015_m7050 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2015_m7050 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2015_m7050 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2015_m7050 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2015_m7050 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2015_m7050 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2015_m7050 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2015_m7050 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2015_m7050 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2015_m7050 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 257, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 258, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_277 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2015_m7050 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2015_m7050 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2015_m7050 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2015_m7050 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2015_m7050 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2015_m7050 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 56, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 57, some 456, 386237, [msrc_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 457, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_278 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2015_m7050 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2015_m7050 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2015_m7050 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 198, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 199, some 1392, 514983, [msrc_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 1393, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_279 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2015_m7050 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2015_m7050 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2015_m7050 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1477, 643729, [msrc_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1478, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_280 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2015_m7050 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2015_m7050 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2015_m7050 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1488, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1489, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_281 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2015_m7050 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2015_m7050 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 257, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 258, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_282 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2015_m7050 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2015_m7050 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 195, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 196, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_283 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2015_m7050 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2015_m7050 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 81, 386237, [msrc_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 82, some 559, 386237, [msrc_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 560, none⟩ 386237 380820 150000 (by decide) (by decide) mrp_284 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2015_m7050 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2015_m7050 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 99, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 100, some 652, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 653, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_285 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2015_m7050 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2015_m7050 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2015_m7050 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2015_m7050 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 258, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 259, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_286 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2015_m7050 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 260, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 261, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_290 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2015_m7050 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 260, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 261, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_294 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2015_m7050 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2015_m7050 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 87, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 88, some 454, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 455, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_287 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2015_m7050 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 70, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 71, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_291 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2015_m7050 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 68, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 69, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_266 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2015_m7050 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2015_m7050 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 39, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 40, some 135, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 136, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_288 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2015_m7050 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 39, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 40, some 106, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 107, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_292 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2015_m7050 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 39, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 40, some 78, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 79, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_295 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2015_m7050 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2015_m7050 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 30, some 112, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 113, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_289 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2015_m7050 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 30, some 84, 514983, [msrc_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 85, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_293 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2015_m7050 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 29, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 30, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_268 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2015_m7050 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2015_m7050 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 254, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 255, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_296 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2015_m7050 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 257, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 258, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_299 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2015_m7050 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 263, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 264, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_300 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2015_m7050 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 273, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 274, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_301 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2015_m7050 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 295, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 296, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_302 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2015_m7050 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2015_m7050 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 64, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 65, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_297 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2015_m7050 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 57, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 58, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_273 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2015_m7050 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2015_m7050 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2015_m7050 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2015_m7050 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2015_m7050 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 38, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 39, some 56, 386237, [msrc_14], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 57, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_298 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2015_m7050 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 37, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 38, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_181 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2015_m7050 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2015_m7050 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2015_m7050 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2015_m7050 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2015_m7050 620 := by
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
end Book2015_m7050

namespace Book2000_m7200
private theorem band0_a1_sub0 : Tail 2295 2325 book2000_m7200 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book2000_m7200 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book2000_m7200 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book2000_m7200 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book2000_m7200 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book2000_m7200 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book2000_m7200 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book2000_m7200 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book2000_m7200 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book2000_m7200 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book2000_m7200 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book2000_m7200 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book2000_m7200 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book2000_m7200 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book2000_m7200 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book2000_m7200 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 260, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 261, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_304 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book2000_m7200 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book2000_m7200 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book2000_m7200 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book2000_m7200 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book2000_m7200 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book2000_m7200 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 59, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 60, some 480, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 481, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_305 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book2000_m7200 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book2000_m7200 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book2000_m7200 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 204, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 205, some 1420, 514983, [msrc_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 1421, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_306 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book2000_m7200 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book2000_m7200 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book2000_m7200 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1509, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1510, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_307 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book2000_m7200 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book2000_m7200 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book2000_m7200 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1518, 772475, [msrc_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1519, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_308 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book2000_m7200 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book2000_m7200 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 260, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 261, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_309 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book2000_m7200 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book2000_m7200 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 200, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 201, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_310 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book2000_m7200 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book2000_m7200 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 27, some 84, 386237, [msrc_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 85, some 628, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 629, none⟩ 386237 380820 150000 (by decide) (by decide) mrp_311 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book2000_m7200 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book2000_m7200 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 103, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 104, some 666, 514983, [msrc_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 667, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_312 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book2000_m7200 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book2000_m7200 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book2000_m7200 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book2000_m7200 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 261, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 262, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_313 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book2000_m7200 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 262, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 263, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_317 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book2000_m7200 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 263, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 264, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_321 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book2000_m7200 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book2000_m7200 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 89, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 90, some 464, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 465, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_314 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book2000_m7200 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 71, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 72, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_318 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book2000_m7200 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 69, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 70, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_322 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book2000_m7200 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book2000_m7200 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 27, some 40, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 41, some 139, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 140, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_315 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book2000_m7200 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 27, some 40, 386237, [msrc_51], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 41, some 109, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 110, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_319 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book2000_m7200 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 27, some 39, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 40, some 81, 386237, [msrc_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 82, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_323 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book2000_m7200 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book2000_m7200 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 31, some 124, 514983, [msrc_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 125, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_316 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book2000_m7200 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 92, 514983, [msrc_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 93, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_320 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book2000_m7200 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 31, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_324 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book2000_m7200 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book2000_m7200 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 257, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 258, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_325 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book2000_m7200 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 259, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 260, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_327 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book2000_m7200 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 265, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 266, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_329 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book2000_m7200 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 276, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 277, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_330 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book2000_m7200 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 297, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 298, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_331 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book2000_m7200 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book2000_m7200 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 64, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 65, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_297 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book2000_m7200 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 58, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 59, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_328 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book2000_m7200 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book2000_m7200 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book2000_m7200 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book2000_m7200 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book2000_m7200 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 27, some 39, 386237, [msrc_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 40, some 58, 386237, [msrc_86], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 59, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_326 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book2000_m7200 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 26, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 27, some 37, 386237, [msrc_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 38, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_181 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book2000_m7200 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book2000_m7200 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book2000_m7200 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book2000_m7200 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book2000_m7200 620 := by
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
end Book2000_m7200

namespace Book1980_m7400
private theorem band0_a1_sub0 : Tail 2295 2325 book1980_m7400 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1980_m7400 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1980_m7400 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1980_m7400 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1980_m7400 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1980_m7400 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1980_m7400 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1980_m7400 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1980_m7400 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1980_m7400 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1980_m7400 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1980_m7400 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1980_m7400 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1980_m7400 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1980_m7400 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1980_m7400 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 263, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 264, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_332 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1980_m7400 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1980_m7400 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1980_m7400 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1980_m7400 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1980_m7400 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1980_m7400 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 63, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 64, some 512, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 513, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_333 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1980_m7400 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1980_m7400 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1980_m7400 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 212, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 213, some 1458, 514983, [msrc_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 1459, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_334 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2295 2325 book1980_m7400 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1980_m7400 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1980_m7400 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1552, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1553, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_335 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1980_m7400 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1980_m7400 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1980_m7400 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1561, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1562, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_336 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1980_m7400 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1980_m7400 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 263, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 264, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_337 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1980_m7400 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1980_m7400 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 207, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 208, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_338 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1980_m7400 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1980_m7400 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 27, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 99, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 100, some 646, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 647, none⟩ 386237 380820 150000 (by decide) (by decide) mrp_339 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1980_m7400 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1980_m7400 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 109, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 110, some 790, 514983, [msrc_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 791, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_340 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1980_m7400 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1980_m7400 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1980_m7400 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1980_m7400 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 264, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 265, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_341 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1980_m7400 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 266, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 267, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_345 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1980_m7400 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 266, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 267, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_349 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1980_m7400 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1980_m7400 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 92, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 93, some 477, 257491, [msrc_11, msrc_12], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 478, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_342 (by decide) (by decide) (by decide)))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1980_m7400 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 72, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 73, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_346 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1980_m7400 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 70, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 71, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_350 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1980_m7400 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1980_m7400 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 27, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 44, some 172, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 173, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_343 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1980_m7400 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 27, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 44, some 137, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 138, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_347 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1980_m7400 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 27, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 44, some 103, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 104, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_351 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book1980_m7400 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1980_m7400 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 31, some 129, 514983, [msrc_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 130, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_344 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1980_m7400 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 31, some 95, 514983, [msrc_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 96, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_348 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1980_m7400 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 30, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 31, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_324 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1980_m7400 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1980_m7400 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 260, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 261, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_352 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1980_m7400 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 262, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 263, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_355 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1980_m7400 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 269, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 270, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_358 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1980_m7400 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 279, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 280, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_359 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1980_m7400 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 300, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 301, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_360 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1980_m7400 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1980_m7400 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 65, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 66, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_353 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1980_m7400 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 59, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 60, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_356 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1980_m7400 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1980_m7400 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1980_m7400 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1980_m7400 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1980_m7400 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 27, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 42, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 43, some 61, 386237, [msrc_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 62, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_354 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1980_m7400 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 27, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 40, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 41, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_357 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1980_m7400 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1980_m7400 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1980_m7400 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1980_m7400 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1980_m7400 620 := by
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
end Book1980_m7400

namespace Book1965_m7550
private theorem band0_a1_sub0 : Tail 2295 2325 book1965_m7550 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1965_m7550 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1965_m7550 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1965_m7550 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1965_m7550 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1965_m7550 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1965_m7550 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1965_m7550 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1965_m7550 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1965_m7550 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1965_m7550 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1965_m7550 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1965_m7550 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1965_m7550 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1965_m7550 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1965_m7550 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 265, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 266, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_361 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1965_m7550 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1965_m7550 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1965_m7550 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1965_m7550 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1965_m7550 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1965_m7550 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 66, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 67, some 536, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 537, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_362 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1965_m7550 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1965_m7550 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1965_m7550 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1965_m7550 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1965_m7550 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1965_m7550 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1584, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1585, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_364 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1965_m7550 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1965_m7550 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1965_m7550 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1593, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1594, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_365 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1965_m7550 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1965_m7550 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 266, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 267, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_366 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1965_m7550 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1965_m7550 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 213, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 214, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_367 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1965_m7550 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1965_m7550 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 28, some 102, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 103, some 660, 386237, [msrc_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 661, none⟩ 386237 380820 150000 (by decide) (by decide) mrp_368 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1965_m7550 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1965_m7550 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 113, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 114, some 805, 514983, [msrc_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 806, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_369 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1965_m7550 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1965_m7550 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1965_m7550 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1965_m7550 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 267, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 268, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_370 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1965_m7550 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 268, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 269, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_374 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1965_m7550 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 269, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 270, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_378 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1965_m7550 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1965_m7550 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 95, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 96, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_371 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1965_m7550 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 73, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 74, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_375 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1965_m7550 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 71, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 72, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_379 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1965_m7550 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1965_m7550 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 28, some 44, 386237, [msrc_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 45, some 185, 386237, [msrc_23], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 186, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_372 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1965_m7550 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 44, some 140, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 141, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_376 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1965_m7550 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 28, some 43, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 44, some 106, 386237, [msrc_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 107, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_380 (by decide) (by decide) (by decide))))))
theorem band3_a3 : Tail 2295 2325 book1965_m7550 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1965_m7550 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 32, some 141, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 142, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_373 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1965_m7550 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 31, 514983, [msrc_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 106, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 107, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_377 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1965_m7550 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 30, 514983, [msrc_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 31, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_324 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1965_m7550 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1965_m7550 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 262, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 263, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_381 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1965_m7550 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 264, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 265, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_384 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1965_m7550 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 271, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 272, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_385 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1965_m7550 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 281, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 282, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_386 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1965_m7550 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 302, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 303, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_387 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1965_m7550 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1965_m7550 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 36, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 37, some 66, 257491, [msrc_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 67, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_382 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1965_m7550 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 59, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 60, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_356 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1965_m7550 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1965_m7550 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1965_m7550 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1965_m7550 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1965_m7550 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 28, some 42, 386237, [msrc_73], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 43, some 62, 386237, [msrc_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 63, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_383 (by decide) (by decide) (by decide))))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1965_m7550 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 27, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 28, some 40, 386237, [msrc_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 41, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_357 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1965_m7550 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1965_m7550 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1965_m7550 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1965_m7550 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1965_m7550 620 := by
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
end Book1965_m7550

namespace Book1935_m7800
private theorem band0_a1_sub0 : Tail 2295 2325 book1935_m7800 620 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2295 2325 book1935_m7800 620 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2295 2325 book1935_m7800 620 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2295 2325 book1935_m7800 620 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2295 2325 book1935_m7800 620 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2295 2325 book1935_m7800 620 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2295 2325 book1935_m7800 620 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2295 2325 book1935_m7800 620 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2295 2325 book1935_m7800 620 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2295 2325 book1935_m7800 620 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2295 2325 book1935_m7800 620 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2295 2325 book1935_m7800 620 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2295 2325 book1935_m7800 620 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 901221, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2295 2325 book1935_m7800 620 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2295 2325 book1935_m7800 620 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128745, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2295 2325 book1935_m7800 620 26 27 10 1 0 :=
  (join (plain ⟨26, 27, 10, 1, 0, some 270, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 1, 271, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_388 (by decide) (by decide) (by decide)))
theorem band1_a1 : Tail 2295 2325 book1935_m7800 620 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2295 2325 book1935_m7800 620 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 257491, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2295 2325 book1935_m7800 620 26 27 10 2 0 :=
  (join (plain ⟨26, 27, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 2, 39, some 312, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 2, 313, none⟩ 257491 470820 60000 (by decide) (by decide) mrp_248 (by decide) (by decide) (by decide))))
theorem band1_a2 : Tail 2295 2325 book1935_m7800 620 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2295 2325 book1935_m7800 620 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 386237, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2295 2325 book1935_m7800 620 26 27 10 3 0 :=
  (join (plain ⟨26, 27, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 21, some 72, 386237, [msrc_77], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 3, 73, some 584, 386237, [msrc_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 3, 585, none⟩ 386237 430820 100000 (by decide) (by decide) mrp_389 (by decide) (by decide) (by decide)))))
theorem band1_a3 : Tail 2295 2325 book1935_m7800 620 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2295 2325 book1935_m7800 620 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 514983, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2295 2325 book1935_m7800 620 26 27 10 4 0 :=
  (join (plain ⟨26, 27, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 4, 14, some 214, 514983, [msrc_105], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 4, 215, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_363 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2295 2325 book1935_m7800 620 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2295 2325 book1935_m7800 620 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 643729, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2295 2325 book1935_m7800 620 26 27 10 5 0 :=
  (join (plain ⟨26, 27, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 11, some 211, 643729, [msrc_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 5, 212, some 1649, 643729, [msrc_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 5, 1650, none⟩ 643729 265410 265410 (by decide) (by decide) mrp_390 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2295 2325 book1935_m7800 620 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2295 2325 book1935_m7800 620 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 772475, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2295 2325 book1935_m7800 620 26 27 10 6 0 :=
  (join (plain ⟨26, 27, 10, 6, 0, some 8, 772475, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 9, some 209, 772475, [msrc_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 27, 10, 6, 210, some 1658, 772475, [msrc_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨26, 27, 10, 6, 1659, none⟩ 772475 265410 265410 (by decide) (by decide) mrp_391 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2295 2325 book1935_m7800 620 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2295 2325 book1935_m7800 620 28 32 10 1 0 :=
  (join (plain ⟨28, 32, 10, 1, 0, some 271, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 1, 272, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_392 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2295 2325 book1935_m7800 620 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2295 2325 book1935_m7800 620 28 32 10 2 0 :=
  (join (plain ⟨28, 32, 10, 2, 0, some 38, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 2, 39, some 224, 257491, [msrc_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 2, 225, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_393 (by decide) (by decide) (by decide))))
theorem band2_a2 : Tail 2295 2325 book1935_m7800 620 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2295 2325 book1935_m7800 620 28 32 10 3 0 :=
  (join (plain ⟨28, 32, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 29, some 121, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 3, 122, some 922, 386237, [msrc_78, msrc_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 3, 923, none⟩ 386237 380820 150000 (by decide) (by decide) mrp_394 (by decide) (by decide) (by decide))))))
theorem band2_a3 : Tail 2295 2325 book1935_m7800 620 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2295 2325 book1935_m7800 620 28 32 10 4 0 :=
  (join (plain ⟨28, 32, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 14, some 121, 514983, [msrc_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 4, 122, some 892, 514983, [msrc_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 4, 893, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_395 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2295 2325 book1935_m7800 620 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2295 2325 book1935_m7800 620 28 32 10 5 0 :=
  (join (plain ⟨28, 32, 10, 5, 0, some 10, 643729, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨28, 32, 10, 5, 11, some 211, 643729, [msrc_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨28, 32, 10, 5, 212, none⟩ 643729 470820 60000 (by decide) (by decide) mrp_225 (by decide) (by decide) (by decide))))
theorem band2_a5 : Tail 2295 2325 book1935_m7800 620 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2295 2325 book1935_m7800 620 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 272, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 273, none⟩ 128745 470820 60000 (by decide) (by decide) mrp_396 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2295 2325 book1935_m7800 620 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 273, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 274, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_400 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2295 2325 book1935_m7800 620 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 274, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 275, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_404 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2295 2325 book1935_m7800 620 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2295 2325 book1935_m7800 620 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 2, 38, some 99, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 100, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_397 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub1 : Tail 2295 2325 book1935_m7800 620 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 2, 38, some 76, 257491, [msrc_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 77, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_401 (by decide) (by decide) (by decide))))
private theorem band3_a2_sub2 : Tail 2295 2325 book1935_m7800 620 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 2, 38, some 72, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 73, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_405 (by decide) (by decide) (by decide))))
theorem band3_a2 : Tail 2295 2325 book1935_m7800 620 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2295 2325 book1935_m7800 620 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 29, some 57, 386237, [msrc_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 58, some 295, 386237, [msrc_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 296, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_398 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub1 : Tail 2295 2325 book1935_m7800 620 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 29, some 47, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 3, 48, some 183, 386237, [msrc_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 184, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_402 (by decide) (by decide) (by decide))))))
private theorem band3_a3_sub2 : Tail 2295 2325 book1935_m7800 620 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 21, some 28, 386237, [msrc_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 3, 29, some 46, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 47, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_47 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2295 2325 book1935_m7800 620 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2295 2325 book1935_m7800 620 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 14, some 33, 514983, [msrc_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 4, 34, some 148, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 149, none⟩ 514983 500820 30000 (by decide) (by decide) mrp_399 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub1 : Tail 2295 2325 book1935_m7800 620 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 14, some 31, 514983, [msrc_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨41, 44, 10, 4, 32, some 112, 514983, [msrc_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 113, none⟩ 514983 380820 150000 (by decide) (by decide) mrp_403 (by decide) (by decide) (by decide)))))
private theorem band3_a4_sub2 : Tail 2295 2325 book1935_m7800 620 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 13, 514983, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨45, 49, 10, 4, 14, some 31, 514983, [msrc_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 32, none⟩ 514983 265410 265410 (by decide) (by decide) mrp_406 (by decide) (by decide) (by decide))))
theorem band3_a4 : Tail 2295 2325 book1935_m7800 620 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2295 2325 book1935_m7800 620 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 267, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 268, none⟩ 128745 430820 100000 (by decide) (by decide) mrp_407 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2295 2325 book1935_m7800 620 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 269, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 270, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_409 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2295 2325 book1935_m7800 620 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 275, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 276, none⟩ 128745 380820 150000 (by decide) (by decide) mrp_411 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2295 2325 book1935_m7800 620 161 292 12 1 0 :=
  (join (plain ⟨161, 292, 12, 1, 0, some 285, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 1, 286, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_412 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub4 : Tail 2295 2325 book1935_m7800 620 293 620 12 1 0 :=
  (join (plain ⟨293, 620, 12, 1, 0, some 306, 128745, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 1, 307, none⟩ 128745 265410 265410 (by decide) (by decide) mrp_413 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2295 2325 book1935_m7800 620 50 620 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 (grade_split (middle := 293) band4_a1_sub3 band4_a1_sub4))))
private theorem band4_a2_sub0 : Tail 2295 2325 book1935_m7800 620 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 37, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 2, 38, some 68, 257491, [msrc_66], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 69, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_408 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub1 : Tail 2295 2325 book1935_m7800 620 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 35, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 2, 36, some 60, 257491, [msrc_68, msrc_69], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 61, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_410 (by decide) (by decide) (by decide))))
private theorem band4_a2_sub2 : Tail 2295 2325 book1935_m7800 620 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 34, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 35, none⟩ 257491 515820 15000 (by decide) (by decide) mrp_55 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2295 2325 book1935_m7800 620 161 292 12 2 0 :=
  (join (plain ⟨161, 292, 12, 2, 0, some 32, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 2, 33, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_27 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub4 : Tail 2295 2325 book1935_m7800 620 293 620 12 2 0 :=
  (join (plain ⟨293, 620, 12, 2, 0, some 30, 257491, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 2, 31, none⟩ 257491 500820 30000 (by decide) (by decide) mrp_246 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2295 2325 book1935_m7800 620 50 620 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 (grade_split (middle := 293) band4_a2_sub3 band4_a2_sub4))))
private theorem band4_a3_sub0 : Tail 2295 2325 book1935_m7800 620 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨50, 63, 12, 3, 29, some 45, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 46, none⟩ 386237 515820 15000 (by decide) (by decide) mrp_85 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub1 : Tail 2295 2325 book1935_m7800 620 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 21, some 28, 386237, [msrc_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨64, 100, 12, 3, 29, some 43, 386237, [msrc_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 44, none⟩ 386237 500820 30000 (by decide) (by decide) mrp_210 (by decide) (by decide) (by decide)))))
private theorem band4_a3_sub2 : Tail 2295 2325 book1935_m7800 620 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 20, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 21, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_212 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2295 2325 book1935_m7800 620 161 292 12 3 0 :=
  (join (plain ⟨161, 292, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 292, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_150 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub4 : Tail 2295 2325 book1935_m7800 620 293 620 12 3 0 :=
  (join (plain ⟨293, 620, 12, 3, 0, some 21, 386237, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨293, 620, 12, 3, 22, none⟩ 386237 265410 265410 (by decide) (by decide) mrp_303 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2295 2325 book1935_m7800 620 50 620 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 (grade_split (middle := 293) band4_a3_sub3 band4_a3_sub4))))
theorem catalogue : Koala6971.Band2295.OrdinaryComplete.Catalogue 2295 2325 book1935_m7800 620 := by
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
end Book1935_m7800

end Koala6971.Band2295.MergeBookRoutes
