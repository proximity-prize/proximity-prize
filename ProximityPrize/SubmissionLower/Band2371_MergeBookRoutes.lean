import ProximityPrize.SubmissionLower.Band2371_OrdSources
import ProximityPrize.SubmissionLower.Band2371_L1RP1
import ProximityPrize.SubmissionLower.Band2371_L1RP2
import ProximityPrize.SubmissionLower.Band2371_L1RP3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6977.Band2371.MergeBookRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6977.Band2371.OrdinaryCell (Row)
open Koala6977.Band2371.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6977.Band2371.OrdSources

def book_m7200_o0 : Book := ⟨204992000000000000, 7200, 99650000000000, 1932500000000⟩
def book_m7600_o0 : Book := ⟨202170000000000000, 7600, 99650000000000, 1932500000000⟩
def book_m8300_o0 : Book := ⟨195251000000000000, 8300, 99650000000000, 1932500000000⟩
def book_m6500_o1 : Book := ⟨206369000000000000, 6500, 101280000000000, 1940200000000⟩
def book_m7300_o1 : Book := ⟨205086000000000000, 7300, 101280000000000, 1940200000000⟩
def book_m7500_o1 : Book := ⟨203257000000000000, 7500, 101280000000000, 1940200000000⟩
def book_m7700_o1 : Book := ⟨201282000000000000, 7700, 101280000000000, 1940200000000⟩
def book_m7900_o1 : Book := ⟨199306000000000000, 7900, 101280000000000, 1940200000000⟩
def book_m7100_ona : Book := ⟨205234000000000000, 7100, 103740000000000, 1952800000000⟩
def book_m6000_o2 : Book := ⟨207103000000000000, 6000, 105360000000000, 1960300000000⟩
def book_m7100_o2 : Book := ⟨205326000000000000, 7100, 105360000000000, 1960300000000⟩
def book_m7350_o2 : Book := ⟨204988000000000000, 7350, 105360000000000, 1960300000000⟩
def book_m7500_o2 : Book := ⟨203510000000000000, 7500, 105360000000000, 1960300000000⟩
def book_m7650_o2 : Book := ⟨202031000000000000, 7650, 105360000000000, 1960300000000⟩
def book_m7750_o2 : Book := ⟨201046000000000000, 7750, 105360000000000, 1960300000000⟩
def book_m7900_o2 : Book := ⟨199567000000000000, 7900, 105360000000000, 1960300000000⟩
def book_m8050_o2 : Book := ⟨198089000000000000, 8050, 105360000000000, 1960300000000⟩

namespace Book_m7200_o0
theorem band0_a1 : Tail 2371 2428 book_m7200_o0 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7200_o0 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7200_o0 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7200_o0 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7200_o0 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7200_o0 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7200_o0 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7200_o0 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7200_o0 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 37, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 38, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7200_o0 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 85, 385928, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 86, some 290, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7200_o0 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 222, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 223, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7200_o0 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 420, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 421, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7200_o0 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 620, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 621, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7200_o0 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 806, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 807, some 2014, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2015, some 2249, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2250, some 2264, 900500, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))))
theorem band2_a1 : Tail 2371 2428 book_m7200_o0 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7200_o0 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 171, some 176, 257285, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2371 2428 book_m7200_o0 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 53, 385928, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 54, some 218, 385928, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7200_o0 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 148, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 149, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7200_o0 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 293, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 294, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7200_o0 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 449, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 450, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7200_o0 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7200_o0 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 62, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 63, some 116, 257285, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7200_o0 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 31, some 38, 385928, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 119, 385928, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 120, some 136, 385928, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_m7200_o0 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 50, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 51, some 154, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7200_o0 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 126, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 127, some 186, 643214, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7200_o0 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7200_o0 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7200_o0 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 37, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 50, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 385928, [src_37, src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7200_o0 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514571, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 48, 514571, [src_105], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 64, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 65, some 78, 514571, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7200_o0 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7200_o0 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7200_o0 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 40, 385928, [src_57, src_58], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 385928, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7200_o0 950 := by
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
end Book_m7200_o0

namespace Book_m7600_o0
theorem band0_a1 : Tail 2371 2428 book_m7600_o0 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7600_o0 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7600_o0 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7600_o0 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7600_o0 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7600_o0 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7600_o0 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7600_o0 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7600_o0 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7600_o0 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 114, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 115, some 290, 385928, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7600_o0 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 235, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 236, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7600_o0 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 442, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 443, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7600_o0 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 656, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 657, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7600_o0 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 843, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 844, some 2096, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2097, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7600_o0 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7600_o0 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7600_o0 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 76, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 77, some 218, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7600_o0 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 158, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 159, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7600_o0 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 310, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 311, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7600_o0 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 477, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 478, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7600_o0 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7600_o0 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 68, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 69, some 116, 257285, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7600_o0 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 35, some 83, 385928, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 84, some 136, 385928, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7600_o0 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 55, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 56, some 154, 514571, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7600_o0 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 139, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 140, some 186, 643214, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7600_o0 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7600_o0 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7600_o0 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 33, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 34, some 45, 385928, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 46, some 59, 385928, [src_116], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 60, some 72, 385928, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7600_o0 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 41, 514571, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 42, some 50, 514571, [src_119], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 73, 514571, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 74, some 78, 514571, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7600_o0 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7600_o0 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 36, 257285, [src_106, src_107], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 37, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7600_o0 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_57, src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7600_o0 950 := by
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
end Book_m7600_o0

namespace Book_m8300_o0
theorem band0_a1 : Tail 2371 2428 book_m8300_o0 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m8300_o0 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m8300_o0 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m8300_o0 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m8300_o0 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m8300_o0 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m8300_o0 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m8300_o0 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m8300_o0 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m8300_o0 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 155, 385928, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 156, some 290, 385928, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m8300_o0 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 274, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 275, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m8300_o0 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 21, some 513, 643214, [src_127], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 514, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m8300_o0 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 740, 771857, [src_129], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 741, some 1026, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m8300_o0 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 943, 900500, [src_131], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 944, some 2264, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2371 2428 book_m8300_o0 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m8300_o0 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m8300_o0 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 107, 385928, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 108, some 218, 385928, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m8300_o0 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 189, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 190, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m8300_o0 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 21, some 365, 643214, [src_127], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 366, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m8300_o0 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 542, 771857, [src_129], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 543, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m8300_o0 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m8300_o0 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 82, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 83, some 116, 257285, [src_133], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m8300_o0 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 31, some 51, 385928, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 52, some 136, 385928, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2371 2428 book_m8300_o0 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 25, some 82, 514571, [src_135], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 83, some 154, 514571, [src_136], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m8300_o0 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 21, some 166, 643214, [src_137], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 167, some 186, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m8300_o0 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m8300_o0 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 59, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 60, some 70, 257285, [src_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m8300_o0 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 31, some 40, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 41, some 57, 385928, [src_138], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 58, some 72, 385928, [src_139], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2371 2428 book_m8300_o0 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 25, some 35, 514571, [src_135], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 47, 514571, [src_140], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 74, 514571, [src_142], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 75, some 78, 514571, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2371 2428 book_m8300_o0 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m8300_o0 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257285, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m8300_o0 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 30, some 35, 385928, [src_1, src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m8300_o0 950 := by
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
end Book_m8300_o0

namespace Book_m6500_o1
theorem band0_a1 : Tail 2371 2428 book_m6500_o1 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m6500_o1 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m6500_o1 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m6500_o1 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m6500_o1 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m6500_o1 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m6500_o1 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m6500_o1 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m6500_o1 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 39, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 40, some 210, 257285, [src_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m6500_o1 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 290, 385928, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2371 2428 book_m6500_o1 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 392, 514571, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2371 2428 book_m6500_o1 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 602, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2371 2428 book_m6500_o1 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 1026, 771857, [src_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide))))
theorem band1_a7 : Tail 2371 2428 book_m6500_o1 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 13⟩ 13 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 14, some 2264, 900500, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))
theorem band2_a1 : Tail 2371 2428 book_m6500_o1 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m6500_o1 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 39, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 40, some 176, 257285, [src_144], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m6500_o1 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 51, 385928, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 52, some 218, 385928, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m6500_o1 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 132, 514571, [src_145], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 133, some 292, 514571, [src_146], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m6500_o1 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 285, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 286, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m6500_o1 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 439, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 440, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m6500_o1 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m6500_o1 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 38, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 39, some 82, 257285, [src_144], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 83, some 116, 257285, [src_133], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m6500_o1 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 31, some 38, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 116, 385928, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 117, some 136, 385928, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_m6500_o1 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 41, 514571, [src_147], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 42, some 154, 514571, [src_119], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m6500_o1 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 122, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 123, some 186, 643214, [src_148], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m6500_o1 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m6500_o1 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 37, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 38, some 58, 257285, [src_149], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 59, some 70, 257285, [src_150], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m6500_o1 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 37, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 50, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 385928, [src_37, src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m6500_o1 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514571, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 48, 514571, [src_105], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 62, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 63, some 78, 514571, [src_152], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m6500_o1 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m6500_o1 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m6500_o1 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 29, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 32, 385928, [src_1, src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 37, 385928, [src_154, src_153], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m6500_o1 950 := by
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
end Book_m6500_o1

namespace Book_m7300_o1
theorem band0_a1 : Tail 2371 2428 book_m7300_o1 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7300_o1 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7300_o1 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7300_o1 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7300_o1 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7300_o1 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7300_o1 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7300_o1 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7300_o1 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7300_o1 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 85, 385928, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 86, some 290, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7300_o1 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 222, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 223, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7300_o1 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 420, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 421, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7300_o1 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 620, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 621, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7300_o1 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 806, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 807, some 2014, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2015, some 2249, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2250, some 2264, 900500, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))))
theorem band2_a1 : Tail 2371 2428 book_m7300_o1 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7300_o1 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 171, some 176, 257285, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2371 2428 book_m7300_o1 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 53, 385928, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 54, some 218, 385928, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7300_o1 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 148, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 149, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7300_o1 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 293, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 294, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7300_o1 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 449, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 450, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7300_o1 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7300_o1 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 62, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 63, some 116, 257285, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7300_o1 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 31, some 38, 385928, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 119, 385928, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 120, some 136, 385928, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_m7300_o1 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 50, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 51, some 154, 514571, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7300_o1 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 126, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 127, some 186, 643214, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7300_o1 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7300_o1 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7300_o1 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 37, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 50, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 385928, [src_37, src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7300_o1 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514571, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 48, 514571, [src_105], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 64, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 65, some 78, 514571, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7300_o1 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7300_o1 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7300_o1 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 40, 385928, [src_57, src_58], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 385928, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7300_o1 950 := by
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
end Book_m7300_o1

namespace Book_m7500_o1
theorem band0_a1 : Tail 2371 2428 book_m7500_o1 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7500_o1 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7500_o1 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7500_o1 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7500_o1 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7500_o1 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7500_o1 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7500_o1 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7500_o1 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7500_o1 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 111, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 112, some 290, 385928, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7500_o1 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 230, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 231, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7500_o1 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 434, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 435, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7500_o1 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 645, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 646, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7500_o1 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 830, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 831, some 2067, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2068, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7500_o1 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7500_o1 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7500_o1 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 74, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 75, some 218, 385928, [src_155], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7500_o1 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 155, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 156, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7500_o1 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 304, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 305, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7500_o1 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 469, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 470, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7500_o1 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7500_o1 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 66, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 67, some 116, 257285, [src_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7500_o1 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 35, some 81, 385928, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 82, some 136, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7500_o1 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 53, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 54, some 154, 514571, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7500_o1 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 132, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 133, some 186, 643214, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7500_o1 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7500_o1 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7500_o1 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 33, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 34, some 44, 385928, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 58, 385928, [src_156], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 59, some 72, 385928, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7500_o1 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 41, 514571, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 42, some 50, 514571, [src_119], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 71, 514571, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 72, some 78, 514571, [src_157], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7500_o1 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7500_o1 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 36, 257285, [src_106, src_107], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 37, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7500_o1 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_57, src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7500_o1 950 := by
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
end Book_m7500_o1

namespace Book_m7700_o1
theorem band0_a1 : Tail 2371 2428 book_m7700_o1 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7700_o1 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7700_o1 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7700_o1 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7700_o1 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7700_o1 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7700_o1 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7700_o1 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7700_o1 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7700_o1 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 116, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 117, some 290, 385928, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7700_o1 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 239, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 240, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7700_o1 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 457, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 458, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7700_o1 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 666, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 667, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7700_o1 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 856, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 857, some 2125, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2126, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7700_o1 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7700_o1 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7700_o1 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 77, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 78, some 218, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7700_o1 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 162, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 163, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7700_o1 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 322, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 323, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7700_o1 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 485, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 486, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7700_o1 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7700_o1 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 70, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 71, some 116, 257285, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7700_o1 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 35, some 85, 385928, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 86, some 136, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7700_o1 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 56, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 57, some 154, 514571, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7700_o1 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 142, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 143, some 186, 643214, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7700_o1 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7700_o1 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7700_o1 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 47, 385928, [src_56], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 48, some 61, 385928, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 62, some 72, 385928, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7700_o1 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 32, 514571, [src_160], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 33, some 42, 514571, [src_40], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 43, some 52, 514571, [src_161], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 53, some 78, 514571, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2371 2428 book_m7700_o1 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7700_o1 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257285, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7700_o1 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_57, src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7700_o1 950 := by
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
end Book_m7700_o1

namespace Book_m7900_o1
theorem band0_a1 : Tail 2371 2428 book_m7900_o1 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7900_o1 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7900_o1 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7900_o1 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7900_o1 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7900_o1 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7900_o1 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7900_o1 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7900_o1 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7900_o1 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 144, 385928, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 145, some 290, 385928, [src_162], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7900_o1 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 256, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 257, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7900_o1 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 473, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 474, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7900_o1 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 687, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 688, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7900_o1 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 882, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 883, some 2183, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2184, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7900_o1 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7900_o1 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7900_o1 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 100, 385928, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 101, some 218, 385928, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7900_o1 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 175, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 176, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7900_o1 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 335, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 336, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7900_o1 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 501, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 502, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7900_o1 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7900_o1 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 74, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 75, some 116, 257285, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7900_o1 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 38, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 132, 385928, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 133, some 136, 385928, [src_164], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7900_o1 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 67, 514571, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 68, some 154, 514571, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7900_o1 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 148, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 149, some 186, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7900_o1 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7900_o1 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7900_o1 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 385928, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2371 2428 book_m7900_o1 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514571, [src_160], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 44, 514571, [src_166], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 59, 514571, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 60, some 78, 514571, [src_168], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2371 2428 book_m7900_o1 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7900_o1 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257285, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7900_o1 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 37, 385928, [src_55, src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 385928, [src_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7900_o1 950 := by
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
end Book_m7900_o1

namespace Book_m7100_ona
theorem band0_a1 : Tail 2371 2428 book_m7100_ona 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7100_ona 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7100_ona 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7100_ona 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7100_ona 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7100_ona 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7100_ona 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7100_ona 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7100_ona 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 37, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 38, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7100_ona 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 85, 385928, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 86, some 290, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7100_ona 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 222, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 223, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7100_ona 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 420, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 421, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7100_ona 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 620, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 621, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7100_ona 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 806, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 807, some 2014, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2015, some 2249, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2250, some 2264, 900500, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))))
theorem band2_a1 : Tail 2371 2428 book_m7100_ona 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7100_ona 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 37, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 38, some 170, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 171, some 176, 257285, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2371 2428 book_m7100_ona 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 53, 385928, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 54, some 218, 385928, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7100_ona 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 148, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 149, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7100_ona 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 293, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 294, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7100_ona 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 449, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 450, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7100_ona 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7100_ona 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 62, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 63, some 116, 257285, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7100_ona 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 31, some 38, 385928, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 119, 385928, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 120, some 136, 385928, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_m7100_ona 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 49, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 50, some 154, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7100_ona 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 126, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 127, some 186, 643214, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7100_ona 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7100_ona 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 37, some 57, 257285, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7100_ona 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 37, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 50, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 385928, [src_37, src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7100_ona 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514571, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 48, 514571, [src_105], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 64, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 65, some 78, 514571, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7100_ona 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7100_ona 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7100_ona 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_57, src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7100_ona 950 := by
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
end Book_m7100_ona

namespace Book_m6000_o2
theorem band0_a1 : Tail 2371 2428 book_m6000_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m6000_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m6000_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m6000_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m6000_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m6000_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m6000_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m6000_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m6000_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 41, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 42, some 210, 257285, [src_143], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m6000_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 290, 385928, [src_52], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide))))
theorem band1_a4 : Tail 2371 2428 book_m6000_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 22, some 392, 514571, [src_145], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide))))
theorem band1_a5 : Tail 2371 2428 book_m6000_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 602, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide))))
theorem band1_a6 : Tail 2371 2428 book_m6000_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 1026, 771857, [src_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide))))
theorem band1_a7 : Tail 2371 2428 book_m6000_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 13⟩ 13 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 14, some 2264, 900500, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))
theorem band2_a1 : Tail 2371 2428 book_m6000_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m6000_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 41, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 42, some 176, 257285, [src_144], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m6000_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 51, 385928, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 52, some 218, 385928, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m6000_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 131, 514571, [src_145], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 132, some 292, 514571, [src_169], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m6000_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 282, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 283, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m6000_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 434, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 435, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m6000_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m6000_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 40, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 41, some 104, 257285, [src_170], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 105, some 116, 257285, [src_171], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m6000_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 31, some 38, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 115, 385928, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 116, some 136, 385928, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_m6000_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 40, 514571, [src_147], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 41, some 154, 514571, [src_105], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m6000_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 120, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 121, some 186, 643214, [src_172], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m6000_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m6000_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 39, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 40, some 62, 257285, [src_173], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 63, some 70, 257285, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m6000_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 37, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 50, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 71, 385928, [src_37, src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 72, some 72, 385928, [src_174], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2371 2428 book_m6000_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 29, 514571, [src_147], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 30, some 38, 514571, [src_176], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 39, some 46, 514571, [src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 47, some 56, 514571, [src_177], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 57, some 78, 514571, [src_178], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m6000_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m6000_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m6000_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 40, 385928, [src_57, src_58], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 385928, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m6000_o2 950 := by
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
end Book_m6000_o2

namespace Book_m7100_o2
theorem band0_a1 : Tail 2371 2428 book_m7100_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7100_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7100_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7100_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7100_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7100_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7100_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7100_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7100_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 37, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 38, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7100_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 85, 385928, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 86, some 290, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7100_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 222, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 223, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7100_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 420, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 421, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7100_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 620, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 621, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7100_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 806, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 807, some 2014, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2015, some 2249, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2250, some 2264, 900500, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))))
theorem band2_a1 : Tail 2371 2428 book_m7100_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7100_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 37, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 38, some 170, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 171, some 176, 257285, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2371 2428 book_m7100_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 53, 385928, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 54, some 218, 385928, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7100_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 148, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 149, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7100_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 293, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 294, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7100_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 449, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 450, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7100_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7100_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 62, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 63, some 116, 257285, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7100_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 31, some 38, 385928, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 119, 385928, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 120, some 136, 385928, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_m7100_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 49, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 50, some 154, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7100_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 126, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 127, some 186, 643214, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7100_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7100_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 37, some 57, 257285, [src_85], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7100_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 37, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 50, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 385928, [src_37, src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7100_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514571, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 48, 514571, [src_105], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 64, 514571, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 65, some 78, 514571, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7100_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7100_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7100_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_57, src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7100_o2 950 := by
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
end Book_m7100_o2

namespace Book_m7350_o2
theorem band0_a1 : Tail 2371 2428 book_m7350_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7350_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7350_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7350_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7350_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7350_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7350_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7350_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7350_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7350_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 86, 385928, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 87, some 290, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7350_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 223, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 224, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7350_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 422, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 423, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7350_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 624, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 625, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7350_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 811, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 812, some 2023, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2024, some 2260, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2261, some 2264, 900500, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))))
theorem band2_a1 : Tail 2371 2428 book_m7350_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7350_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 171, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 172, some 176, 257285, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2371 2428 book_m7350_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 54, 385928, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 55, some 218, 385928, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7350_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 149, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 150, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7350_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 295, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 296, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7350_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 452, 771857, [src_74], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 453, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7350_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7350_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 63, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 64, some 116, 257285, [src_89], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7350_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 31, some 38, 385928, [src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 120, 385928, [src_60], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 121, some 136, 385928, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_m7350_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 50, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 51, some 154, 514571, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7350_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 127, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 128, some 186, 643214, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7350_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7350_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7350_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 30, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 31, some 37, 385928, [src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 50, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 385928, [src_37, src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7350_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 40, 514571, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 41, some 49, 514571, [src_179], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 50, some 67, 514571, [src_180], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 68, some 78, 514571, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7350_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7350_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7350_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_57, src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7350_o2 950 := by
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
end Book_m7350_o2

namespace Book_m7500_o2
theorem band0_a1 : Tail 2371 2428 book_m7500_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7500_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7500_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7500_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7500_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7500_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7500_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7500_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7500_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7500_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 111, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 112, some 290, 385928, [src_132], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7500_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 230, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 231, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7500_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 434, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 435, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7500_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 645, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 646, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7500_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 830, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 831, some 2067, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2068, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7500_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7500_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7500_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 74, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 75, some 218, 385928, [src_155], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7500_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 155, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 156, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7500_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 304, 643214, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 305, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7500_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 468, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 469, some 574, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7500_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7500_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 66, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 67, some 116, 257285, [src_88], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7500_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 35, some 81, 385928, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 82, some 136, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7500_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 53, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 54, some 154, 514571, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7500_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 132, 643214, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 133, some 186, 643214, [src_94], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7500_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7500_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7500_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 33, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 34, some 44, 385928, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 58, 385928, [src_156], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 59, some 72, 385928, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7500_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 41, 514571, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 42, some 50, 514571, [src_119], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 71, 514571, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 72, some 78, 514571, [src_157], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7500_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7500_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 36, 257285, [src_106, src_107], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 37, some 42, 257285, [src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7500_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 385928, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 385928, [src_55, src_90], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 385928, [src_57, src_122], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7500_o2 950 := by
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
end Book_m7500_o2

namespace Book_m7650_o2
theorem band0_a1 : Tail 2371 2428 book_m7650_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7650_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7650_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7650_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7650_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7650_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7650_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7650_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7650_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7650_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 115, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 116, some 290, 385928, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7650_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 237, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 238, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7650_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 453, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 454, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7650_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 661, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 662, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7650_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 850, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 851, some 2110, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2111, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7650_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7650_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7650_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 76, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 77, some 218, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7650_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 160, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 161, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7650_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 319, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 320, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7650_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 480, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 481, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7650_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7650_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 69, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 70, some 116, 257285, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7650_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 35, some 84, 385928, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 85, some 136, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7650_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 55, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 56, some 154, 514571, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7650_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 140, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 141, some 186, 643214, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7650_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7650_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 56, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 57, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7650_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 47, 385928, [src_56], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 48, some 61, 385928, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 62, some 72, 385928, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7650_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514571, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 41, 514571, [src_118], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 42, some 51, 514571, [src_119], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 76, 514571, [src_181], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 77, some 78, 514571, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2371 2428 book_m7650_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7650_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257285, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7650_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 29, 385928, [src_87], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 30, some 33, 385928, [src_1, src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 34, some 40, 385928, [src_154, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 385928, [src_32], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7650_o2 950 := by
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
end Book_m7650_o2

namespace Book_m7750_o2
theorem band0_a1 : Tail 2371 2428 book_m7750_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7750_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7750_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7750_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7750_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7750_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7750_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7750_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7750_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7750_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 117, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 118, some 290, 385928, [src_109], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7750_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 241, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 242, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7750_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 461, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 462, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7750_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 671, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 672, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7750_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 863, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 864, some 2139, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2140, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7750_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7750_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7750_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 78, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 79, some 218, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7750_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 163, 514571, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 164, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7750_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 325, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 326, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7750_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 489, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 490, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7750_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7750_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 71, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 72, some 116, 257285, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7750_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 35, some 85, 385928, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 86, some 136, 385928, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7750_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 57, 514571, [src_92], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 58, some 154, 514571, [src_178], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7750_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 143, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 144, some 186, 643214, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7750_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7750_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7750_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 34, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 47, 385928, [src_56], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 48, some 61, 385928, [src_159], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 62, some 72, 385928, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2371 2428 book_m7750_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514571, [src_160], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 43, 514571, [src_166], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 44, some 55, 514571, [src_182], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 56, some 78, 514571, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2371 2428 book_m7750_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7750_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257285, [src_106, src_108], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257285, [src_143], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7750_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 37, 385928, [src_55, src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 385928, [src_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7750_o2 950 := by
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
end Book_m7750_o2

namespace Book_m7900_o2
theorem band0_a1 : Tail 2371 2428 book_m7900_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m7900_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m7900_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m7900_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m7900_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m7900_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m7900_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m7900_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m7900_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m7900_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 120, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 121, some 290, 385928, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m7900_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 256, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 257, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m7900_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 473, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 474, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m7900_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 687, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 688, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m7900_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 882, 900500, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 883, some 2182, 900500, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2183, some 2264, 900500, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2371 2428 book_m7900_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m7900_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m7900_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 81, 385928, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 82, some 218, 385928, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m7900_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 175, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 176, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m7900_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 334, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 335, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m7900_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 501, 771857, [src_110], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 502, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m7900_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m7900_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 74, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 75, some 116, 257285, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m7900_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 38, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 132, 385928, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 133, some 136, 385928, [src_164], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2371 2428 book_m7900_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 67, 514571, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 68, some 154, 514571, [src_49], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m7900_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 148, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 149, some 186, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m7900_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m7900_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257285, [src_99], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m7900_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 385928, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2371 2428 book_m7900_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514571, [src_160], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 44, 514571, [src_166], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 59, 514571, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 60, some 78, 514571, [src_168], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2371 2428 book_m7900_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m7900_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_107], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m7900_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 37, 385928, [src_55, src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 385928, [src_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m7900_o2 950 := by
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
end Book_m7900_o2

namespace Book_m8050_o2
theorem band0_a1 : Tail 2371 2428 book_m8050_o2 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_m8050_o2 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_m8050_o2 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_m8050_o2 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_m8050_o2 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_m8050_o2 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_m8050_o2 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_m8050_o2 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 170, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 171, none⟩ 26 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_m8050_o2 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 210, 257285, [src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 211, none⟩ 26 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2371 2428 book_m8050_o2 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 148, 385928, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 149, some 290, 385928, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 291, none⟩ 26 385928 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2371 2428 book_m8050_o2 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 263, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 264, some 392, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 393, none⟩ 26 514571 490000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2371 2428 book_m8050_o2 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 484, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 485, some 602, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 603, none⟩ 26 643214 470000 60000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2371 2428 book_m8050_o2 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 714, 771857, [src_129], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 715, some 1026, 771857, [src_76], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 1027, none⟩ 26 771857 450000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2371 2428 book_m8050_o2 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 910, 900500, [src_131], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 911, some 2264, 900500, [src_183], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2265, none⟩ 26 900500 410000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2371 2428 book_m8050_o2 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 515000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_m8050_o2 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 176, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 177, none⟩ 27 257285 505000 25000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2371 2428 book_m8050_o2 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 102, 385928, [src_9], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 103, some 218, 385928, [src_163], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 219, none⟩ 27 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2371 2428 book_m8050_o2 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 180, 514571, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 181, some 292, 514571, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 293, none⟩ 27 514571 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2371 2428 book_m8050_o2 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 343, 643214, [src_158], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 344, some 392, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 393, none⟩ 27 643214 490000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2371 2428 book_m8050_o2 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 521, 771857, [src_129], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 522, some 574, 771857, [src_75], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 575, none⟩ 27 771857 470000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2371 2428 book_m8050_o2 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_m8050_o2 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 77, 257285, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 78, some 116, 257285, [src_185], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 117, none⟩ 30 257285 515000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2371 2428 book_m8050_o2 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 38, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 136, 385928, [src_59], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 137, none⟩ 30 385928 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2371 2428 book_m8050_o2 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 70, 514571, [src_160], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 71, some 154, 514571, [src_157], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 155, none⟩ 30 514571 505000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_m8050_o2 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 153, 643214, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 154, some 186, 643214, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 187, none⟩ 30 643214 505000 25000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_m8050_o2 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_m8050_o2 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 58, 257285, [src_98], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 59, some 70, 257285, [src_150], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_m8050_o2 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 385928, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 53, 385928, [src_101], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 54, some 72, 385928, [src_165], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2371 2428 book_m8050_o2 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514571, [src_160], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 44, 514571, [src_166], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 61, 514571, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 62, some 78, 514571, [src_168], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 79, none⟩ 38 514571 515000 15000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2371 2428 book_m8050_o2 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128642 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_m8050_o2 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257285, [src_106, src_107], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257285, [src_61], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257285 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2371 2428 book_m8050_o2 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 385928, [src_53], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 37, 385928, [src_55, src_54], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 385928, [src_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 385928 520000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6977.Band2371.OrdinaryComplete.Catalogue 2371 2428 book_m8050_o2 950 := by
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
end Book_m8050_o2

end Koala6977.Band2371.MergeBookRoutes
