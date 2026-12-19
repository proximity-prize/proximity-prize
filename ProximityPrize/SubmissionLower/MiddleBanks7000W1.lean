import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931]
private theorem hMF_o4 : cFastB 60 60 28 246 60 60 = 957 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 60 60 28 246 (nmin (186 + 1) 60) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 957 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 186 60 60 28 = (150249, 16150013, 5819778) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 137 60 60 28 80 107 0 = 813721 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 137 60 60 28 80 27 813721 = 5559381 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 137 60 60 28 27 0 5559381 = 5988726 := by decide +kernel
private theorem hTR_o4 : triRankFastB 137 186 60 60 28 = 5988726 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 40 266 0 0 = (978551, 7841286) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 40 226 978551 7841286 = (5690574, 74825897) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 40 186 5690574 74825897 = (10111108, 253482349) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 40 146 10111108 253482349 = (13019408, 483507869) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 40 106 13019408 483507869 = (14401704, 645277418) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 40 66 14401704 645277418 = (14608263, 676277763) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 40 26 14608263 676277763 = (14608263, 676277763) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 186 60 60 28 246 4 30 cML_o4 rIL_o4 957 26 0 14608263 676277763 = (14608263, 676277763) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 186 60 60 28 246 4 = (14608263, 676277763) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 976 1340 1 ⟨137, 186, 60, 60, 28, 4, 101793⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_o5 : cFastB 62 62 29 258 62 62 = 1020 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 62 62 29 258 (nmin (196 + 1) 62) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1020 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 196 62 62 29 = (169320, 19130525, 6783300) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 144 62 62 29 80 117 0 = 795399 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 144 62 62 29 80 37 795399 = 6032489 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 144 62 62 29 37 0 6032489 = 7091469 := by decide +kernel
private theorem hTR_o5 : triRankFastB 144 196 62 62 29 = 7091469 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 280 0 0 = (1032101, 9300338) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 240 1032101 9300338 = (6207632, 86475875) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 200 6207632 86475875 = (11285698, 292425978) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 160 11285698 292425978 = (14755178, 567457818) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 120 14755178 567457818 = (16593063, 783913037) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 80 16593063 783913037 = (17009443, 847408015) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 40 17009443 847408015 = (17010214, 847553089) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 0 17010214 847553089 = (17010214, 847553089) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 196 62 62 29 258 5 = (17010214, 847553089) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 976 1340 1 ⟨144, 196, 62, 62, 29, 5, 20358⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 64 64 30 265 64 64 = 1085 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 64 64 30 265 (nmin (201 + 1) 64) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1085 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 201 64 64 30 = (184450, 21389690, 7628480) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 148 64 64 30 80 122 0 = 838550 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 148 64 64 30 80 42 838550 = 6440452 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 148 64 64 30 42 0 6440452 = 7952880 := by decide +kernel
private theorem hTR_o6 : triRankFastB 148 201 64 64 30 = 7952880 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 289 0 0 = (1055901, 10569795) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 249 1055901 10569795 = (6527752, 95957337) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 209 6527752 95957337 = (12105462, 322296516) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 169 12105462 322296516 = (15975802, 629003296) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 129 15975802 629003296 = (18110181, 880782769) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 89 18110181 880782769 = (18673381, 967211741) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 49 18673381 967211741 = (18678431, 968159210) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 40 9 18678431 968159210 = (18678431, 968159210) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 201 64 64 30 265 6 32 cML_o6 rIL_o6 1085 9 0 18678431 968159210 = (18678431, 968159210) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 201 64 64 30 265 6 = (18678431, 968159210) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 976 1340 1 ⟨148, 201, 64, 64, 30, 6, 24795⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141]
private theorem hMF_o7 : cFastB 66 66 31 273 66 66 = 1152 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 66 66 31 273 (nmin (207 + 1) 66) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1152 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 207 66 66 31 = (201600, 24080736, 8600272) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 152 66 66 31 80 128 0 = 850066 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 152 66 66 31 80 48 850066 = 6730056 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 152 66 66 31 48 0 6730056 = 8890395 := by decide +kernel
private theorem hTR_o7 : triRankFastB 152 207 66 66 31 = 8890395 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 299 0 0 = (1085651, 11952141) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 259 1085651 11952141 = (6882860, 106458260) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 219 6882860 106458260 = (13040767, 356139210) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 179 13040767 356139210 = (17390287, 700438330) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 139 17390287 700438330 = (19896607, 996411050) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 99 19896607 996411050 = (20673351, 1116308488) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 59 20673351 1116308488 = (20693235, 1120039043) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 40 19 20693235 1120039043 = (20693235, 1120039043) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 207 66 66 31 273 7 33 cML_o7 rIL_o7 1152 19 0 20693235 1120039043 = (20693235, 1120039043) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 207 66 66 31 273 7 = (20693235, 1120039043) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 66 + 273 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 976 1340 1 ⟨152, 207, 66, 66, 31, 7, 43949⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1209, 1248, 1286, 1323, 1359, 1394, 1428, 1461, 1493, 1524, 1554, 1583, 1611, 1638, 1664, 1689, 1713, 1736, 1758, 1779, 1799, 1818, 1836, 1853, 1869, 1884, 1898, 1911, 1923, 1934, 1944, 1953, 1961, 1968, 1974, 1979, 1983]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951]
private theorem hMF_o8 : cFastB 88 86 38 360 86 88 = 1986 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1986 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 88 86 38 360 (nmin (272 + 1) 86) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 1986 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 272 88 86 38 = (454924, 71524479, 25701063) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 200 88 86 38 80 193 0 = 1121841 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 200 88 86 38 80 113 1121841 = 9272297 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 200 88 86 38 80 33 9272297 = 25197498 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 200 88 86 38 33 0 25197498 = 26349418 := by decide +kernel
private theorem hTR_o8 : triRankFastB 200 272 88 86 38 = 26349418 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 80 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 193 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 408 0 0 = (1454551, 20363712) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 368 1454551 20363712 = (10198090, 177600492) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 328 10198090 177600492 = (25817060, 636671471) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 288 25817060 636671471 = (39024037, 1456867474) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 248 39024037 1456867474 = (49075437, 2477077354) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 208 49075437 2477077354 = (55949237, 3446416834) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 168 55949237 3446416834 = (59651872, 4111965294) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 128 59651872 4111965294 = (60659442, 4330186724) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 88 60659442 4330186724 = (60678790, 4335072617) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 48 60678790 4335072617 = (60678790, 4335072617) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 40 8 60678790 4335072617 = (60678790, 4335072617) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 272 88 86 38 360 10 44 cML_o8 rIL_o8 1986 8 0 60678790 4335072617 = (60678790, 4335072617) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 272 88 86 38 360 10 = (60678790, 4335072617) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 88 + 360 = 40 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 408 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 976 1340 1 ⟨200, 272, 88, 86, 38, 10, 700⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867]
private theorem hMF_o9 : cFastB 58 58 26 239 58 58 = 891 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o9 : buildCMid 58 58 26 239 (nmin (181 + 1) 58) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 891 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 181 58 58 26 = (136323, 14246496, 5089500) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 133 58 58 26 80 102 0 = 766173 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 133 58 58 26 80 22 766173 = 5028292 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 133 58 58 26 22 0 5028292 = 5265606 := by decide +kernel
private theorem hTR_o9 : triRankFastB 133 181 58 58 26 = 5265606 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 40 257 0 0 = (966651, 4846455) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 40 217 966651 4846455 = (5442054, 54516065) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 40 177 5442054 54516065 = (9583611, 202396154) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 40 137 9583611 202396154 = (12327911, 405438234) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 40 97 12327911 405438234 = (13651766, 553581282) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 40 57 13651766 553581282 = (13861919, 584024491) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 40 17 13861919 584024491 = (13861919, 584024491) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 181 58 58 26 239 1 29 cML_o9 rIL_o9 891 17 0 13861919 584024491 = (13861919, 584024491) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 181 58 58 26 239 1 = (13861919, 584024491) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 976 1340 1 ⟨133, 181, 58, 58, 26, 1, 783⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303]
private theorem hMF_h0 : cFastB 33 33 15 136 33 33 = 304 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_h0 : buildCMid 33 33 15 136 (nmin (103 + 1) 33) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 304 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 103 33 33 15 = (26600, 1581560, 563320) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 76 33 33 15 80 24 0 = 449263 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 76 33 33 15 24 0 449263 = 593553 := by decide +kernel
private theorem hTR_h0 : triRankFastB 76 103 33 33 15 = 593553 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 103 33 33 15 136 1 17 cML_h0 rIL_h0 304 40 129 0 0 = (471091, 2529547) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 103 33 33 15 136 1 17 cML_h0 rIL_h0 304 40 89 471091 2529547 = (1224920, 20298240) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 103 33 33 15 136 1 17 cML_h0 rIL_h0 304 40 49 1224920 20298240 = (1502981, 36712351) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 103 33 33 15 136 1 17 cML_h0 rIL_h0 304 40 9 1502981 36712351 = (1510240, 37355104) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 103 33 33 15 136 1 17 cML_h0 rIL_h0 304 9 0 1510240 37355104 = (1510240, 37355104) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 103 33 33 15 136 1 = (1510240, 37355104) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 33 + 136 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  exact hPK_h0_4
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 976 1340 2 ⟨76, 103, 33, 33, 15, 1, 91⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970, 1010, 1051, 1092, 1134, 1176]
private theorem hMF_h1 : cFastB 67 67 32 275 67 67 = 1188 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_h1 : buildCMid 67 67 32 275 (nmin (208 + 1) 67) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 1188 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 208 67 67 32 = (208494, 25057692, 9034344) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 153 67 67 32 80 129 0 = 890369 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 153 67 67 32 80 49 890369 = 6960842 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 153 67 67 32 49 0 6960842 = 9259487 := by decide +kernel
private theorem hTR_h1 : triRankFastB 153 208 67 67 32 = 9259487 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 302 0 0 = (1014251, 24353936) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 262 1014251 24353936 = (6423183, 185776458) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 222 6423183 185776458 = (11929703, 509794182) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 182 11929703 509794182 = (15535983, 864697182) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 142 15535983 864697182 = (17242759, 1098667193) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 102 17242759 1098667193 = (17458877, 1135747650) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 62 17458877 1135747650 = (17458877, 1135747650) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 40 22 17458877 1135747650 = (17458877, 1135747650) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 208 67 67 32 275 20 34 cML_h1 rIL_h1 1188 22 0 17458877 1135747650 = (17458877, 1135747650) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 208 67 67 32 275 20 = (17458877, 1135747650) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 67 + 275 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  exact hPK_h1_8
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 976 1340 2 ⟨153, 208, 67, 67, 32, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
