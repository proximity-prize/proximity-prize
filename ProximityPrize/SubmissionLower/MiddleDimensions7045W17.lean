import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704517 : WindowCert :=
  { lo := 2751, hi := 2900
    ones := ![
    ⟨192,261,86,86,41,1,96217⟩,
    ⟨192,261,86,86,41,1,96217⟩,
    ⟨192,261,86,86,41,1,96217⟩,
    ⟨192,261,86,86,41,1,96217⟩,
    ⟨213,290,93,93,44,2,150363⟩,
    ⟨213,290,93,93,44,2,150363⟩,
    ⟨323,439,143,143,67,8,245915⟩,
    ⟨366,498,162,162,78,10,28190⟩,
    ⟨366,498,162,162,78,9,9133⟩,
    ⟨318,432,143,143,69,3,1958⟩]
    h0 := ⟨50,68,21,21,9,2,102⟩
    h1 := ⟨50,68,21,21,9,2,102⟩
    mI := 0
    skI := ⟨53,208,66,66,29,5,2⟩
    mT := 0
    skT := ⟨53,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨53,229,73,73,35,6,1⟩
  }

private theorem stats_w17_7045_row0 : triStatsFast 261 86 86 41 = (423108, 64000237, 23540321) := by decide +kernel
private theorem rank_w17_7045_row0_0 : triRankChunk 192 86 86 41 70 192 0 = 793542 := by decide +kernel
private theorem rank_w17_7045_row0_1 : triRankChunk 192 86 86 41 70 122 793542 = 6355390 := by decide +kernel
private theorem rank_w17_7045_row0_2 : triRankChunk 192 86 86 41 70 52 6355390 = 19683790 := by decide +kernel
private theorem rank_w17_7045_row0_3 : triRankChunk 192 86 86 41 52 0 19683790 = 23457924 := by decide +kernel
private theorem rank_w17_7045_row0 : triRankFastB 192 261 86 86 41 = 23457924 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 70 + 192 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row0_0]
  rw [show 192 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row0_1]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row0_2]
  exact rank_w17_7045_row0_3
private def cML_ug_w17_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1112, 1152, 1191, 1229, 1266, 1302, 1337, 1371, 1404, 1436, 1467, 1497, 1526, 1554, 1581, 1607, 1632, 1656, 1679, 1701, 1722, 1742, 1761, 1779, 1796, 1812, 1827, 1841, 1854, 1866, 1877, 1887, 1896, 1904, 1911, 1917, 1922, 1926, 1929, 1931]
private def rIL_ug_w17_7045_row0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889]
private theorem cMF_ug_w17_7045_row0 : cFastB 86 86 41 347 86 86 = 1932 := by decide +kernel
private theorem root_ug_w17_7045_row0 : Nat.sqrt 1932 = 43 := by decide +kernel
private theorem cm_ug_w17_7045_row0 : buildCMid 86 86 41 347 (nmin (261 + 1) 86) 0 = cML_ug_w17_7045_row0 := by decide +kernel
private theorem rl_ug_w17_7045_row0 : buildRInf 1 1932 200 1 = rIL_ug_w17_7045_row0 := by decide +kernel
private theorem ug_w17_7045_row0_0 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 407 0 0 = (430297, 1645902) := by decide +kernel
private theorem ug_w17_7045_row0_1 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 381 430297 1645902 = (3022029, 18181986) := by decide +kernel
private theorem ug_w17_7045_row0_2 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 355 3022029 18181986 = (9420749, 77649450) := by decide +kernel
private theorem ug_w17_7045_row0_3 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 329 9420749 77649450 = (19455434, 218257084) := by decide +kernel
private theorem ug_w17_7045_row0_4 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 303 19455434 218257084 = (29102359, 478465814) := by decide +kernel
private theorem ug_w17_7045_row0_5 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 277 29102359 478465814 = (37726221, 882634105) := by decide +kernel
private theorem ug_w17_7045_row0_6 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 251 37726221 882634105 = (45096528, 1409958170) := by decide +kernel
private theorem ug_w17_7045_row0_7 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 225 45096528 1409958170 = (51161678, 2000500668) := by decide +kernel
private theorem ug_w17_7045_row0_8 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 199 51161678 2000500668 = (55920796, 2586453126) := by decide +kernel
private theorem ug_w17_7045_row0_9 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 173 55920796 2586453126 = (59373882, 3099901880) := by decide +kernel
private theorem ug_w17_7045_row0_10 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 147 59373882 3099901880 = (61534547, 3475501357) := by decide +kernel
private theorem ug_w17_7045_row0_11 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 121 61534547 3475501357 = (62548209, 3676786214) := by decide +kernel
private theorem ug_w17_7045_row0_12 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 95 62548209 3676786214 = (62783964, 3729457056) := by decide +kernel
private theorem ug_w17_7045_row0_13 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 69 62783964 3729457056 = (62786361, 3730056105) := by decide +kernel
private theorem ug_w17_7045_row0_14 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 43 62786361 3730056105 = (62786361, 3730056105) := by decide +kernel
private theorem ug_w17_7045_row0_15 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 26 17 62786361 3730056105 = (62786361, 3730056105) := by decide +kernel
private theorem ug_w17_7045_row0_16 : pluckerChunk 261 86 86 41 347 1 43 cML_ug_w17_7045_row0 rIL_ug_w17_7045_row0 1932 17 0 62786361 3730056105 = (62786361, 3730056105) := by decide +kernel
private theorem ug_w17_7045_row0 : pluckerUGFast 261 86 86 41 347 1 = (62786361, 3730056105) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_row0 root_ug_w17_7045_row0 cm_ug_w17_7045_row0 rl_ug_w17_7045_row0
  rw [show 86 + 347 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_0]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_1]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_2]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_3]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_4]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_5]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_6]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_7]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_8]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_9]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_10]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_11]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_12]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_13]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_14]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row0_15]
  exact ug_w17_7045_row0_16
private theorem w17_7045_row0 : rowCheck 2751 2900 1 ⟨192,261,86,86,41,1,96217⟩ = true :=
  rowCheck_of_vals stats_w17_7045_row0 rank_w17_7045_row0 ug_w17_7045_row0 (by decide +kernel)

private theorem stats_w17_7045_row4 : triStatsFast 290 93 93 44 = (550125, 92134500, 33123990) := by decide +kernel
private theorem rank_w17_7045_row4_0 : triRankChunk 213 93 93 44 70 221 0 = 774455 := by decide +kernel
private theorem rank_w17_7045_row4_1 : triRankChunk 213 93 93 44 70 151 774455 = 6491150 := by decide +kernel
private theorem rank_w17_7045_row4_2 : triRankChunk 213 93 93 44 70 81 6491150 = 21815753 := by decide +kernel
private theorem rank_w17_7045_row4_3 : triRankChunk 213 93 93 44 70 11 21815753 = 33852402 := by decide +kernel
private theorem rank_w17_7045_row4_4 : triRankChunk 213 93 93 44 11 0 33852402 = 33911175 := by decide +kernel
private theorem rank_w17_7045_row4 : triRankFastB 213 290 93 93 44 = 33911175 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 70 + 221 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row4_0]
  rw [show 221 = 70 + 151 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row4_1]
  rw [show 151 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row4_2]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row4_3]
  exact rank_w17_7045_row4_4
private def cML_ug_w17_7045_row4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_ug_w17_7045_row4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247]
private theorem cMF_ug_w17_7045_row4 : cFastB 93 93 44 383 93 93 = 2250 := by decide +kernel
private theorem root_ug_w17_7045_row4 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem cm_ug_w17_7045_row4 : buildCMid 93 93 44 383 (nmin (290 + 1) 93) 0 = cML_ug_w17_7045_row4 := by decide +kernel
private theorem rl_ug_w17_7045_row4 : buildRInf 2 2250 200 1 = rIL_ug_w17_7045_row4 := by decide +kernel
private theorem ug_w17_7045_row4_0 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 450 0 0 = (478709, 2309243) := by decide +kernel
private theorem ug_w17_7045_row4_1 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 424 478709 2309243 = (3379113, 23692767) := by decide +kernel
private theorem ug_w17_7045_row4_2 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 398 3379113 23692767 = (10592829, 97774347) := by decide +kernel
private theorem ug_w17_7045_row4_3 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 372 10592829 97774347 = (22983695, 270495551) := by decide +kernel
private theorem ug_w17_7045_row4_4 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 346 22983695 270495551 = (35841372, 590284523) := by decide +kernel
private theorem ug_w17_7045_row4_5 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 320 35841372 590284523 = (47616128, 1095980828) := by decide +kernel
private theorem ug_w17_7045_row4_6 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 294 47616128 1095980828 = (57997361, 1785735201) := by decide +kernel
private theorem ug_w17_7045_row4_7 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 268 57997361 1785735201 = (66866715, 2602985492) := by decide +kernel
private theorem ug_w17_7045_row4_8 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 242 66866715 2602985492 = (74215069, 3470011691) := by decide +kernel
private theorem ug_w17_7045_row4_9 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 216 74215069 3470011691 = (80042423, 4307721798) := by decide +kernel
private theorem ug_w17_7045_row4_10 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 190 80042423 4307721798 = (84348777, 5037023813) := by decide +kernel
private theorem ug_w17_7045_row4_11 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 164 84348777 5037023813 = (87146012, 5581316177) := by decide +kernel
private theorem ug_w17_7045_row4_12 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 138 87146012 5581316177 = (88577234, 5895402638) := by decide +kernel
private theorem ug_w17_7045_row4_13 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 112 88577234 5895402638 = (89011525, 6001653288) := by decide +kernel
private theorem ug_w17_7045_row4_14 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 86 89011525 6001653288 = (89032644, 6007356438) := by decide +kernel
private theorem ug_w17_7045_row4_15 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 60 89032644 6007356438 = (89032644, 6007356438) := by decide +kernel
private theorem ug_w17_7045_row4_16 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 34 89032644 6007356438 = (89032644, 6007356438) := by decide +kernel
private theorem ug_w17_7045_row4_17 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 26 8 89032644 6007356438 = (89032644, 6007356438) := by decide +kernel
private theorem ug_w17_7045_row4_18 : pluckerChunk 290 93 93 44 383 2 47 cML_ug_w17_7045_row4 rIL_ug_w17_7045_row4 2250 8 0 89032644 6007356438 = (89032644, 6007356438) := by decide +kernel
private theorem ug_w17_7045_row4 : pluckerUGFast 290 93 93 44 383 2 = (89032644, 6007356438) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_row4 root_ug_w17_7045_row4 cm_ug_w17_7045_row4 rl_ug_w17_7045_row4
  rw [show 93 + 383 = 26 + 450 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_0]
  rw [show 450 = 26 + 424 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_1]
  rw [show 424 = 26 + 398 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_2]
  rw [show 398 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_3]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_4]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_5]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_6]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_7]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_8]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_9]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_10]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_11]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_12]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_13]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_14]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_15]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_16]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row4_17]
  exact ug_w17_7045_row4_18
private theorem w17_7045_row4 : rowCheck 2751 2900 1 ⟨213,290,93,93,44,2,150363⟩ = true :=
  rowCheck_of_vals stats_w17_7045_row4 rank_w17_7045_row4 ug_w17_7045_row4 (by decide +kernel)

private theorem stats_w17_7045_row6 : triStatsFast 439 143 143 67 = (1929466, 490194320, 178682988) := by decide +kernel
private theorem rank_w17_7045_row6_0 : triRankChunk 323 143 143 67 70 370 0 = 1288406 := by decide +kernel
private theorem rank_w17_7045_row6_1 : triRankChunk 323 143 143 67 70 300 1288406 = 9961752 := by decide +kernel
private theorem rank_w17_7045_row6_2 : triRankChunk 323 143 143 67 70 230 9961752 = 34240453 := by decide +kernel
private theorem rank_w17_7045_row6_3 : triRankChunk 323 143 143 67 70 160 34240453 = 81435734 := by decide +kernel
private theorem rank_w17_7045_row6_4 : triRankChunk 323 143 143 67 70 90 81435734 = 148418254 := by decide +kernel
private theorem rank_w17_7045_row6_5 : triRankChunk 323 143 143 67 70 20 148418254 = 179530577 := by decide +kernel
private theorem rank_w17_7045_row6_6 : triRankChunk 323 143 143 67 20 0 179530577 = 180006052 := by decide +kernel
private theorem rank_w17_7045_row6 : triRankFastB 323 439 143 143 67 = 180006052 := by
  apply triRankFastB_of_chunk
  rw [show 439 + 1 = 70 + 370 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row6_0]
  rw [show 370 = 70 + 300 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row6_1]
  rw [show 300 = 70 + 230 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row6_2]
  rw [show 230 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row6_3]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row6_4]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row6_5]
  exact rank_w17_7045_row6_6
private def cML_ug_w17_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3025, 3091, 3156, 3220, 3283, 3345, 3406, 3466, 3525, 3583, 3640, 3696, 3751, 3805, 3858, 3910, 3961, 4011, 4060, 4108, 4155, 4201, 4246, 4290, 4333, 4375, 4416, 4456, 4495, 4533, 4570, 4606, 4641, 4675, 4708, 4740, 4771, 4801, 4830, 4858, 4885, 4911, 4936, 4960, 4983, 5005, 5026, 5046, 5065, 5083, 5100, 5116, 5131, 5145, 5158, 5170, 5181, 5191, 5200, 5208, 5215, 5221, 5226, 5230, 5233, 5235]
private def rIL_ug_w17_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792, 4862, 4933, 5004, 5076, 5148, 5221]
private theorem cMF_ug_w17_7045_row6 : cFastB 143 143 67 582 143 143 = 5236 := by decide +kernel
private theorem root_ug_w17_7045_row6 : Nat.sqrt 5236 = 72 := by decide +kernel
private theorem cm_ug_w17_7045_row6 : buildCMid 143 143 67 582 (nmin (439 + 1) 143) 0 = cML_ug_w17_7045_row6 := by decide +kernel
private theorem rl_ug_w17_7045_row6 : buildRInf 8 5236 200 1 = rIL_ug_w17_7045_row6 := by decide +kernel
private theorem ug_w17_7045_row6_0 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 699 0 0 = (725956, 7855168) := by decide +kernel
private theorem ug_w17_7045_row6_1 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 673 725956 7855168 = (5202792, 67619931) := by decide +kernel
private theorem ug_w17_7045_row6_2 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 647 5202792 67619931 = (16578809, 251914814) := by decide +kernel
private theorem ug_w17_7045_row6_3 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 621 16578809 251914814 = (37583413, 654364394) := by decide +kernel
private theorem ug_w17_7045_row6_4 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 595 37583413 654364394 = (70527116, 1385526394) := by decide +kernel
private theorem ug_w17_7045_row6_5 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 569 70527116 1385526394 = (115272245, 2566582080) := by decide +kernel
private theorem ug_w17_7045_row6_6 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 543 115272245 2566582080 = (160228325, 4304899708) := by decide +kernel
private theorem ug_w17_7045_row6_7 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 517 160228325 4304899708 = (202760201, 6691466789) := by decide +kernel
private theorem ug_w17_7045_row6_8 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 491 202760201 6691466789 = (242317993, 9761974009) := by decide +kernel
private theorem ug_w17_7045_row6_9 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 465 242317993 9761974009 = (278531296, 13454524761) := by decide +kernel
private theorem ug_w17_7045_row6_10 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 439 278531296 13454524761 = (311230051, 17629711867) := by decide +kernel
private theorem ug_w17_7045_row6_11 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 413 311230051 17629711867 = (340389285, 22108885319) := by decide +kernel
private theorem ug_w17_7045_row6_12 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 387 340389285 22108885319 = (366008983, 26707991987) := by decide +kernel
private theorem ug_w17_7045_row6_13 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 361 366008983 26707991987 = (388089145, 31242975999) := by decide +kernel
private theorem ug_w17_7045_row6_14 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 335 388089145 31242975999 = (406629771, 35529781483) := by decide +kernel
private theorem ug_w17_7045_row6_15 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 309 406629771 35529781483 = (421630861, 39384352567) := by decide +kernel
private theorem ug_w17_7045_row6_16 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 283 421630861 39384352567 = (433093329, 42622904837) := by decide +kernel
private theorem ug_w17_7045_row6_17 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 257 433093329 42622904837 = (441104163, 45089427992) := by decide +kernel
private theorem ug_w17_7045_row6_18 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 231 441104163 45089427992 = (446014185, 46725897532) := by decide +kernel
private theorem ug_w17_7045_row6_19 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 205 446014185 46725897532 = (448412191, 47587729270) := by decide +kernel
private theorem ug_w17_7045_row6_20 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 179 448412191 47587729270 = (449115465, 47860074201) := by decide +kernel
private theorem ug_w17_7045_row6_21 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 153 449115465 47860074201 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w17_7045_row6_22 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 127 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w17_7045_row6_23 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 101 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w17_7045_row6_24 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 75 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w17_7045_row6_25 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 49 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w17_7045_row6_26 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 26 23 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w17_7045_row6_27 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w17_7045_row6 rIL_ug_w17_7045_row6 5236 23 0 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w17_7045_row6 : pluckerUGFast 439 143 143 67 582 8 = (449149471, 47874218080) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_row6 root_ug_w17_7045_row6 cm_ug_w17_7045_row6 rl_ug_w17_7045_row6
  rw [show 143 + 582 = 26 + 699 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_0]
  rw [show 699 = 26 + 673 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_1]
  rw [show 673 = 26 + 647 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_2]
  rw [show 647 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_3]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_4]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_5]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_6]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_7]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_8]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_9]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_10]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_11]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_12]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_13]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_14]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_15]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_16]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_17]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_18]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_19]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_20]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_21]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_22]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_23]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_24]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_25]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row6_26]
  exact ug_w17_7045_row6_27
private theorem w17_7045_row6 : rowCheck 2751 2900 1 ⟨323,439,143,143,67,8,245915⟩ = true :=
  rowCheck_of_vals stats_w17_7045_row6 rank_w17_7045_row6 ug_w17_7045_row6 (by decide +kernel)

private theorem stats_w17_7045_row7 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w17_7045_row7_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem rank_w17_7045_row7_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem rank_w17_7045_row7_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem rank_w17_7045_row7_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem rank_w17_7045_row7_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem rank_w17_7045_row7_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem rank_w17_7045_row7_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem rank_w17_7045_row7_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
private theorem rank_w17_7045_row7 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row7_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row7_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row7_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row7_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row7_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row7_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row7_6]
  exact rank_w17_7045_row7_7
private def cML_ug_w17_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_ug_w17_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091, 5164, 5237, 5311, 5385, 5460, 5535, 5611, 5687, 5764, 5841, 5919, 5997, 6076, 6155, 6235, 6315, 6396, 6477, 6559, 6641]
private theorem cMF_ug_w17_7045_row7 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_ug_w17_7045_row7 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_ug_w17_7045_row7 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_ug_w17_7045_row7 := by decide +kernel
private theorem rl_ug_w17_7045_row7 : buildRInf 10 6715 200 1 = rIL_ug_w17_7045_row7 := by decide +kernel
private theorem ug_w17_7045_row7_0 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 796 0 0 = (824509, 10569915) := by decide +kernel
private theorem ug_w17_7045_row7_1 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 770 824509 10569915 = (5929713, 88907271) := by decide +kernel
private theorem ug_w17_7045_row7_2 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 744 5929713 88907271 = (18964829, 325951179) := by decide +kernel
private theorem ug_w17_7045_row7_3 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 718 18964829 325951179 = (43160179, 837148303) := by decide +kernel
private theorem ug_w17_7045_row7_4 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 692 43160179 837148303 = (81327191, 1758381899) := by decide +kernel
private theorem ug_w17_7045_row7_5 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 666 81327191 1758381899 = (135858398, 3241901759) := by decide +kernel
private theorem ug_w17_7045_row7_6 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 640 135858398 3241901759 = (202621792, 5443530707) := by decide +kernel
private theorem ug_w17_7045_row7_7 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 614 202621792 5443530707 = (267457226, 8493618864) := by decide +kernel
private theorem ug_w17_7045_row7_8 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 588 267457226 8493618864 = (329077746, 12505192629) := by decide +kernel
private theorem ug_w17_7045_row7_9 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 562 329077746 12505192629 = (386862304, 17518194421) := by decide +kernel
private theorem ug_w17_7045_row7_10 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 536 386862304 17518194421 = (440386913, 23455746889) := by decide +kernel
private theorem ug_w17_7045_row7_11 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 510 440386913 23455746889 = (489426045, 30150456875) := by decide +kernel
private theorem ug_w17_7045_row7_12 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 484 489426045 30150456875 = (533926332, 37379653486) := by decide +kernel
private theorem ug_w17_7045_row7_13 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 458 533926332 37379653486 = (573887279, 44907398061) := by decide +kernel
private theorem ug_w17_7045_row7_14 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 432 573887279 44907398061 = (609308886, 52497644920) := by decide +kernel
private theorem ug_w17_7045_row7_15 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 406 609308886 52497644920 = (640191153, 59914348383) := by decide +kernel
private theorem ug_w17_7045_row7_16 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 380 640191153 59914348383 = (666534080, 66921462770) := by decide +kernel
private theorem ug_w17_7045_row7_17 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 354 666534080 66921462770 = (688337667, 73282942401) := by decide +kernel
private theorem ug_w17_7045_row7_18 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 328 688337667 73282942401 = (705601995, 78762768488) := by decide +kernel
private theorem ug_w17_7045_row7_19 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 302 705601995 78762768488 = (718383502, 83145063057) := by decide +kernel
private theorem ug_w17_7045_row7_20 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 276 718383502 83145063057 = (727007793, 86321086926) := by decide +kernel
private theorem ug_w17_7045_row7_21 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 250 727007793 86321086926 = (732054861, 88309945441) := by decide +kernel
private theorem ug_w17_7045_row7_22 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 224 732054861 88309945441 = (734333202, 89269463295) := by decide +kernel
private theorem ug_w17_7045_row7_23 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 198 734333202 89269463295 = (734879800, 89515599524) := by decide +kernel
private theorem ug_w17_7045_row7_24 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 172 734879800 89515599524 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7_25 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 146 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7_26 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 120 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7_27 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 94 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7_28 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 68 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7_29 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 42 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7_30 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 26 16 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7_31 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w17_7045_row7 rIL_ug_w17_7045_row7 6715 16 0 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w17_7045_row7 : pluckerUGFast 498 162 162 78 660 10 = (734889306, 89520174648) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_row7 root_ug_w17_7045_row7 cm_ug_w17_7045_row7 rl_ug_w17_7045_row7
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row7_30]
  exact ug_w17_7045_row7_31
private theorem w17_7045_row7 : rowCheck 2751 2900 1 ⟨366,498,162,162,78,10,28190⟩ = true :=
  rowCheck_of_vals stats_w17_7045_row7 rank_w17_7045_row7 ug_w17_7045_row7 (by decide +kernel)

private theorem stats_w17_7045_row8 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w17_7045_row8_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem rank_w17_7045_row8_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem rank_w17_7045_row8_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem rank_w17_7045_row8_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem rank_w17_7045_row8_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem rank_w17_7045_row8_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem rank_w17_7045_row8_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem rank_w17_7045_row8_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
private theorem rank_w17_7045_row8 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row8_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row8_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row8_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row8_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row8_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row8_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row8_6]
  exact rank_w17_7045_row8_7
private def cML_ug_w17_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_ug_w17_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671]
private theorem cMF_ug_w17_7045_row8 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_ug_w17_7045_row8 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_ug_w17_7045_row8 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_ug_w17_7045_row8 := by decide +kernel
private theorem rl_ug_w17_7045_row8 : buildRInf 9 6715 200 1 = rIL_ug_w17_7045_row8 := by decide +kernel
private theorem ug_w17_7045_row8_0 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 796 0 0 = (826238, 9765832) := by decide +kernel
private theorem ug_w17_7045_row8_1 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 770 826238 9765832 = (5942466, 83155713) := by decide +kernel
private theorem ug_w17_7045_row8_2 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 744 5942466 83155713 = (19006689, 307661661) := by decide +kernel
private theorem ug_w17_7045_row8_3 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 718 19006689 307661661 = (43258017, 795778305) := by decide +kernel
private theorem ug_w17_7045_row8_4 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 692 43258017 795778305 = (81516666, 1680931922) := by decide +kernel
private theorem ug_w17_7045_row8_5 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 666 81516666 1680931922 = (136183957, 3113410383) := by decide +kernel
private theorem ug_w17_7045_row8_6 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 640 136183957 3113410383 = (203136670, 5248139448) := by decide +kernel
private theorem ug_w17_7045_row8_7 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 614 203136670 5248139448 = (268223445, 8216972164) := by decide +kernel
private theorem ug_w17_7045_row8_8 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 588 268223445 8216972164 = (330163109, 12136399334) := by decide +kernel
private theorem ug_w17_7045_row8_9 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 562 330163109 12136399334 = (388319792, 17057285446) := by decide +kernel
private theorem ug_w17_7045_row8_10 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 536 388319792 17057285446 = (442245029, 22914466057) := by decide +kernel
private theorem ug_w17_7045_row8_11 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 510 442245029 22914466057 = (491697543, 29546926463) := by decide +kernel
private theorem ug_w17_7045_row8_12 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 484 491697543 29546926463 = (536612010, 36735234564) := by decide +kernel
private theorem ug_w17_7045_row8_13 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 458 536612010 36735234564 = (576987137, 44243627989) := by decide +kernel
private theorem ug_w17_7045_row8_14 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 432 576987137 44243627989 = (612822924, 51836061058) := by decide +kernel
private theorem ug_w17_7045_row8_15 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 406 612822924 51836061058 = (644119371, 59276488091) := by decide +kernel
private theorem ug_w17_7045_row8_16 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 380 644119371 59276488091 = (670876478, 66328863408) := by decide +kernel
private theorem ug_w17_7045_row8_17 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 354 670876478 66328863408 = (693094245, 72757141329) := by decide +kernel
private theorem ug_w17_7045_row8_18 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 328 693094245 72757141329 = (710772711, 78325289044) := by decide +kernel
private theorem ug_w17_7045_row8_19 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 302 710772711 78325289044 = (723960624, 82814576247) := by decide +kernel
private theorem ug_w17_7045_row8_20 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 276 723960624 82814576247 = (732959380, 86106066851) := by decide +kernel
private theorem ug_w17_7045_row8_21 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 250 732959380 86106066851 = (738322608, 88205632103) := by decide +kernel
private theorem ug_w17_7045_row8_22 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 224 738322608 88205632103 = (740832440, 89255621315) := by decide +kernel
private theorem ug_w17_7045_row8_23 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 198 740832440 89255621315 = (741499496, 89554023538) := by decide +kernel
private theorem ug_w17_7045_row8_24 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 172 741499496 89554023538 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8_25 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 146 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8_26 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 120 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8_27 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 94 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8_28 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 68 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8_29 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 42 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8_30 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 26 16 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8_31 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w17_7045_row8 rIL_ug_w17_7045_row8 6715 16 0 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w17_7045_row8 : pluckerUGFast 498 162 162 78 660 9 = (741520240, 89563929811) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_row8 root_ug_w17_7045_row8 cm_ug_w17_7045_row8 rl_ug_w17_7045_row8
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row8_30]
  exact ug_w17_7045_row8_31
private theorem w17_7045_row8 : rowCheck 2751 2900 1 ⟨366,498,162,162,78,9,9133⟩ = true :=
  rowCheck_of_vals stats_w17_7045_row8 rank_w17_7045_row8 ug_w17_7045_row8 (by decide +kernel)

private theorem stats_w17_7045_row9 : triStatsFast 432 143 143 69 = (1897875, 475488125, 175909405) := by decide +kernel
private theorem rank_w17_7045_row9_0 : triRankChunk 318 143 143 69 70 363 0 = 1394469 := by decide +kernel
private theorem rank_w17_7045_row9_1 : triRankChunk 318 143 143 69 70 293 1394469 = 10427930 := by decide +kernel
private theorem rank_w17_7045_row9_2 : triRankChunk 318 143 143 69 70 223 10427930 = 35338726 := by decide +kernel
private theorem rank_w17_7045_row9_3 : triRankChunk 318 143 143 69 70 153 35338726 = 83380640 := by decide +kernel
private theorem rank_w17_7045_row9_4 : triRankChunk 318 143 143 69 70 83 83380640 = 148734535 := by decide +kernel
private theorem rank_w17_7045_row9_5 : triRankChunk 318 143 143 69 70 13 148734535 = 173791170 := by decide +kernel
private theorem rank_w17_7045_row9_6 : triRankChunk 318 143 143 69 13 0 173791170 = 173931765 := by decide +kernel
private theorem rank_w17_7045_row9 : triRankFastB 318 432 143 143 69 = 173931765 := by
  apply triRankFastB_of_chunk
  rw [show 432 + 1 = 70 + 363 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row9_0]
  rw [show 363 = 70 + 293 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row9_1]
  rw [show 293 = 70 + 223 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row9_2]
  rw [show 223 = 70 + 153 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row9_3]
  rw [show 153 = 70 + 83 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row9_4]
  rw [show 83 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_row9_5]
  exact rank_w17_7045_row9_6
private def cML_ug_w17_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2555, 2625, 2695, 2765, 2835, 2904, 2972, 3039, 3105, 3170, 3234, 3297, 3359, 3420, 3480, 3539, 3597, 3654, 3710, 3765, 3819, 3872, 3924, 3975, 4025, 4074, 4122, 4169, 4215, 4260, 4304, 4347, 4389, 4430, 4470, 4509, 4547, 4584, 4620, 4655, 4689, 4722, 4754, 4785, 4815, 4844, 4872, 4899, 4925, 4950, 4974, 4997, 5019, 5040, 5060, 5079, 5097, 5114, 5130, 5145, 5159, 5172, 5184, 5195, 5205, 5214, 5222, 5229, 5235, 5240, 5244, 5247, 5249]
private def rIL_ug_w17_7045_row9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812, 4882, 4952, 5023, 5094, 5166, 5238]
private theorem cMF_ug_w17_7045_row9 : cFastB 143 143 69 575 143 143 = 5250 := by decide +kernel
private theorem root_ug_w17_7045_row9 : Nat.sqrt 5250 = 72 := by decide +kernel
private theorem cm_ug_w17_7045_row9 : buildCMid 143 143 69 575 (nmin (432 + 1) 143) 0 = cML_ug_w17_7045_row9 := by decide +kernel
private theorem rl_ug_w17_7045_row9 : buildRInf 3 5250 200 1 = rIL_ug_w17_7045_row9 := by decide +kernel
private theorem ug_w17_7045_row9_0 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 692 0 0 = (722498, 4205284) := by decide +kernel
private theorem ug_w17_7045_row9_1 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 666 722498 4205284 = (5177286, 41402697) := by decide +kernel
private theorem ug_w17_7045_row9_2 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 640 5177286 41402697 = (16495089, 168172467) := by decide +kernel
private theorem ug_w17_7045_row9_3 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 614 16495089 168172467 = (37387737, 464041023) := by decide +kernel
private theorem ug_w17_7045_row9_4 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 588 37387737 464041023 = (70148166, 1027410086) := by decide +kernel
private theorem ug_w17_7045_row9_5 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 562 70148166 1027410086 = (114745427, 1970090443) := by decide +kernel
private theorem ug_w17_7045_row9_6 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 536 114745427 1970090443 = (159826733, 3399276027) := by decide +kernel
private theorem ug_w17_7045_row9_7 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 510 159826733 3399276027 = (202787743, 5413359390) := by decide +kernel
private theorem ug_w17_7045_row9_8 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 484 202787743 5413359390 = (243042792, 8082120102) := by decide +kernel
private theorem ug_w17_7045_row9_9 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 458 243042792 8082120102 = (280101034, 11395345981) := by decide +kernel
private theorem ug_w17_7045_row9_10 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 432 280101034 11395345981 = (313689242, 15246650203) := by decide +kernel
private theorem ug_w17_7045_row9_11 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 406 313689242 15246650203 = (343731488, 19468876770) := by decide +kernel
private theorem ug_w17_7045_row9_12 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 380 343731488 19468876770 = (370224734, 23878062629) := by decide +kernel
private theorem ug_w17_7045_row9_13 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 354 370224734 23878062629 = (393168980, 28289659780) := by decide +kernel
private theorem ug_w17_7045_row9_14 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 328 393168980 28289659780 = (412564226, 32519120223) := by decide +kernel
private theorem ug_w17_7045_row9_15 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 302 412564226 32519120223 = (428410472, 36381895958) := by decide +kernel
private theorem ug_w17_7045_row9_16 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 276 428410472 36381895958 = (440709173, 39693852205) := by decide +kernel
private theorem ug_w17_7045_row9_17 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 250 440709173 39693852205 = (449534509, 42293514300) := by decide +kernel
private theorem ug_w17_7045_row9_18 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 224 449534509 42293514300 = (455175209, 44097284256) := by decide +kernel
private theorem ug_w17_7045_row9_19 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 198 455175209 44097284256 = (458149765, 45124948184) := by decide +kernel
private theorem ug_w17_7045_row9_20 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 172 458149765 45124948184 = (459205157, 45518339611) := by decide +kernel
private theorem ug_w17_7045_row9_21 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 146 459205157 45518339611 = (459315509, 45562571649) := by decide +kernel
private theorem ug_w17_7045_row9_22 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 120 459315509 45562571649 = (459315509, 45562571649) := by decide +kernel
private theorem ug_w17_7045_row9_23 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 94 459315509 45562571649 = (459315509, 45562571649) := by decide +kernel
private theorem ug_w17_7045_row9_24 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 68 459315509 45562571649 = (459315509, 45562571649) := by decide +kernel
private theorem ug_w17_7045_row9_25 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 42 459315509 45562571649 = (459315509, 45562571649) := by decide +kernel
private theorem ug_w17_7045_row9_26 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 26 16 459315509 45562571649 = (459315509, 45562571649) := by decide +kernel
private theorem ug_w17_7045_row9_27 : pluckerChunk 432 143 143 69 575 3 72 cML_ug_w17_7045_row9 rIL_ug_w17_7045_row9 5250 16 0 459315509 45562571649 = (459315509, 45562571649) := by decide +kernel
private theorem ug_w17_7045_row9 : pluckerUGFast 432 143 143 69 575 3 = (459315509, 45562571649) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_row9 root_ug_w17_7045_row9 cm_ug_w17_7045_row9 rl_ug_w17_7045_row9
  rw [show 143 + 575 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_0]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_1]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_2]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_3]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_4]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_5]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_6]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_7]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_8]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_9]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_10]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_11]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_12]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_13]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_14]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_15]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_16]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_17]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_18]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_19]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_20]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_21]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_22]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_23]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_24]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_25]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row9_26]
  exact ug_w17_7045_row9_27
private theorem w17_7045_row9 : rowCheck 2751 2900 1 ⟨318,432,143,143,69,3,1958⟩ = true :=
  rowCheck_of_vals stats_w17_7045_row9 rank_w17_7045_row9 ug_w17_7045_row9 (by decide +kernel)

private theorem stats_w17_7045_row10 : triStatsFast 68 21 21 9 = (7605, 297050, 101530) := by decide +kernel
private theorem rank_w17_7045_row10_0 : triRankChunk 50 21 21 9 69 0 0 = 112531 := by decide +kernel
private theorem rank_w17_7045_row10 : triRankFastB 50 68 21 21 9 = 112531 := by
  apply triRankFastB_of_chunk
  exact rank_w17_7045_row10_0
private def cML_ug_w17_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_ug_w17_7045_row10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_ug_w17_7045_row10 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem root_ug_w17_7045_row10 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_ug_w17_7045_row10 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_ug_w17_7045_row10 := by decide +kernel
private theorem rl_ug_w17_7045_row10 : buildRInf 2 130 200 1 = rIL_ug_w17_7045_row10 := by decide +kernel
private theorem ug_w17_7045_row10_0 : pluckerChunk 68 21 21 9 89 2 11 cML_ug_w17_7045_row10 rIL_ug_w17_7045_row10 130 26 84 0 0 = (87880, 458880) := by decide +kernel
private theorem ug_w17_7045_row10_1 : pluckerChunk 68 21 21 9 89 2 11 cML_ug_w17_7045_row10 rIL_ug_w17_7045_row10 130 26 58 87880 458880 = (217709, 2886688) := by decide +kernel
private theorem ug_w17_7045_row10_2 : pluckerChunk 68 21 21 9 89 2 11 cML_ug_w17_7045_row10 rIL_ug_w17_7045_row10 130 26 32 217709 2886688 = (261081, 4698721) := by decide +kernel
private theorem ug_w17_7045_row10_3 : pluckerChunk 68 21 21 9 89 2 11 cML_ug_w17_7045_row10 rIL_ug_w17_7045_row10 130 26 6 261081 4698721 = (261602, 4730698) := by decide +kernel
private theorem ug_w17_7045_row10_4 : pluckerChunk 68 21 21 9 89 2 11 cML_ug_w17_7045_row10 rIL_ug_w17_7045_row10 130 6 0 261602 4730698 = (261602, 4730698) := by decide +kernel
private theorem ug_w17_7045_row10 : pluckerUGFast 68 21 21 9 89 2 = (261602, 4730698) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_row10 root_ug_w17_7045_row10 cm_ug_w17_7045_row10 rl_ug_w17_7045_row10
  rw [show 21 + 89 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row10_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row10_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row10_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_row10_3]
  exact ug_w17_7045_row10_4
private theorem w17_7045_row10 : rowCheck 2751 2900 2 ⟨50,68,21,21,9,2,102⟩ = true :=
  rowCheck_of_vals stats_w17_7045_row10 rank_w17_7045_row10 ug_w17_7045_row10 (by decide +kernel)

private theorem stats_w17_7045_stage0 : triStatsFast 205 66 66 29 = (197220, 23357935, 8367825) := by decide +kernel
private theorem rank_w17_7045_stage0_0 : triRankChunk 151 66 66 29 70 136 0 = 582101 := by decide +kernel
private theorem rank_w17_7045_stage0_1 : triRankChunk 151 66 66 29 70 66 582101 = 4714620 := by decide +kernel
private theorem rank_w17_7045_stage0_2 : triRankChunk 151 66 66 29 66 0 4714620 = 8663105 := by decide +kernel
private theorem rank_w17_7045_stage0 : triRankFastB 151 205 66 66 29 = 8663105 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage0_0]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage0_1]
  exact rank_w17_7045_stage0_2
private def cML_ug_w17_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_ug_w17_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w17_7045_stage0 : cFastB 66 66 29 271 66 66 = 1140 := by decide +kernel
private theorem root_ug_w17_7045_stage0 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem cm_ug_w17_7045_stage0 : buildCMid 66 66 29 271 (nmin (205 + 1) 66) 0 = cML_ug_w17_7045_stage0 := by decide +kernel
private theorem rl_ug_w17_7045_stage0 : buildRInf 48 1140 200 1 = rIL_ug_w17_7045_stage0 := by decide +kernel
private theorem ug_w17_7045_stage0_0 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 311 0 0 = (252210, 12820590) := by decide +kernel
private theorem ug_w17_7045_stage0_1 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 285 252210 12820590 = (1708470, 90638583) := by decide +kernel
private theorem ug_w17_7045_stage0_2 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 259 1708470 90638583 = (4782075, 271871104) := by decide +kernel
private theorem ug_w17_7045_stage0_3 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 233 4782075 271871104 = (7508461, 492723190) := by decide +kernel
private theorem ug_w17_7045_stage0_4 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 207 7508461 492723190 = (9464207, 701989988) := by decide +kernel
private theorem ug_w17_7045_stage0_5 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 181 9464207 701989988 = (10649313, 859598092) := by decide +kernel
private theorem ug_w17_7045_stage0_6 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 155 10649313 859598092 = (11088193, 929325988) := by decide +kernel
private theorem ug_w17_7045_stage0_7 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 129 11088193 929325988 = (11112343, 933774942) := by decide +kernel
private theorem ug_w17_7045_stage0_8 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 103 11112343 933774942 = (11112343, 933774942) := by decide +kernel
private theorem ug_w17_7045_stage0_9 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 77 11112343 933774942 = (11112343, 933774942) := by decide +kernel
private theorem ug_w17_7045_stage0_10 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 51 11112343 933774942 = (11112343, 933774942) := by decide +kernel
private theorem ug_w17_7045_stage0_11 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 26 25 11112343 933774942 = (11112343, 933774942) := by decide +kernel
private theorem ug_w17_7045_stage0_12 : pluckerChunk 205 66 66 29 271 48 33 cML_ug_w17_7045_stage0 rIL_ug_w17_7045_stage0 1140 25 0 11112343 933774942 = (11112343, 933774942) := by decide +kernel
private theorem ug_w17_7045_stage0 : pluckerUGFast 205 66 66 29 271 48 = (11112343, 933774942) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage0 root_ug_w17_7045_stage0 cm_ug_w17_7045_stage0 rl_ug_w17_7045_stage0
  rw [show 66 + 271 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_0]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_1]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_2]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_3]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_4]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_5]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_6]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_7]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_8]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_9]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_10]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage0_11]
  exact ug_w17_7045_stage0_12
private def cML_other_w17_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_other_w17_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125]
private theorem cMF_other_w17_7045_stage0 : cFastB 66 66 29 271 66 66 = 1140 := by decide +kernel
private theorem root_other_w17_7045_stage0 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem cm_other_w17_7045_stage0 : buildCMid 66 66 29 271 (nmin (205 + 1) 66) 0 = cML_other_w17_7045_stage0 := by decide +kernel
private theorem rl_other_w17_7045_stage0 : buildRInf 9 1140 200 1 = rIL_other_w17_7045_stage0 := by decide +kernel
private theorem other_w17_7045_stage0_0 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 311 0 0 = (319641, 3781014) := by decide +kernel
private theorem other_w17_7045_stage0_1 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 285 319641 3781014 = (2205837, 30956298) := by decide +kernel
private theorem other_w17_7045_stage0_2 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 259 2205837 30956298 = (6340600, 109189738) := by decide +kernel
private theorem other_w17_7045_stage0_3 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 233 6340600 109189738 = (10386559, 256058295) := by decide +kernel
private theorem other_w17_7045_stage0_4 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 207 10386559 256058295 = (13687874, 458057472) := by decide +kernel
private theorem other_w17_7045_stage0_5 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 181 13687874 458057472 = (16218584, 678366262) := by decide +kernel
private theorem other_w17_7045_stage0_6 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 155 16218584 678366262 = (17978654, 876914612) := by decide +kernel
private theorem other_w17_7045_stage0_7 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 129 17978654 876914612 = (18969379, 1013823009) := by decide +kernel
private theorem other_w17_7045_stage0_8 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 103 18969379 1013823009 = (19289790, 1066008550) := by decide +kernel
private theorem other_w17_7045_stage0_9 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 77 19289790 1066008550 = (19306709, 1069162606) := by decide +kernel
private theorem other_w17_7045_stage0_10 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 51 19306709 1069162606 = (19306709, 1069162606) := by decide +kernel
private theorem other_w17_7045_stage0_11 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 26 25 19306709 1069162606 = (19306709, 1069162606) := by decide +kernel
private theorem other_w17_7045_stage0_12 : pluckerChunk 205 66 66 29 271 9 33 cML_other_w17_7045_stage0 rIL_other_w17_7045_stage0 1140 25 0 19306709 1069162606 = (19306709, 1069162606) := by decide +kernel
private theorem other_w17_7045_stage0 : pluckerUGFast 205 66 66 29 271 9 = (19306709, 1069162606) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage0 root_other_w17_7045_stage0 cm_other_w17_7045_stage0 rl_other_w17_7045_stage0
  rw [show 66 + 271 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_0]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_1]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_2]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_3]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_4]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_5]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_6]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_7]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_8]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_9]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_10]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage0_11]
  exact other_w17_7045_stage0_12
theorem w17_7045_stage0 : skewCheck 2751 2900 25000 9 ⟨151,205,66,66,29,48,146⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage0 rank_w17_7045_stage0 other_w17_7045_stage0 ug_w17_7045_stage0 (by decide +kernel)

private theorem stats_w17_7045_stage1 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem rank_w17_7045_stage1_0 : triRankChunk 135 58 58 26 70 115 0 = 487084 := by decide +kernel
private theorem rank_w17_7045_stage1_1 : triRankChunk 135 58 58 26 70 45 487084 = 3942459 := by decide +kernel
private theorem rank_w17_7045_stage1_2 : triRankChunk 135 58 58 26 45 0 3942459 = 5453679 := by decide +kernel
private theorem rank_w17_7045_stage1 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage1_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage1_1]
  exact rank_w17_7045_stage1_2
private def cML_ug_w17_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_ug_w17_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w17_7045_stage1 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_ug_w17_7045_stage1 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_ug_w17_7045_stage1 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_ug_w17_7045_stage1 := by decide +kernel
private theorem rl_ug_w17_7045_stage1 : buildRInf 34 891 200 1 = rIL_ug_w17_7045_stage1 := by decide +kernel
private theorem ug_w17_7045_stage1_0 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 274 0 0 = (240107, 8844093) := by decide +kernel
private theorem ug_w17_7045_stage1_1 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 248 240107 8844093 = (1619199, 63241143) := by decide +kernel
private theorem ug_w17_7045_stage1_2 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 222 1619199 63241143 = (4048768, 181793276) := by decide +kernel
private theorem ug_w17_7045_stage1_3 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 196 4048768 181793276 = (5947821, 322049197) := by decide +kernel
private theorem ug_w17_7045_stage1_4 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 170 5947821 322049197 = (7244558, 451434362) := by decide +kernel
private theorem ug_w17_7045_stage1_5 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 144 7244558 451434362 = (7939060, 538636595) := by decide +kernel
private theorem ug_w17_7045_stage1_6 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 118 7939060 538636595 = (8096620, 562322284) := by decide +kernel
private theorem ug_w17_7045_stage1_7 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 92 8096620 562322284 = (8096742, 562344171) := by decide +kernel
private theorem ug_w17_7045_stage1_8 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 66 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w17_7045_stage1_9 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 40 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w17_7045_stage1_10 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 26 14 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w17_7045_stage1_11 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w17_7045_stage1 rIL_ug_w17_7045_stage1 891 14 0 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w17_7045_stage1 : pluckerUGFast 184 58 58 26 242 34 = (8096742, 562344171) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage1 root_ug_w17_7045_stage1 cm_ug_w17_7045_stage1 rl_ug_w17_7045_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage1_10]
  exact ug_w17_7045_stage1_11
private def cML_other_w17_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_other_w17_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858]
private theorem cMF_other_w17_7045_stage1 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_other_w17_7045_stage1 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_other_w17_7045_stage1 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_other_w17_7045_stage1 := by decide +kernel
private theorem rl_other_w17_7045_stage1 : buildRInf 11 891 200 1 = rIL_other_w17_7045_stage1 := by decide +kernel
private theorem other_w17_7045_stage1_0 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 274 0 0 = (279874, 3870964) := by decide +kernel
private theorem other_w17_7045_stage1_1 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 248 279874 3870964 = (1912518, 30683769) := by decide +kernel
private theorem other_w17_7045_stage1_2 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 222 1912518 30683769 = (4898398, 103027407) := by decide +kernel
private theorem other_w17_7045_stage1_3 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 196 4898398 103027407 = (7411808, 221547643) := by decide +kernel
private theorem other_w17_7045_stage1_4 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 170 7411808 221547643 = (9323575, 361114356) := by decide +kernel
private theorem other_w17_7045_stage1_5 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 144 9323575 361114356 = (10633026, 490471441) := by decide +kernel
private theorem other_w17_7045_stage1_6 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 118 10633026 490471441 = (11340571, 578352641) := by decide +kernel
private theorem other_w17_7045_stage1_7 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 92 11340571 578352641 = (11526119, 605914298) := by decide +kernel
private theorem other_w17_7045_stage1_8 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 66 11526119 605914298 = (11528811, 606379345) := by decide +kernel
private theorem other_w17_7045_stage1_9 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 40 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem other_w17_7045_stage1_10 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 26 14 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem other_w17_7045_stage1_11 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w17_7045_stage1 rIL_other_w17_7045_stage1 891 14 0 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem other_w17_7045_stage1 : pluckerUGFast 184 58 58 26 242 11 = (11528811, 606379345) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage1 root_other_w17_7045_stage1 cm_other_w17_7045_stage1 rl_other_w17_7045_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage1_10]
  exact other_w17_7045_stage1_11
theorem w17_7045_stage1 : skewCheck 2751 2900 25000 11 ⟨135,184,58,58,26,34,138⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage1 rank_w17_7045_stage1 other_w17_7045_stage1 ug_w17_7045_stage1 (by decide +kernel)

private theorem stats_w17_7045_stage2 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem rank_w17_7045_stage2_0 : triRankChunk 134 57 57 26 70 114 0 = 463879 := by decide +kernel
private theorem rank_w17_7045_stage2_1 : triRankChunk 134 57 57 26 70 44 463879 = 3811140 := by decide +kernel
private theorem rank_w17_7045_stage2_2 : triRankChunk 134 57 57 26 44 0 3811140 = 5229525 := by decide +kernel
private theorem rank_w17_7045_stage2 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage2_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage2_1]
  exact rank_w17_7045_stage2_2
private def cML_ug_w17_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w17_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem cMF_ug_w17_7045_stage2 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_ug_w17_7045_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w17_7045_stage2 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_ug_w17_7045_stage2 := by decide +kernel
private theorem rl_ug_w17_7045_stage2 : buildRInf 28 864 200 1 = rIL_ug_w17_7045_stage2 := by decide +kernel
private theorem ug_w17_7045_stage2_0 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 271 0 0 = (248752, 7669836) := by decide +kernel
private theorem ug_w17_7045_stage2_1 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 245 248752 7669836 = (1682964, 55628259) := by decide +kernel
private theorem ug_w17_7045_stage2_2 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 219 1682964 55628259 = (4160483, 163048890) := by decide +kernel
private theorem ug_w17_7045_stage2_3 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 193 4160483 163048890 = (6107129, 296708000) := by decide +kernel
private theorem ug_w17_7045_stage2_4 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 167 6107129 296708000 = (7469711, 425585086) := by decide +kernel
private theorem ug_w17_7045_stage2_5 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 141 7469711 425585086 = (8248229, 519308568) := by decide +kernel
private theorem ug_w17_7045_stage2_6 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 115 8248229 519308568 = (8475898, 552422597) := by decide +kernel
private theorem ug_w17_7045_stage2_7 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 89 8475898 552422597 = (8478730, 552907970) := by decide +kernel
private theorem ug_w17_7045_stage2_8 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 63 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w17_7045_stage2_9 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 37 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w17_7045_stage2_10 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 26 11 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w17_7045_stage2_11 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w17_7045_stage2 rIL_ug_w17_7045_stage2 864 11 0 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w17_7045_stage2 : pluckerUGFast 183 57 57 26 240 28 = (8478730, 552907970) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage2 root_ug_w17_7045_stage2 cm_ug_w17_7045_stage2 rl_ug_w17_7045_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage2_10]
  exact ug_w17_7045_stage2_11
private def cML_other_w17_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w17_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841]
private theorem cMF_other_w17_7045_stage2 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_other_w17_7045_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w17_7045_stage2 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_other_w17_7045_stage2 := by decide +kernel
private theorem rl_other_w17_7045_stage2 : buildRInf 14 864 200 1 = rIL_other_w17_7045_stage2 := by decide +kernel
private theorem other_w17_7045_stage2_0 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 271 0 0 = (272958, 4594302) := by decide +kernel
private theorem other_w17_7045_stage2_1 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 245 272958 4594302 = (1861506, 35453643) := by decide +kernel
private theorem other_w17_7045_stage2_2 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 219 1861506 35453643 = (4672311, 114931134) := by decide +kernel
private theorem other_w17_7045_stage2_3 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 193 4672311 114931134 = (6978756, 236079139) := by decide +kernel
private theorem other_w17_7045_stage2_4 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 167 6978756 236079139 = (8701152, 371154131) := by decide +kernel
private theorem other_w17_7045_stage2_5 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 141 8701152 371154131 = (9839484, 489786099) := by decide +kernel
private theorem other_w17_7045_stage2_6 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 115 9839484 489786099 = (10395537, 561845251) := by decide +kernel
private theorem other_w17_7045_stage2_7 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 89 10395537 561845251 = (10493596, 576895103) := by decide +kernel
private theorem other_w17_7045_stage2_8 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 63 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w17_7045_stage2_9 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 37 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w17_7045_stage2_10 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 26 11 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w17_7045_stage2_11 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w17_7045_stage2 rIL_other_w17_7045_stage2 864 11 0 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w17_7045_stage2 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage2 root_other_w17_7045_stage2 cm_other_w17_7045_stage2 rl_other_w17_7045_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage2_10]
  exact other_w17_7045_stage2_11
theorem w17_7045_stage2 : skewCheck 2751 2900 25000 14 ⟨134,183,57,57,26,28,138⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage2 rank_w17_7045_stage2 other_w17_7045_stage2 ug_w17_7045_stage2 (by decide +kernel)

private theorem stats_w17_7045_stage3 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w17_7045_stage3_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem rank_w17_7045_stage3_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem rank_w17_7045_stage3_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
private theorem rank_w17_7045_stage3 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage3_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage3_1]
  exact rank_w17_7045_stage3_2
private def cML_ug_w17_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w17_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874]
private theorem cMF_ug_w17_7045_stage3 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_ug_w17_7045_stage3 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w17_7045_stage3 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_ug_w17_7045_stage3 := by decide +kernel
private theorem rl_ug_w17_7045_stage3 : buildRInf 25 896 200 1 = rIL_ug_w17_7045_stage3 := by decide +kernel
private theorem ug_w17_7045_stage3_0 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 274 0 0 = (255668, 7115940) := by decide +kernel
private theorem ug_w17_7045_stage3_1 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 248 255668 7115940 = (1733976, 52108179) := by decide +kernel
private theorem ug_w17_7045_stage3_2 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 222 1733976 52108179 = (4383486, 157102349) := by decide +kernel
private theorem ug_w17_7045_stage3_3 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 196 4383486 157102349 = (6508050, 294406503) := by decide +kernel
private theorem ug_w17_7045_stage3_4 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 170 6508050 294406503 = (8026918, 431951313) := by decide +kernel
private theorem ug_w17_7045_stage3_5 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 144 8026918 431951313 = (8940090, 538240581) := by decide +kernel
private theorem ug_w17_7045_stage3_6 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 118 8940090 538240581 = (9265056, 584295923) := by decide +kernel
private theorem ug_w17_7045_stage3_7 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 92 9265056 584295923 = (9278649, 586556760) := by decide +kernel
private theorem ug_w17_7045_stage3_8 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 66 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w17_7045_stage3_9 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 40 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w17_7045_stage3_10 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 26 14 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w17_7045_stage3_11 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w17_7045_stage3 rIL_ug_w17_7045_stage3 896 14 0 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w17_7045_stage3 : pluckerUGFast 184 58 58 27 242 25 = (9278649, 586556760) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage3 root_ug_w17_7045_stage3 cm_ug_w17_7045_stage3 rl_ug_w17_7045_stage3
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage3_10]
  exact ug_w17_7045_stage3_11
private def cML_other_w17_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w17_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874]
private theorem cMF_other_w17_7045_stage3 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_other_w17_7045_stage3 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w17_7045_stage3 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_other_w17_7045_stage3 := by decide +kernel
private theorem rl_other_w17_7045_stage3 : buildRInf 19 896 200 1 = rIL_other_w17_7045_stage3 := by decide +kernel
private theorem other_w17_7045_stage3_0 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 274 0 0 = (266042, 5808228) := by decide +kernel
private theorem other_w17_7045_stage3_1 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 248 266042 5808228 = (1810494, 43538433) := by decide +kernel
private theorem other_w17_7045_stage3_2 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 222 1810494 43538433 = (4604983, 136454665) := by decide +kernel
private theorem other_w17_7045_stage3_3 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 196 4604983 136454665 = (6884845, 268496445) := by decide +kernel
private theorem other_w17_7045_stage3_4 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 170 6884845 268496445 = (8559011, 408854377) := by decide +kernel
private theorem other_w17_7045_stage3_5 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 144 8559011 408854377 = (9627481, 526032269) := by decide +kernel
private theorem other_w17_7045_stage3_6 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 118 9627481 526032269 = (10095475, 589255634) := by decide +kernel
private theorem other_w17_7045_stage3_7 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 92 10095475 589255634 = (10147334, 597499606) := by decide +kernel
private theorem other_w17_7045_stage3_8 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 66 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w17_7045_stage3_9 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 40 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w17_7045_stage3_10 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 26 14 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w17_7045_stage3_11 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w17_7045_stage3 rIL_other_w17_7045_stage3 896 14 0 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w17_7045_stage3 : pluckerUGFast 184 58 58 27 242 19 = (10147334, 597499606) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage3 root_other_w17_7045_stage3 cm_other_w17_7045_stage3 rl_other_w17_7045_stage3
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage3_10]
  exact other_w17_7045_stage3_11
theorem w17_7045_stage3 : skewCheck 2751 2900 25000 19 ⟨135,184,58,58,27,25,154⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage3 rank_w17_7045_stage3 other_w17_7045_stage3 ug_w17_7045_stage3 (by decide +kernel)

private theorem stats_w17_7045_stage4 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w17_7045_stage4_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem rank_w17_7045_stage4_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem rank_w17_7045_stage4_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
private theorem rank_w17_7045_stage4 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage4_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage4_1]
  exact rank_w17_7045_stage4_2
private def cML_ug_w17_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w17_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841]
private theorem cMF_ug_w17_7045_stage4 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_ug_w17_7045_stage4 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w17_7045_stage4 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_ug_w17_7045_stage4 := by decide +kernel
private theorem rl_ug_w17_7045_stage4 : buildRInf 22 864 200 1 = rIL_ug_w17_7045_stage4 := by decide +kernel
private theorem ug_w17_7045_stage4_0 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 272 0 0 = (260855, 6477645) := by decide +kernel
private theorem ug_w17_7045_stage4_1 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 246 260855 6477645 = (1772235, 47938083) := by decide +kernel
private theorem ug_w17_7045_stage4_2 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 220 1772235 47938083 = (4408937, 145878740) := by decide +kernel
private theorem ug_w17_7045_stage4_3 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 194 4408937 145878740 = (6519955, 277457902) := by decide +kernel
private theorem ug_w17_7045_stage4_4 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 168 6519955 277457902 = (8046909, 412218320) := by decide +kernel
private theorem ug_w17_7045_stage4_5 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 142 8046909 412218320 = (8989799, 519788666) := by decide +kernel
private theorem ug_w17_7045_stage4_6 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 116 8989799 519788666 = (9358625, 571216429) := by decide +kernel
private theorem ug_w17_7045_stage4_7 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 90 9358625 571216429 = (9382748, 575160309) := by decide +kernel
private theorem ug_w17_7045_stage4_8 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 64 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w17_7045_stage4_9 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 38 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w17_7045_stage4_10 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 26 12 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w17_7045_stage4_11 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w17_7045_stage4 rIL_ug_w17_7045_stage4 864 12 0 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w17_7045_stage4 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage4 root_ug_w17_7045_stage4 cm_ug_w17_7045_stage4 rl_ug_w17_7045_stage4
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage4_10]
  exact ug_w17_7045_stage4_11
private def cML_other_w17_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w17_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_other_w17_7045_stage4 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_other_w17_7045_stage4 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w17_7045_stage4 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_other_w17_7045_stage4 := by decide +kernel
private theorem rl_other_w17_7045_stage4 : buildRInf 21 864 200 1 = rIL_other_w17_7045_stage4 := by decide +kernel
private theorem other_w17_7045_stage4_0 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem other_w17_7045_stage4_1 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem other_w17_7045_stage4_2 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem other_w17_7045_stage4_3 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem other_w17_7045_stage4_4 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem other_w17_7045_stage4_5 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem other_w17_7045_stage4_6 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem other_w17_7045_stage4_7 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem other_w17_7045_stage4_8 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w17_7045_stage4_9 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w17_7045_stage4_10 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w17_7045_stage4_11 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w17_7045_stage4 rIL_other_w17_7045_stage4 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w17_7045_stage4 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage4 root_other_w17_7045_stage4 cm_other_w17_7045_stage4 rl_other_w17_7045_stage4
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage4_10]
  exact other_w17_7045_stage4_11
theorem w17_7045_stage4 : skewCheck 2751 2900 25000 21 ⟨135,184,57,57,26,22,153⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage4 rank_w17_7045_stage4 other_w17_7045_stage4 ug_w17_7045_stage4 (by decide +kernel)

private theorem stats_w17_7045_stage5 : triStatsFast 176 53 53 20 = (107457, 10832570, 3595508) := by decide +kernel
private theorem rank_w17_7045_stage5_0 : triRankChunk 129 53 53 20 70 107 0 = 391373 := by decide +kernel
private theorem rank_w17_7045_stage5_1 : triRankChunk 129 53 53 20 70 37 391373 = 3208436 := by decide +kernel
private theorem rank_w17_7045_stage5_2 : triRankChunk 129 53 53 20 37 0 3208436 = 4060731 := by decide +kernel
private theorem rank_w17_7045_stage5 : triRankFastB 129 176 53 53 20 = 4060731 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage5_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage5_1]
  exact rank_w17_7045_stage5_2
private def cML_ug_w17_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_ug_w17_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem cMF_ug_w17_7045_stage5 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem root_ug_w17_7045_stage5 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem cm_ug_w17_7045_stage5 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_ug_w17_7045_stage5 := by decide +kernel
private theorem rl_ug_w17_7045_stage5 : buildRInf 20 714 200 1 = rIL_ug_w17_7045_stage5 := by decide +kernel
private theorem ug_w17_7045_stage5_0 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 256 0 0 = (250481, 5719265) := by decide +kernel
private theorem ug_w17_7045_stage5_1 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 230 250481 5719265 = (1678381, 42230790) := by decide +kernel
private theorem ug_w17_7045_stage5_2 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 204 1678381 42230790 = (3751684, 122165462) := by decide +kernel
private theorem ug_w17_7045_stage5_3 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 178 3751684 122165462 = (5345926, 224837317) := by decide +kernel
private theorem ug_w17_7045_stage5_4 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 152 5345926 224837317 = (6457504, 325219560) := by decide +kernel
private theorem ug_w17_7045_stage5_5 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 126 6457504 325219560 = (7086418, 398213537) := by decide +kernel
private theorem ug_w17_7045_stage5_6 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 100 7086418 398213537 = (7261194, 422831004) := by decide +kernel
private theorem ug_w17_7045_stage5_7 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 74 7261194 422831004 = (7262695, 423080784) := by decide +kernel
private theorem ug_w17_7045_stage5_8 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 48 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem ug_w17_7045_stage5_9 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 26 22 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem ug_w17_7045_stage5_10 : pluckerChunk 176 53 53 20 229 20 26 cML_ug_w17_7045_stage5 rIL_ug_w17_7045_stage5 714 22 0 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem ug_w17_7045_stage5 : pluckerUGFast 176 53 53 20 229 20 = (7262695, 423080784) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage5 root_ug_w17_7045_stage5 cm_ug_w17_7045_stage5 rl_ug_w17_7045_stage5
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage5_9]
  exact ug_w17_7045_stage5_10
private def cML_other_w17_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_other_w17_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem cMF_other_w17_7045_stage5 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem root_other_w17_7045_stage5 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem cm_other_w17_7045_stage5 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_other_w17_7045_stage5 := by decide +kernel
private theorem rl_other_w17_7045_stage5 : buildRInf 20 714 200 1 = rIL_other_w17_7045_stage5 := by decide +kernel
private theorem other_w17_7045_stage5_0 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 256 0 0 = (250481, 5719265) := by decide +kernel
private theorem other_w17_7045_stage5_1 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 230 250481 5719265 = (1678381, 42230790) := by decide +kernel
private theorem other_w17_7045_stage5_2 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 204 1678381 42230790 = (3751684, 122165462) := by decide +kernel
private theorem other_w17_7045_stage5_3 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 178 3751684 122165462 = (5345926, 224837317) := by decide +kernel
private theorem other_w17_7045_stage5_4 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 152 5345926 224837317 = (6457504, 325219560) := by decide +kernel
private theorem other_w17_7045_stage5_5 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 126 6457504 325219560 = (7086418, 398213537) := by decide +kernel
private theorem other_w17_7045_stage5_6 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 100 7086418 398213537 = (7261194, 422831004) := by decide +kernel
private theorem other_w17_7045_stage5_7 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 74 7261194 422831004 = (7262695, 423080784) := by decide +kernel
private theorem other_w17_7045_stage5_8 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 48 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem other_w17_7045_stage5_9 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 26 22 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem other_w17_7045_stage5_10 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w17_7045_stage5 rIL_other_w17_7045_stage5 714 22 0 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem other_w17_7045_stage5 : pluckerUGFast 176 53 53 20 229 20 = (7262695, 423080784) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage5 root_other_w17_7045_stage5 cm_other_w17_7045_stage5 rl_other_w17_7045_stage5
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage5_9]
  exact other_w17_7045_stage5_10
theorem w17_7045_stage5 : skewCheck 2751 2900 25000 20 ⟨129,176,53,53,20,20,163⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage5 rank_w17_7045_stage5 other_w17_7045_stage5 ug_w17_7045_stage5 (by decide +kernel)

private theorem stats_w17_7045_stage6 : triStatsFast 156 47 47 17 = (74493, 6655917, 2194755) := by decide +kernel
private theorem rank_w17_7045_stage6_0 : triRankChunk 114 47 47 17 70 87 0 = 348615 := by decide +kernel
private theorem rank_w17_7045_stage6_1 : triRankChunk 114 47 47 17 70 17 348615 = 2381937 := by decide +kernel
private theorem rank_w17_7045_stage6_2 : triRankChunk 114 47 47 17 17 0 2381937 = 2480775 := by decide +kernel
private theorem rank_w17_7045_stage6 : triRankFastB 114 156 47 47 17 = 2480775 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage6_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage6_1]
  exact rank_w17_7045_stage6_2
private def cML_ug_w17_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_ug_w17_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem cMF_ug_w17_7045_stage6 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem root_ug_w17_7045_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_ug_w17_7045_stage6 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_ug_w17_7045_stage6 := by decide +kernel
private theorem rl_ug_w17_7045_stage6 : buildRInf 16 558 200 1 = rIL_ug_w17_7045_stage6 := by decide +kernel
private theorem ug_w17_7045_stage6_0 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 224 0 0 = (222817, 4196877) := by decide +kernel
private theorem ug_w17_7045_stage6_1 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 198 222817 4196877 = (1416703, 30703944) := by decide +kernel
private theorem ug_w17_7045_stage6_2 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 172 1416703 30703944 = (2775182, 84472536) := by decide +kernel
private theorem ug_w17_7045_stage6_3 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 146 2775182 84472536 = (3756604, 148712413) := by decide +kernel
private theorem ug_w17_7045_stage6_4 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 120 3756604 148712413 = (4360818, 203821558) := by decide +kernel
private theorem ug_w17_7045_stage6_5 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 94 4360818 203821558 = (4591920, 230676937) := by decide +kernel
private theorem ug_w17_7045_stage6_6 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 68 4591920 230676937 = (4603078, 232233038) := by decide +kernel
private theorem ug_w17_7045_stage6_7 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 42 4603078 232233038 = (4603078, 232233038) := by decide +kernel
private theorem ug_w17_7045_stage6_8 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 26 16 4603078 232233038 = (4603078, 232233038) := by decide +kernel
private theorem ug_w17_7045_stage6_9 : pluckerChunk 156 47 47 17 203 16 23 cML_ug_w17_7045_stage6 rIL_ug_w17_7045_stage6 558 16 0 4603078 232233038 = (4603078, 232233038) := by decide +kernel
private theorem ug_w17_7045_stage6 : pluckerUGFast 156 47 47 17 203 16 = (4603078, 232233038) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage6 root_ug_w17_7045_stage6 cm_ug_w17_7045_stage6 rl_ug_w17_7045_stage6
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage6_8]
  exact ug_w17_7045_stage6_9
private def cML_other_w17_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_other_w17_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_other_w17_7045_stage6 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem root_other_w17_7045_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_other_w17_7045_stage6 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_other_w17_7045_stage6 := by decide +kernel
private theorem rl_other_w17_7045_stage6 : buildRInf 17 558 200 1 = rIL_other_w17_7045_stage6 := by decide +kernel
private theorem other_w17_7045_stage6_0 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 224 0 0 = (221088, 4385436) := by decide +kernel
private theorem other_w17_7045_stage6_1 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 198 221088 4385436 = (1404474, 31854895) := by decide +kernel
private theorem other_w17_7045_stage6_2 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 172 1404474 31854895 = (2746684, 86489148) := by decide +kernel
private theorem other_w17_7045_stage6_3 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 146 2746684 86489148 = (3711752, 150751567) := by decide +kernel
private theorem other_w17_7045_stage6_4 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 120 3711752 150751567 = (4299612, 205032846) := by decide +kernel
private theorem other_w17_7045_stage6_5 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 94 4299612 205032846 = (4515484, 230350062) := by decide +kernel
private theorem other_w17_7045_stage6_6 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 68 4515484 230350062 = (4523754, 231513943) := by decide +kernel
private theorem other_w17_7045_stage6_7 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 42 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem other_w17_7045_stage6_8 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 26 16 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem other_w17_7045_stage6_9 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w17_7045_stage6 rIL_other_w17_7045_stage6 558 16 0 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem other_w17_7045_stage6 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage6 root_other_w17_7045_stage6 cm_other_w17_7045_stage6 rl_other_w17_7045_stage6
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage6_8]
  exact other_w17_7045_stage6_9
theorem w17_7045_stage6 : skewCheck 2751 2900 25000 17 ⟨114,156,47,47,17,16,152⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage6 rank_w17_7045_stage6 other_w17_7045_stage6 ug_w17_7045_stage6 (by decide +kernel)

private theorem stats_w17_7045_stage7 : triStatsFast 146 44 44 18 = (64125, 5363244, 1798863) := by decide +kernel
private theorem rank_w17_7045_stage7_0 : triRankChunk 107 44 44 18 70 77 0 = 350718 := by decide +kernel
private theorem rank_w17_7045_stage7_1 : triRankChunk 107 44 44 18 70 7 350718 = 2002614 := by decide +kernel
private theorem rank_w17_7045_stage7_2 : triRankChunk 107 44 44 18 7 0 2002614 = 2011224 := by decide +kernel
private theorem rank_w17_7045_stage7 : triRankFastB 107 146 44 44 18 = 2011224 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage7_0]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage7_1]
  exact rank_w17_7045_stage7_2
private def cML_ug_w17_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_ug_w17_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem cMF_ug_w17_7045_stage7 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_ug_w17_7045_stage7 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_ug_w17_7045_stage7 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_ug_w17_7045_stage7 := by decide +kernel
private theorem rl_ug_w17_7045_stage7 : buildRInf 13 513 200 1 = rIL_ug_w17_7045_stage7 := by decide +kernel
private theorem ug_w17_7045_stage7_0 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 208 0 0 = (210714, 3337032) := by decide +kernel
private theorem ug_w17_7045_stage7_1 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 182 210714 3337032 = (1309423, 24867896) := by decide +kernel
private theorem ug_w17_7045_stage7_2 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 156 1309423 24867896 = (2460503, 68944215) := by decide +kernel
private theorem ug_w17_7045_stage7_3 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 130 2460503 68944215 = (3264930, 120508091) := by decide +kernel
private theorem ug_w17_7045_stage7_4 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 104 3264930 120508091 = (3722569, 161537183) := by decide +kernel
private theorem ug_w17_7045_stage7_5 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 78 3722569 161537183 = (3850580, 176083528) := by decide +kernel
private theorem ug_w17_7045_stage7_6 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 52 3850580 176083528 = (3851578, 176220855) := by decide +kernel
private theorem ug_w17_7045_stage7_7 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 26 3851578 176220855 = (3851578, 176220855) := by decide +kernel
private theorem ug_w17_7045_stage7_8 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w17_7045_stage7 rIL_ug_w17_7045_stage7 513 26 0 3851578 176220855 = (3851578, 176220855) := by decide +kernel
private theorem ug_w17_7045_stage7 : pluckerUGFast 146 44 44 18 190 13 = (3851578, 176220855) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage7 root_ug_w17_7045_stage7 cm_ug_w17_7045_stage7 rl_ug_w17_7045_stage7
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage7_7]
  exact ug_w17_7045_stage7_8
private def cML_other_w17_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_other_w17_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_other_w17_7045_stage7 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_other_w17_7045_stage7 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_other_w17_7045_stage7 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_other_w17_7045_stage7 := by decide +kernel
private theorem rl_other_w17_7045_stage7 : buildRInf 18 513 200 1 = rIL_other_w17_7045_stage7 := by decide +kernel
private theorem other_w17_7045_stage7_0 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 208 0 0 = (202069, 4210667) := by decide +kernel
private theorem other_w17_7045_stage7_1 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 182 202069 4210667 = (1248576, 30079842) := by decide +kernel
private theorem other_w17_7045_stage7_2 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 156 1248576 30079842 = (2323559, 77397762) := by decide +kernel
private theorem other_w17_7045_stage7_3 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 130 2323559 77397762 = (3051754, 128249810) := by decide +kernel
private theorem other_w17_7045_stage7_4 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 104 3051754 128249810 = (3433162, 164602987) := by decide +kernel
private theorem other_w17_7045_stage7_5 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 78 3433162 164602987 = (3505866, 173221678) := by decide +kernel
private theorem other_w17_7045_stage7_6 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 52 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem other_w17_7045_stage7_7 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 26 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem other_w17_7045_stage7_8 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w17_7045_stage7 rIL_other_w17_7045_stage7 513 26 0 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem other_w17_7045_stage7 : pluckerUGFast 146 44 44 18 190 18 = (3505866, 173221678) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage7 root_other_w17_7045_stage7 cm_other_w17_7045_stage7 rl_other_w17_7045_stage7
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage7_7]
  exact other_w17_7045_stage7_8
theorem w17_7045_stage7 : skewCheck 2751 2900 25000 18 ⟨107,146,44,44,18,13,139⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage7 rank_w17_7045_stage7 other_w17_7045_stage7 ug_w17_7045_stage7 (by decide +kernel)

private theorem stats_w17_7045_stage8 : triStatsFast 137 40 40 15 = (49088, 3837288, 1237440) := by decide +kernel
private theorem rank_w17_7045_stage8_0 : triRankChunk 100 40 40 15 70 68 0 = 296259 := by decide +kernel
private theorem rank_w17_7045_stage8_1 : triRankChunk 100 40 40 15 68 0 296259 = 1440676 := by decide +kernel
private theorem rank_w17_7045_stage8 : triRankFastB 100 137 40 40 15 = 1440676 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage8_0]
  exact rank_w17_7045_stage8_1
private def cML_ug_w17_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_ug_w17_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391]
private theorem cMF_ug_w17_7045_stage8 : cFastB 40 40 15 177 40 40 = 416 := by decide +kernel
private theorem root_ug_w17_7045_stage8 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_ug_w17_7045_stage8 : buildCMid 40 40 15 177 (nmin (137 + 1) 40) 0 = cML_ug_w17_7045_stage8 := by decide +kernel
private theorem rl_ug_w17_7045_stage8 : buildRInf 12 416 200 1 = rIL_ug_w17_7045_stage8 := by decide +kernel
private theorem ug_w17_7045_stage8_0 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 191 0 0 = (196882, 2921414) := by decide +kernel
private theorem ug_w17_7045_stage8_1 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 165 196882 2921414 = (1106737, 21080391) := by decide +kernel
private theorem ug_w17_7045_stage8_2 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 139 1106737 21080391 = (1933147, 55053447) := by decide +kernel
private theorem ug_w17_7045_stage8_3 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 113 1933147 55053447 = (2478341, 91504719) := by decide +kernel
private theorem ug_w17_7045_stage8_4 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 87 2478341 91504719 = (2742358, 115814356) := by decide +kernel
private theorem ug_w17_7045_stage8_5 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 61 2742358 115814356 = (2777432, 119828956) := by decide +kernel
private theorem ug_w17_7045_stage8_6 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 35 2777432 119828956 = (2777432, 119828956) := by decide +kernel
private theorem ug_w17_7045_stage8_7 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 26 9 2777432 119828956 = (2777432, 119828956) := by decide +kernel
private theorem ug_w17_7045_stage8_8 : pluckerChunk 137 40 40 15 177 12 20 cML_ug_w17_7045_stage8 rIL_ug_w17_7045_stage8 416 9 0 2777432 119828956 = (2777432, 119828956) := by decide +kernel
private theorem ug_w17_7045_stage8 : pluckerUGFast 137 40 40 15 177 12 = (2777432, 119828956) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage8 root_ug_w17_7045_stage8 cm_ug_w17_7045_stage8 rl_ug_w17_7045_stage8
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage8_7]
  exact ug_w17_7045_stage8_8
private def cML_other_w17_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_other_w17_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_other_w17_7045_stage8 : cFastB 40 40 15 177 40 40 = 416 := by decide +kernel
private theorem root_other_w17_7045_stage8 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_other_w17_7045_stage8 : buildCMid 40 40 15 177 (nmin (137 + 1) 40) 0 = cML_other_w17_7045_stage8 := by decide +kernel
private theorem rl_other_w17_7045_stage8 : buildRInf 15 416 200 1 = rIL_other_w17_7045_stage8 := by decide +kernel
private theorem other_w17_7045_stage8_0 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 191 0 0 = (191695, 3419660) := by decide +kernel
private theorem other_w17_7045_stage8_1 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 165 191695 3419660 = (1072697, 23773512) := by decide +kernel
private theorem other_w17_7045_stage8_2 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 139 1072697 23773512 = (1861693, 58945116) := by decide +kernel
private theorem other_w17_7045_stage8_3 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 113 1861693 58945116 = (2369473, 94649408) := by decide +kernel
private theorem other_w17_7045_stage8_4 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 87 2369473 94649408 = (2596293, 116288210) := by decide +kernel
private theorem other_w17_7045_stage8_5 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 61 2596293 116288210 = (2616211, 118632131) := by decide +kernel
private theorem other_w17_7045_stage8_6 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 35 2616211 118632131 = (2616211, 118632131) := by decide +kernel
private theorem other_w17_7045_stage8_7 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 26 9 2616211 118632131 = (2616211, 118632131) := by decide +kernel
private theorem other_w17_7045_stage8_8 : pluckerChunk 137 40 40 15 177 15 20 cML_other_w17_7045_stage8 rIL_other_w17_7045_stage8 416 9 0 2616211 118632131 = (2616211, 118632131) := by decide +kernel
private theorem other_w17_7045_stage8 : pluckerUGFast 137 40 40 15 177 15 = (2616211, 118632131) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage8 root_other_w17_7045_stage8 cm_other_w17_7045_stage8 rl_other_w17_7045_stage8
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage8_7]
  exact other_w17_7045_stage8_8
theorem w17_7045_stage8 : skewCheck 2751 2900 25000 15 ⟨100,137,40,40,15,12,141⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage8 rank_w17_7045_stage8 other_w17_7045_stage8 ug_w17_7045_stage8 (by decide +kernel)

private theorem stats_w17_7045_stage9 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem rank_w17_7045_stage9_0 : triRankChunk 93 38 38 15 70 58 0 = 305906 := by decide +kernel
private theorem rank_w17_7045_stage9_1 : triRankChunk 93 38 38 15 58 0 305906 = 1142870 := by decide +kernel
private theorem rank_w17_7045_stage9 : triRankFastB 93 127 38 38 15 = 1142870 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage9_0]
  exact rank_w17_7045_stage9_1
private def cML_ug_w17_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_ug_w17_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem cMF_ug_w17_7045_stage9 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_ug_w17_7045_stage9 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_ug_w17_7045_stage9 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_ug_w17_7045_stage9 := by decide +kernel
private theorem rl_ug_w17_7045_stage9 : buildRInf 11 384 200 1 = rIL_ug_w17_7045_stage9 := by decide +kernel
private theorem ug_w17_7045_stage9_0 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 26 177 0 0 = (181321, 2509576) := by decide +kernel
private theorem ug_w17_7045_stage9_1 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 26 151 181321 2509576 = (972196, 17975345) := by decide +kernel
private theorem ug_w17_7045_stage9_2 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 26 125 972196 17975345 = (1639980, 45695479) := by decide +kernel
private theorem ug_w17_7045_stage9_3 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 26 99 1639980 45695479 = (2048180, 73096541) := by decide +kernel
private theorem ug_w17_7045_stage9_4 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 26 73 2048180 73096541 = (2199196, 86920613) := by decide +kernel
private theorem ug_w17_7045_stage9_5 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 26 47 2199196 86920613 = (2204577, 87531792) := by decide +kernel
private theorem ug_w17_7045_stage9_6 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 26 21 2204577 87531792 = (2204577, 87531792) := by decide +kernel
private theorem ug_w17_7045_stage9_7 : pluckerChunk 127 38 38 15 165 11 19 cML_ug_w17_7045_stage9 rIL_ug_w17_7045_stage9 384 21 0 2204577 87531792 = (2204577, 87531792) := by decide +kernel
private theorem ug_w17_7045_stage9 : pluckerUGFast 127 38 38 15 165 11 = (2204577, 87531792) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage9 root_ug_w17_7045_stage9 cm_ug_w17_7045_stage9 rl_ug_w17_7045_stage9
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage9_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage9_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage9_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage9_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage9_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage9_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage9_6]
  exact ug_w17_7045_stage9_7
private def cML_other_w17_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_other_w17_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_other_w17_7045_stage9 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_other_w17_7045_stage9 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_other_w17_7045_stage9 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_other_w17_7045_stage9 := by decide +kernel
private theorem rl_other_w17_7045_stage9 : buildRInf 15 384 200 1 = rIL_other_w17_7045_stage9 := by decide +kernel
private theorem other_w17_7045_stage9_0 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 26 177 0 0 = (174405, 3111660) := by decide +kernel
private theorem other_w17_7045_stage9_1 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 26 151 174405 3111660 = (928047, 21042466) := by decide +kernel
private theorem other_w17_7045_stage9_2 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 26 125 928047 21042466 = (1549707, 49724054) := by decide +kernel
private theorem other_w17_7045_stage9_3 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 26 99 1549707 49724054 = (1911783, 75688122) := by decide +kernel
private theorem other_w17_7045_stage9_4 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 26 73 1911783 75688122 = (2020835, 86115400) := by decide +kernel
private theorem other_w17_7045_stage9_5 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 26 47 2020835 86115400 = (2021589, 86205349) := by decide +kernel
private theorem other_w17_7045_stage9_6 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 26 21 2021589 86205349 = (2021589, 86205349) := by decide +kernel
private theorem other_w17_7045_stage9_7 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w17_7045_stage9 rIL_other_w17_7045_stage9 384 21 0 2021589 86205349 = (2021589, 86205349) := by decide +kernel
private theorem other_w17_7045_stage9 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage9 root_other_w17_7045_stage9 cm_other_w17_7045_stage9 rl_other_w17_7045_stage9
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage9_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage9_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage9_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage9_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage9_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage9_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage9_6]
  exact other_w17_7045_stage9_7
theorem w17_7045_stage9 : skewCheck 2751 2900 25000 15 ⟨93,127,38,38,15,11,142⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage9 rank_w17_7045_stage9 other_w17_7045_stage9 ug_w17_7045_stage9 (by decide +kernel)

private theorem stats_w17_7045_stage10 : triStatsFast 120 36 36 14 = (35535, 2441105, 809075) := by decide +kernel
private theorem rank_w17_7045_stage10_0 : triRankChunk 88 36 36 14 70 51 0 = 294445 := by decide +kernel
private theorem rank_w17_7045_stage10_1 : triRankChunk 88 36 36 14 51 0 294445 = 920045 := by decide +kernel
private theorem rank_w17_7045_stage10 : triRankFastB 88 120 36 36 14 = 920045 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage10_0]
  exact rank_w17_7045_stage10_1
private def cML_ug_w17_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_ug_w17_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem cMF_ug_w17_7045_stage10 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_ug_w17_7045_stage10 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_ug_w17_7045_stage10 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_ug_w17_7045_stage10 := by decide +kernel
private theorem rl_ug_w17_7045_stage10 : buildRInf 10 345 200 1 = rIL_ug_w17_7045_stage10 := by decide +kernel
private theorem ug_w17_7045_stage10_0 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 26 166 0 0 = (170947, 2195325) := by decide +kernel
private theorem ug_w17_7045_stage10_1 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 26 140 170947 2195325 = (857350, 15479425) := by decide +kernel
private theorem ug_w17_7045_stage10_2 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 26 114 857350 15479425 = (1396967, 38219077) := by decide +kernel
private theorem ug_w17_7045_stage10_3 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 26 88 1396967 38219077 = (1703364, 58933433) := by decide +kernel
private theorem ug_w17_7045_stage10_4 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 26 62 1703364 58933433 = (1786211, 66472138) := by decide +kernel
private theorem ug_w17_7045_stage10_5 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 26 36 1786211 66472138 = (1786470, 66501792) := by decide +kernel
private theorem ug_w17_7045_stage10_6 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 26 10 1786470 66501792 = (1786470, 66501792) := by decide +kernel
private theorem ug_w17_7045_stage10_7 : pluckerChunk 120 36 36 14 156 10 18 cML_ug_w17_7045_stage10 rIL_ug_w17_7045_stage10 345 10 0 1786470 66501792 = (1786470, 66501792) := by decide +kernel
private theorem ug_w17_7045_stage10 : pluckerUGFast 120 36 36 14 156 10 = (1786470, 66501792) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage10 root_ug_w17_7045_stage10 cm_ug_w17_7045_stage10 rl_ug_w17_7045_stage10
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage10_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage10_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage10_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage10_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage10_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage10_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage10_6]
  exact ug_w17_7045_stage10_7
private def cML_other_w17_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_other_w17_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_other_w17_7045_stage10 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_other_w17_7045_stage10 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_other_w17_7045_stage10 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_other_w17_7045_stage10 := by decide +kernel
private theorem rl_other_w17_7045_stage10 : buildRInf 14 345 200 1 = rIL_other_w17_7045_stage10 := by decide +kernel
private theorem other_w17_7045_stage10_0 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 26 166 0 0 = (164031, 2762829) := by decide +kernel
private theorem other_w17_7045_stage10_1 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 26 140 164031 2762829 = (815178, 18162553) := by decide +kernel
private theorem other_w17_7045_stage10_2 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 26 114 815178 18162553 = (1312883, 41461933) := by decide +kernel
private theorem other_w17_7045_stage10_3 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 26 88 1312883 41461933 = (1577368, 60556592) := by decide +kernel
private theorem other_w17_7045_stage10_4 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 26 62 1577368 60556592 = (1629023, 65452399) := by decide +kernel
private theorem other_w17_7045_stage10_5 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 26 36 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w17_7045_stage10_6 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 26 10 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w17_7045_stage10_7 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w17_7045_stage10 rIL_other_w17_7045_stage10 345 10 0 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w17_7045_stage10 : pluckerUGFast 120 36 36 14 156 14 = (1629023, 65452399) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage10 root_other_w17_7045_stage10 cm_other_w17_7045_stage10 rl_other_w17_7045_stage10
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage10_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage10_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage10_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage10_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage10_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage10_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage10_6]
  exact other_w17_7045_stage10_7
theorem w17_7045_stage10 : skewCheck 2751 2900 25000 14 ⟨88,120,36,36,14,10,142⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage10 rank_w17_7045_stage10 other_w17_7045_stage10 ug_w17_7045_stage10 (by decide +kernel)

private theorem stats_w17_7045_stage11 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w17_7045_stage11_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem rank_w17_7045_stage11_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
private theorem rank_w17_7045_stage11 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage11_0]
  exact rank_w17_7045_stage11_1
private def cML_ug_w17_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_ug_w17_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem cMF_ug_w17_7045_stage11 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_ug_w17_7045_stage11 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_ug_w17_7045_stage11 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_ug_w17_7045_stage11 := by decide +kernel
private theorem rl_ug_w17_7045_stage11 : buildRInf 7 336 200 1 = rIL_ug_w17_7045_stage11 := by decide +kernel
private theorem ug_w17_7045_stage11_0 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 26 160 0 0 = (169218, 1665516) := by decide +kernel
private theorem ug_w17_7045_stage11_1 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 26 134 169218 1665516 = (841120, 12555192) := by decide +kernel
private theorem ug_w17_7045_stage11_2 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 26 108 841120 12555192 = (1365644, 32828900) := by decide +kernel
private theorem ug_w17_7045_stage11_3 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 26 82 1365644 32828900 = (1663032, 51872288) := by decide +kernel
private theorem ug_w17_7045_stage11_4 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 26 56 1663032 51872288 = (1744074, 58941846) := by decide +kernel
private theorem ug_w17_7045_stage11_5 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 26 30 1744074 58941846 = (1744470, 58985303) := by decide +kernel
private theorem ug_w17_7045_stage11_6 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 26 4 1744470 58985303 = (1744470, 58985303) := by decide +kernel
private theorem ug_w17_7045_stage11_7 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w17_7045_stage11 rIL_ug_w17_7045_stage11 336 4 0 1744470 58985303 = (1744470, 58985303) := by decide +kernel
private theorem ug_w17_7045_stage11 : pluckerUGFast 116 35 35 15 151 7 = (1744470, 58985303) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage11 root_ug_w17_7045_stage11 cm_ug_w17_7045_stage11 rl_ug_w17_7045_stage11
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage11_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage11_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage11_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage11_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage11_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage11_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage11_6]
  exact ug_w17_7045_stage11_7
private def cML_other_w17_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_other_w17_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w17_7045_stage11 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_other_w17_7045_stage11 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_other_w17_7045_stage11 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_other_w17_7045_stage11 := by decide +kernel
private theorem rl_other_w17_7045_stage11 : buildRInf 15 336 200 1 = rIL_other_w17_7045_stage11 := by decide +kernel
private theorem other_w17_7045_stage11_0 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 26 160 0 0 = (155386, 2772860) := by decide +kernel
private theorem other_w17_7045_stage11_1 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 26 134 155386 2772860 = (755992, 17790913) := by decide +kernel
private theorem other_w17_7045_stage11_2 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 26 108 755992 17790913 = (1194586, 39057561) := by decide +kernel
private theorem other_w17_7045_stage11_3 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 26 82 1194586 39057561 = (1406049, 54625843) := by decide +kernel
private theorem other_w17_7045_stage11_4 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 26 56 1406049 54625843 = (1431502, 57053578) := by decide +kernel
private theorem other_w17_7045_stage11_5 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 26 30 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w17_7045_stage11_6 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 26 4 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w17_7045_stage11_7 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w17_7045_stage11 rIL_other_w17_7045_stage11 336 4 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w17_7045_stage11 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage11 root_other_w17_7045_stage11 cm_other_w17_7045_stage11 rl_other_w17_7045_stage11
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage11_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage11_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage11_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage11_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage11_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage11_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage11_6]
  exact other_w17_7045_stage11_7
theorem w17_7045_stage11 : skewCheck 2751 2900 25000 15 ⟨85,116,35,35,15,7,118⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage11 rank_w17_7045_stage11 other_w17_7045_stage11 ug_w17_7045_stage11 (by decide +kernel)

private theorem stats_w17_7045_stage12 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w17_7045_stage12_0 : triRankChunk 82 34 34 15 70 43 0 = 292630 := by decide +kernel
private theorem rank_w17_7045_stage12_1 : triRankChunk 82 34 34 15 43 0 292630 = 738150 := by decide +kernel
private theorem rank_w17_7045_stage12 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage12_0]
  exact rank_w17_7045_stage12_1
private def cML_ug_w17_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_ug_w17_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem cMF_ug_w17_7045_stage12 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_ug_w17_7045_stage12 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_ug_w17_7045_stage12 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_ug_w17_7045_stage12 := by decide +kernel
private theorem rl_ug_w17_7045_stage12 : buildRInf 7 320 200 1 = rIL_ug_w17_7045_stage12 := by decide +kernel
private theorem ug_w17_7045_stage12_0 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w17_7045_stage12 rIL_ug_w17_7045_stage12 320 26 154 0 0 = (162302, 1597644) := by decide +kernel
private theorem ug_w17_7045_stage12_1 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w17_7045_stage12 rIL_ug_w17_7045_stage12 320 26 128 162302 1597644 = (779493, 11868698) := by decide +kernel
private theorem ug_w17_7045_stage12_2 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w17_7045_stage12 rIL_ug_w17_7045_stage12 320 26 102 779493 11868698 = (1241825, 30154810) := by decide +kernel
private theorem ug_w17_7045_stage12_3 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w17_7045_stage12 rIL_ug_w17_7045_stage12 320 26 76 1241825 30154810 = (1487837, 46091146) := by decide +kernel
private theorem ug_w17_7045_stage12_4 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w17_7045_stage12 rIL_ug_w17_7045_stage12 320 26 50 1487837 46091146 = (1538067, 50465549) := by decide +kernel
private theorem ug_w17_7045_stage12_5 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w17_7045_stage12 rIL_ug_w17_7045_stage12 320 26 24 1538067 50465549 = (1538067, 50465549) := by decide +kernel
private theorem ug_w17_7045_stage12_6 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w17_7045_stage12 rIL_ug_w17_7045_stage12 320 24 0 1538067 50465549 = (1538067, 50465549) := by decide +kernel
private theorem ug_w17_7045_stage12 : pluckerUGFast 112 34 34 15 146 7 = (1538067, 50465549) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage12 root_ug_w17_7045_stage12 cm_ug_w17_7045_stage12 rl_ug_w17_7045_stage12
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage12_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage12_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage12_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage12_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage12_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage12_5]
  exact ug_w17_7045_stage12_6
private def cML_other_w17_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_other_w17_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w17_7045_stage12 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_other_w17_7045_stage12 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_other_w17_7045_stage12 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_other_w17_7045_stage12 := by decide +kernel
private theorem rl_other_w17_7045_stage12 : buildRInf 15 320 200 1 = rIL_other_w17_7045_stage12 := by decide +kernel
private theorem other_w17_7045_stage12_0 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w17_7045_stage12 rIL_other_w17_7045_stage12 320 26 154 0 0 = (148470, 2649660) := by decide +kernel
private theorem other_w17_7045_stage12_1 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w17_7045_stage12 rIL_other_w17_7045_stage12 320 26 128 148470 2649660 = (696600, 16601437) := by decide +kernel
private theorem other_w17_7045_stage12_2 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w17_7045_stage12 rIL_other_w17_7045_stage12 320 26 102 696600 16601437 = (1077994, 35386775) := by decide +kernel
private theorem other_w17_7045_stage12_3 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w17_7045_stage12 rIL_other_w17_7045_stage12 320 26 76 1077994 35386775 = (1243218, 47625568) := by decide +kernel
private theorem other_w17_7045_stage12_4 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w17_7045_stage12 rIL_other_w17_7045_stage12 320 26 50 1243218 47625568 = (1254474, 48700820) := by decide +kernel
private theorem other_w17_7045_stage12_5 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w17_7045_stage12 rIL_other_w17_7045_stage12 320 26 24 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w17_7045_stage12_6 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w17_7045_stage12 rIL_other_w17_7045_stage12 320 24 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w17_7045_stage12 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage12 root_other_w17_7045_stage12 cm_other_w17_7045_stage12 rl_other_w17_7045_stage12
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage12_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage12_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage12_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage12_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage12_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage12_5]
  exact other_w17_7045_stage12_6
theorem w17_7045_stage12 : skewCheck 2751 2900 25000 15 ⟨82,112,34,34,15,7,126⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage12 rank_w17_7045_stage12 other_w17_7045_stage12 ug_w17_7045_stage12 (by decide +kernel)

private theorem stats_w17_7045_stage13 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem rank_w17_7045_stage13_0 : triRankChunk 84 35 35 17 70 46 0 = 302033 := by decide +kernel
private theorem rank_w17_7045_stage13_1 : triRankChunk 84 35 35 17 46 0 302033 = 825920 := by decide +kernel
private theorem rank_w17_7045_stage13 : triRankFastB 84 115 35 35 17 = 825920 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage13_0]
  exact rank_w17_7045_stage13_1
private def cML_ug_w17_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_ug_w17_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336]
private theorem cMF_ug_w17_7045_stage13 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_ug_w17_7045_stage13 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_ug_w17_7045_stage13 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_ug_w17_7045_stage13 := by decide +kernel
private theorem rl_ug_w17_7045_stage13 : buildRInf 7 342 200 1 = rIL_ug_w17_7045_stage13 := by decide +kernel
private theorem ug_w17_7045_stage13_0 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 26 159 0 0 = (167489, 1648548) := by decide +kernel
private theorem ug_w17_7045_stage13_1 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 26 133 167489 1648548 = (841152, 12495024) := by decide +kernel
private theorem ug_w17_7045_stage13_2 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 26 107 841152 12495024 = (1367781, 32737574) := by decide +kernel
private theorem ug_w17_7045_stage13_3 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 26 81 1367781 32737574 = (1663219, 51581425) := by decide +kernel
private theorem ug_w17_7045_stage13_4 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 26 55 1663219 51581425 = (1740286, 58271506) := by decide +kernel
private theorem ug_w17_7045_stage13_5 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 26 29 1740286 58271506 = (1740545, 58299875) := by decide +kernel
private theorem ug_w17_7045_stage13_6 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 26 3 1740545 58299875 = (1740545, 58299875) := by decide +kernel
private theorem ug_w17_7045_stage13_7 : pluckerChunk 115 35 35 17 150 7 18 cML_ug_w17_7045_stage13 rIL_ug_w17_7045_stage13 342 3 0 1740545 58299875 = (1740545, 58299875) := by decide +kernel
private theorem ug_w17_7045_stage13 : pluckerUGFast 115 35 35 17 150 7 = (1740545, 58299875) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage13 root_ug_w17_7045_stage13 cm_ug_w17_7045_stage13 rl_ug_w17_7045_stage13
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage13_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage13_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage13_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage13_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage13_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage13_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage13_6]
  exact ug_w17_7045_stage13_7
private def cML_other_w17_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_other_w17_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325]
private theorem cMF_other_w17_7045_stage13 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_other_w17_7045_stage13 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_other_w17_7045_stage13 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_other_w17_7045_stage13 := by decide +kernel
private theorem rl_other_w17_7045_stage13 : buildRInf 17 342 200 1 = rIL_other_w17_7045_stage13 := by decide +kernel
private theorem other_w17_7045_stage13_0 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 26 159 0 0 = (150199, 2980858) := by decide +kernel
private theorem other_w17_7045_stage13_1 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 26 133 150199 2980858 = (734745, 18739949) := by decide +kernel
private theorem other_w17_7045_stage13_2 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 26 107 734745 18739949 = (1154983, 39909812) := by decide +kernel
private theorem other_w17_7045_stage13_3 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 26 81 1154983 39909812 = (1344110, 54155103) := by decide +kernel
private theorem other_w17_7045_stage13_4 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 26 55 1344110 54155103 = (1360079, 55702036) := by decide +kernel
private theorem other_w17_7045_stage13_5 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 26 29 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem other_w17_7045_stage13_6 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 26 3 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem other_w17_7045_stage13_7 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w17_7045_stage13 rIL_other_w17_7045_stage13 342 3 0 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem other_w17_7045_stage13 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage13 root_other_w17_7045_stage13 cm_other_w17_7045_stage13 rl_other_w17_7045_stage13
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage13_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage13_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage13_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage13_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage13_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage13_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage13_6]
  exact other_w17_7045_stage13_7
theorem w17_7045_stage13 : skewCheck 2751 2900 25000 17 ⟨84,115,35,35,17,7,135⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage13 rank_w17_7045_stage13 other_w17_7045_stage13 ug_w17_7045_stage13 (by decide +kernel)

private theorem stats_w17_7045_stage14 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w17_7045_stage14_0 : triRankChunk 77 32 32 14 70 36 0 = 279555 := by decide +kernel
private theorem rank_w17_7045_stage14_1 : triRankChunk 77 32 32 14 36 0 279555 = 580040 := by decide +kernel
private theorem rank_w17_7045_stage14 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage14_0]
  exact rank_w17_7045_stage14_1
private def cML_ug_w17_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_ug_w17_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279]
private theorem cMF_ug_w17_7045_stage14 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_ug_w17_7045_stage14 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_ug_w17_7045_stage14 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_ug_w17_7045_stage14 := by decide +kernel
private theorem rl_ug_w17_7045_stage14 : buildRInf 6 285 200 1 = rIL_ug_w17_7045_stage14 := by decide +kernel
private theorem ug_w17_7045_stage14_0 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w17_7045_stage14 rIL_ug_w17_7045_stage14 285 26 143 0 0 = (151928, 1343908) := by decide +kernel
private theorem ug_w17_7045_stage14_1 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w17_7045_stage14 rIL_ug_w17_7045_stage14 285 26 117 151928 1343908 = (673477, 9924801) := by decide +kernel
private theorem ug_w17_7045_stage14_2 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w17_7045_stage14 rIL_ug_w17_7045_stage14 285 26 91 673477 9924801 = (1036528, 24435544) := by decide +kernel
private theorem ug_w17_7045_stage14_3 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w17_7045_stage14 rIL_ug_w17_7045_stage14 285 26 65 1036528 24435544 = (1206958, 35479373) := by decide +kernel
private theorem ug_w17_7045_stage14_4 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w17_7045_stage14 rIL_ug_w17_7045_stage14 285 26 39 1206958 35479373 = (1226458, 37154749) := by decide +kernel
private theorem ug_w17_7045_stage14_5 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w17_7045_stage14 rIL_ug_w17_7045_stage14 285 26 13 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w17_7045_stage14_6 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w17_7045_stage14 rIL_ug_w17_7045_stage14 285 13 0 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w17_7045_stage14 : pluckerUGFast 105 32 32 14 137 6 = (1226458, 37154749) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage14 root_ug_w17_7045_stage14 cm_ug_w17_7045_stage14 rl_ug_w17_7045_stage14
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage14_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage14_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage14_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage14_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage14_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage14_5]
  exact ug_w17_7045_stage14_6
private def cML_other_w17_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_other_w17_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_other_w17_7045_stage14 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_other_w17_7045_stage14 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_other_w17_7045_stage14 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_other_w17_7045_stage14 := by decide +kernel
private theorem rl_other_w17_7045_stage14 : buildRInf 14 285 200 1 = rIL_other_w17_7045_stage14 := by decide +kernel
private theorem other_w17_7045_stage14_0 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w17_7045_stage14 rIL_other_w17_7045_stage14 285 26 143 0 0 = (138096, 2326764) := by decide +kernel
private theorem other_w17_7045_stage14_1 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w17_7045_stage14 rIL_other_w17_7045_stage14 285 26 117 138096 2326764 = (594782, 13954105) := by decide +kernel
private theorem other_w17_7045_stage14_2 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w17_7045_stage14 rIL_other_w17_7045_stage14 285 26 91 594782 13954105 = (884227, 28378970) := by decide +kernel
private theorem other_w17_7045_stage14_3 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w17_7045_stage14 rIL_other_w17_7045_stage14 285 26 65 884227 28378970 = (982797, 35654841) := by decide +kernel
private theorem other_w17_7045_stage14_4 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w17_7045_stage14 rIL_other_w17_7045_stage14 285 26 39 982797 35654841 = (984117, 35781496) := by decide +kernel
private theorem other_w17_7045_stage14_5 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w17_7045_stage14 rIL_other_w17_7045_stage14 285 26 13 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w17_7045_stage14_6 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w17_7045_stage14 rIL_other_w17_7045_stage14 285 13 0 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w17_7045_stage14 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage14 root_other_w17_7045_stage14 cm_other_w17_7045_stage14 rl_other_w17_7045_stage14
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage14_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage14_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage14_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage14_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage14_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage14_5]
  exact other_w17_7045_stage14_6
theorem w17_7045_stage14 : skewCheck 2751 2900 25000 14 ⟨77,105,32,32,14,6,124⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage14 rank_w17_7045_stage14 other_w17_7045_stage14 ug_w17_7045_stage14 (by decide +kernel)

private theorem stats_w17_7045_stage15 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem rank_w17_7045_stage15_0 : triRankChunk 76 31 31 14 70 35 0 = 262961 := by decide +kernel
private theorem rank_w17_7045_stage15_1 : triRankChunk 76 31 31 14 35 0 262961 = 538946 := by decide +kernel
private theorem rank_w17_7045_stage15 : triRankFastB 76 104 31 31 14 = 538946 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage15_0]
  exact rank_w17_7045_stage15_1
private def cML_ug_w17_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_ug_w17_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261]
private theorem cMF_ug_w17_7045_stage15 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_ug_w17_7045_stage15 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_ug_w17_7045_stage15 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_ug_w17_7045_stage15 := by decide +kernel
private theorem rl_ug_w17_7045_stage15 : buildRInf 6 270 200 1 = rIL_ug_w17_7045_stage15 := by decide +kernel
private theorem ug_w17_7045_stage15_0 : pluckerChunk 104 31 31 14 135 6 16 cML_ug_w17_7045_stage15 rIL_ug_w17_7045_stage15 270 26 140 0 0 = (150199, 1328669) := by decide +kernel
private theorem ug_w17_7045_stage15_1 : pluckerChunk 104 31 31 14 135 6 16 cML_ug_w17_7045_stage15 rIL_ug_w17_7045_stage15 270 26 114 150199 1328669 = (641633, 9678016) := by decide +kernel
private theorem ug_w17_7045_stage15_2 : pluckerChunk 104 31 31 14 135 6 16 cML_ug_w17_7045_stage15 rIL_ug_w17_7045_stage15 270 26 88 641633 9678016 = (975083, 23324701) := by decide +kernel
private theorem ug_w17_7045_stage15_3 : pluckerChunk 104 31 31 14 135 6 16 cML_ug_w17_7045_stage15 rIL_ug_w17_7045_stage15 270 26 62 975083 23324701 = (1126094, 33236035) := by decide +kernel
private theorem ug_w17_7045_stage15_4 : pluckerChunk 104 31 31 14 135 6 16 cML_ug_w17_7045_stage15 rIL_ug_w17_7045_stage15 270 26 36 1126094 33236035 = (1140443, 34477142) := by decide +kernel
private theorem ug_w17_7045_stage15_5 : pluckerChunk 104 31 31 14 135 6 16 cML_ug_w17_7045_stage15 rIL_ug_w17_7045_stage15 270 26 10 1140443 34477142 = (1140443, 34477142) := by decide +kernel
private theorem ug_w17_7045_stage15_6 : pluckerChunk 104 31 31 14 135 6 16 cML_ug_w17_7045_stage15 rIL_ug_w17_7045_stage15 270 10 0 1140443 34477142 = (1140443, 34477142) := by decide +kernel
private theorem ug_w17_7045_stage15 : pluckerUGFast 104 31 31 14 135 6 = (1140443, 34477142) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage15 root_ug_w17_7045_stage15 cm_ug_w17_7045_stage15 rl_ug_w17_7045_stage15
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage15_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage15_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage15_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage15_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage15_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage15_5]
  exact ug_w17_7045_stage15_6
private def cML_other_w17_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_other_w17_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_other_w17_7045_stage15 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_other_w17_7045_stage15 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_other_w17_7045_stage15 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_other_w17_7045_stage15 := by decide +kernel
private theorem rl_other_w17_7045_stage15 : buildRInf 14 270 200 1 = rIL_other_w17_7045_stage15 := by decide +kernel
private theorem other_w17_7045_stage15_0 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w17_7045_stage15 rIL_other_w17_7045_stage15 270 26 140 0 0 = (136367, 2297693) := by decide +kernel
private theorem other_w17_7045_stage15_1 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w17_7045_stage15 rIL_other_w17_7045_stage15 270 26 114 136367 2297693 = (565693, 13458032) := by decide +kernel
private theorem other_w17_7045_stage15_2 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w17_7045_stage15 rIL_other_w17_7045_stage15 270 26 88 565693 13458032 = (830373, 26858757) := by decide +kernel
private theorem other_w17_7045_stage15_3 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w17_7045_stage15 rIL_other_w17_7045_stage15 270 26 62 830373 26858757 = (914934, 33144146) := by decide +kernel
private theorem other_w17_7045_stage15_4 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w17_7045_stage15 rIL_other_w17_7045_stage15 270 26 36 914934 33144146 = (915538, 33202635) := by decide +kernel
private theorem other_w17_7045_stage15_5 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w17_7045_stage15 rIL_other_w17_7045_stage15 270 26 10 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem other_w17_7045_stage15_6 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w17_7045_stage15 rIL_other_w17_7045_stage15 270 10 0 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem other_w17_7045_stage15 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage15 root_other_w17_7045_stage15 cm_other_w17_7045_stage15 rl_other_w17_7045_stage15
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage15_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage15_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage15_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage15_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage15_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage15_5]
  exact other_w17_7045_stage15_6
theorem w17_7045_stage15 : skewCheck 2751 2900 25000 14 ⟨76,104,31,31,14,6,131⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage15 rank_w17_7045_stage15 other_w17_7045_stage15 ug_w17_7045_stage15 (by decide +kernel)

private theorem stats_w17_7045_stage16 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w17_7045_stage16_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem rank_w17_7045_stage16_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
private theorem rank_w17_7045_stage16 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage16_0]
  exact rank_w17_7045_stage16_1
private def cML_ug_w17_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_ug_w17_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w17_7045_stage16 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_ug_w17_7045_stage16 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_ug_w17_7045_stage16 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_ug_w17_7045_stage16 := by decide +kernel
private theorem rl_ug_w17_7045_stage16 : buildRInf 5 234 200 1 = rIL_ug_w17_7045_stage16 := by decide +kernel
private theorem ug_w17_7045_stage16_0 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w17_7045_stage16 rIL_ug_w17_7045_stage16 234 26 131 0 0 = (143283, 1124430) := by decide +kernel
private theorem ug_w17_7045_stage16_1 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w17_7045_stage16 rIL_ug_w17_7045_stage16 234 26 105 143283 1124430 = (551662, 8092637) := by decide +kernel
private theorem ug_w17_7045_stage16_2 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w17_7045_stage16 rIL_ug_w17_7045_stage16 234 26 79 551662 8092637 = (812130, 18895364) := by decide +kernel
private theorem ug_w17_7045_stage16_3 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w17_7045_stage16 rIL_ug_w17_7045_stage16 234 26 53 812130 18895364 = (915024, 25652929) := by decide +kernel
private theorem ug_w17_7045_stage16_4 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w17_7045_stage16 rIL_ug_w17_7045_stage16 234 26 27 915024 25652929 = (919851, 26068585) := by decide +kernel
private theorem ug_w17_7045_stage16_5 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w17_7045_stage16 rIL_ug_w17_7045_stage16 234 26 1 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem ug_w17_7045_stage16_6 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w17_7045_stage16 rIL_ug_w17_7045_stage16 234 1 0 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem ug_w17_7045_stage16 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage16 root_ug_w17_7045_stage16 cm_ug_w17_7045_stage16 rl_ug_w17_7045_stage16
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage16_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage16_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage16_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage16_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage16_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage16_5]
  exact ug_w17_7045_stage16_6
private def cML_other_w17_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_other_w17_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_other_w17_7045_stage16 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_other_w17_7045_stage16 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_other_w17_7045_stage16 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_other_w17_7045_stage16 := by decide +kernel
private theorem rl_other_w17_7045_stage16 : buildRInf 12 234 200 1 = rIL_other_w17_7045_stage16 := by decide +kernel
private theorem other_w17_7045_stage16_0 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w17_7045_stage16 rIL_other_w17_7045_stage16 234 26 131 0 0 = (131180, 1948120) := by decide +kernel
private theorem other_w17_7045_stage16_1 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w17_7045_stage16 rIL_other_w17_7045_stage16 234 26 105 131180 1948120 = (489457, 10996471) := by decide +kernel
private theorem other_w17_7045_stage16_2 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w17_7045_stage16 rIL_other_w17_7045_stage16 234 26 79 489457 10996471 = (695585, 21362138) := by decide +kernel
private theorem other_w17_7045_stage16_3 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w17_7045_stage16 rIL_other_w17_7045_stage16 234 26 53 695585 21362138 = (748734, 25247923) := by decide +kernel
private theorem other_w17_7045_stage16_4 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w17_7045_stage16 rIL_other_w17_7045_stage16 234 26 27 748734 25247923 = (748740, 25248510) := by decide +kernel
private theorem other_w17_7045_stage16_5 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w17_7045_stage16 rIL_other_w17_7045_stage16 234 26 1 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem other_w17_7045_stage16_6 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w17_7045_stage16 rIL_other_w17_7045_stage16 234 1 0 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem other_w17_7045_stage16 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage16 root_other_w17_7045_stage16 cm_other_w17_7045_stage16 rl_other_w17_7045_stage16
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage16_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage16_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage16_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage16_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage16_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage16_5]
  exact other_w17_7045_stage16_6
theorem w17_7045_stage16 : skewCheck 2751 2900 25000 12 ⟨72,99,29,29,12,5,119⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage16 rank_w17_7045_stage16 other_w17_7045_stage16 ug_w17_7045_stage16 (by decide +kernel)

private theorem stats_w17_7045_stage17 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w17_7045_stage17_0 : triRankChunk 71 29 29 12 70 28 0 = 244652 := by decide +kernel
private theorem rank_w17_7045_stage17_1 : triRankChunk 71 29 29 12 28 0 244652 = 408222 := by decide +kernel
private theorem rank_w17_7045_stage17 : triRankFastB 71 97 29 29 12 = 408222 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage17_0]
  exact rank_w17_7045_stage17_1
private def cML_ug_w17_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_ug_w17_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w17_7045_stage17 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_ug_w17_7045_stage17 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_ug_w17_7045_stage17 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_ug_w17_7045_stage17 := by decide +kernel
private theorem rl_ug_w17_7045_stage17 : buildRInf 5 234 200 1 = rIL_ug_w17_7045_stage17 := by decide +kernel
private theorem ug_w17_7045_stage17_0 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w17_7045_stage17 rIL_ug_w17_7045_stage17 234 26 129 0 0 = (139825, 1097410) := by decide +kernel
private theorem ug_w17_7045_stage17_1 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w17_7045_stage17 rIL_ug_w17_7045_stage17 234 26 103 139825 1097410 = (536192, 7854127) := by decide +kernel
private theorem ug_w17_7045_stage17_2 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w17_7045_stage17 rIL_ug_w17_7045_stage17 234 26 77 536192 7854127 = (784492, 18137426) := by decide +kernel
private theorem ug_w17_7045_stage17_3 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w17_7045_stage17 rIL_ug_w17_7045_stage17 234 26 51 784492 18137426 = (875834, 24107341) := by decide +kernel
private theorem ug_w17_7045_stage17_4 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w17_7045_stage17 rIL_ug_w17_7045_stage17 234 26 25 875834 24107341 = (878729, 24355902) := by decide +kernel
private theorem ug_w17_7045_stage17_5 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w17_7045_stage17 rIL_ug_w17_7045_stage17 234 25 0 878729 24355902 = (878729, 24355902) := by decide +kernel
private theorem ug_w17_7045_stage17 : pluckerUGFast 97 29 29 12 126 5 = (878729, 24355902) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage17 root_ug_w17_7045_stage17 cm_ug_w17_7045_stage17 rl_ug_w17_7045_stage17
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage17_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage17_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage17_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage17_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage17_4]
  exact ug_w17_7045_stage17_5
private def cML_other_w17_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_other_w17_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_other_w17_7045_stage17 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_other_w17_7045_stage17 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_other_w17_7045_stage17 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_other_w17_7045_stage17 := by decide +kernel
private theorem rl_other_w17_7045_stage17 : buildRInf 12 234 200 1 = rIL_other_w17_7045_stage17 := by decide +kernel
private theorem other_w17_7045_stage17_0 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w17_7045_stage17 rIL_other_w17_7045_stage17 234 26 129 0 0 = (127722, 1896894) := by decide +kernel
private theorem other_w17_7045_stage17_1 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w17_7045_stage17 rIL_other_w17_7045_stage17 234 26 103 127722 1896894 = (473987, 10633551) := by decide +kernel
private theorem other_w17_7045_stage17_2 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w17_7045_stage17 rIL_other_w17_7045_stage17 234 26 77 473987 10633551 = (667947, 20371110) := by decide +kernel
private theorem other_w17_7045_stage17_3 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w17_7045_stage17 rIL_other_w17_7045_stage17 234 26 51 667947 20371110 = (711798, 23554169) := by decide +kernel
private theorem other_w17_7045_stage17_4 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w17_7045_stage17 rIL_other_w17_7045_stage17 234 26 25 711798 23554169 = (711798, 23554169) := by decide +kernel
private theorem other_w17_7045_stage17_5 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w17_7045_stage17 rIL_other_w17_7045_stage17 234 25 0 711798 23554169 = (711798, 23554169) := by decide +kernel
private theorem other_w17_7045_stage17 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage17 root_other_w17_7045_stage17 cm_other_w17_7045_stage17 rl_other_w17_7045_stage17
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage17_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage17_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage17_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage17_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage17_4]
  exact other_w17_7045_stage17_5
theorem w17_7045_stage17 : skewCheck 2751 2900 25000 12 ⟨71,97,29,29,12,5,121⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage17 rank_w17_7045_stage17 other_w17_7045_stage17 ug_w17_7045_stage17 (by decide +kernel)

private theorem stats_w17_7045_stage18 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w17_7045_stage18_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem rank_w17_7045_stage18_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
private theorem rank_w17_7045_stage18 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage18_0]
  exact rank_w17_7045_stage18_1
private def cML_ug_w17_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_ug_w17_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w17_7045_stage18 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_ug_w17_7045_stage18 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_ug_w17_7045_stage18 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_ug_w17_7045_stage18 := by decide +kernel
private theorem rl_ug_w17_7045_stage18 : buildRInf 5 238 200 1 = rIL_ug_w17_7045_stage18 := by decide +kernel
private theorem ug_w17_7045_stage18_0 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w17_7045_stage18 rIL_ug_w17_7045_stage18 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem ug_w17_7045_stage18_1 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w17_7045_stage18 rIL_ug_w17_7045_stage18 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem ug_w17_7045_stage18_2 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w17_7045_stage18 rIL_ug_w17_7045_stage18 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem ug_w17_7045_stage18_3 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w17_7045_stage18 rIL_ug_w17_7045_stage18 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem ug_w17_7045_stage18_4 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w17_7045_stage18 rIL_ug_w17_7045_stage18 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem ug_w17_7045_stage18_5 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w17_7045_stage18 rIL_ug_w17_7045_stage18 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
private theorem ug_w17_7045_stage18 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage18 root_ug_w17_7045_stage18 cm_ug_w17_7045_stage18 rl_ug_w17_7045_stage18
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage18_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage18_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage18_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage18_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage18_4]
  exact ug_w17_7045_stage18_5
private def cML_other_w17_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_other_w17_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_other_w17_7045_stage18 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_other_w17_7045_stage18 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_other_w17_7045_stage18 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_other_w17_7045_stage18 := by decide +kernel
private theorem rl_other_w17_7045_stage18 : buildRInf 13 238 200 1 = rIL_other_w17_7045_stage18 := by decide +kernel
private theorem other_w17_7045_stage18_0 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w17_7045_stage18 rIL_other_w17_7045_stage18 238 26 130 0 0 = (127722, 2024616) := by decide +kernel
private theorem other_w17_7045_stage18_1 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w17_7045_stage18 rIL_other_w17_7045_stage18 238 26 104 127722 2024616 = (479932, 11244060) := by decide +kernel
private theorem other_w17_7045_stage18_2 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w17_7045_stage18 rIL_other_w17_7045_stage18 238 26 78 479932 11244060 = (677506, 21350143) := by decide +kernel
private theorem other_w17_7045_stage18_3 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w17_7045_stage18 rIL_other_w17_7045_stage18 238 26 52 677506 21350143 = (722302, 24643746) := by decide +kernel
private theorem other_w17_7045_stage18_4 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w17_7045_stage18 rIL_other_w17_7045_stage18 238 26 26 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem other_w17_7045_stage18_5 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w17_7045_stage18 rIL_other_w17_7045_stage18 238 26 0 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem other_w17_7045_stage18 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage18 root_other_w17_7045_stage18 cm_other_w17_7045_stage18 rl_other_w17_7045_stage18
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage18_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage18_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage18_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage18_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage18_4]
  exact other_w17_7045_stage18_5
theorem w17_7045_stage18 : skewCheck 2751 2900 25000 13 ⟨72,98,29,29,13,5,128⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage18 rank_w17_7045_stage18 other_w17_7045_stage18 ug_w17_7045_stage18 (by decide +kernel)

private theorem stats_w17_7045_stage19 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w17_7045_stage19_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem rank_w17_7045_stage19_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
private theorem rank_w17_7045_stage19 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage19_0]
  exact rank_w17_7045_stage19_1
private def cML_ug_w17_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w17_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w17_7045_stage19 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_ug_w17_7045_stage19 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w17_7045_stage19 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_ug_w17_7045_stage19 := by decide +kernel
private theorem rl_ug_w17_7045_stage19 : buildRInf 5 221 200 1 = rIL_ug_w17_7045_stage19 := by decide +kernel
private theorem ug_w17_7045_stage19_0 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w17_7045_stage19 rIL_ug_w17_7045_stage19 221 26 123 0 0 = (132909, 1043370) := by decide +kernel
private theorem ug_w17_7045_stage19_1 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w17_7045_stage19 rIL_ug_w17_7045_stage19 221 26 97 132909 1043370 = (485261, 7263508) := by decide +kernel
private theorem ug_w17_7045_stage19_2 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w17_7045_stage19 rIL_ug_w17_7045_stage19 221 26 71 485261 7263508 = (694002, 16079419) := by decide +kernel
private theorem ug_w17_7045_stage19_3 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w17_7045_stage19 rIL_ug_w17_7045_stage19 221 26 45 694002 16079419 = (756948, 20197286) := by decide +kernel
private theorem ug_w17_7045_stage19_4 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w17_7045_stage19 rIL_ug_w17_7045_stage19 221 26 19 756948 20197286 = (757407, 20237011) := by decide +kernel
private theorem ug_w17_7045_stage19_5 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w17_7045_stage19 rIL_ug_w17_7045_stage19 221 19 0 757407 20237011 = (757407, 20237011) := by decide +kernel
private theorem ug_w17_7045_stage19 : pluckerUGFast 93 28 28 12 121 5 = (757407, 20237011) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage19 root_ug_w17_7045_stage19 cm_ug_w17_7045_stage19 rl_ug_w17_7045_stage19
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage19_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage19_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage19_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage19_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage19_4]
  exact ug_w17_7045_stage19_5
private def cML_other_w17_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w17_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w17_7045_stage19 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_other_w17_7045_stage19 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w17_7045_stage19 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_other_w17_7045_stage19 := by decide +kernel
private theorem rl_other_w17_7045_stage19 : buildRInf 12 221 200 1 = rIL_other_w17_7045_stage19 := by decide +kernel
private theorem other_w17_7045_stage19_0 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w17_7045_stage19 rIL_other_w17_7045_stage19 221 26 123 0 0 = (120806, 1794442) := by decide +kernel
private theorem other_w17_7045_stage19_1 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w17_7045_stage19 rIL_other_w17_7045_stage19 221 26 97 120806 1794442 = (425582, 9665473) := by decide +kernel
private theorem other_w17_7045_stage19_2 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w17_7045_stage19 rIL_other_w17_7045_stage19 221 26 71 425582 9665473 = (583727, 17700552) := by decide +kernel
private theorem other_w17_7045_stage19_3 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w17_7045_stage19 rIL_other_w17_7045_stage19 221 26 45 583727 17700552 = (608922, 19521246) := by decide +kernel
private theorem other_w17_7045_stage19_4 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w17_7045_stage19 rIL_other_w17_7045_stage19 221 26 19 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem other_w17_7045_stage19_5 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w17_7045_stage19 rIL_other_w17_7045_stage19 221 19 0 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem other_w17_7045_stage19 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage19 root_other_w17_7045_stage19 cm_other_w17_7045_stage19 rl_other_w17_7045_stage19
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage19_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage19_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage19_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage19_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage19_4]
  exact other_w17_7045_stage19_5
theorem w17_7045_stage19 : skewCheck 2751 2900 25000 12 ⟨68,93,28,28,12,5,137⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage19 rank_w17_7045_stage19 other_w17_7045_stage19 ug_w17_7045_stage19 (by decide +kernel)

private theorem stats_w17_7045_stage20 : triStatsFast 94 28 28 13 = (18144, 975576, 326697) := by decide +kernel
private theorem rank_w17_7045_stage20_0 : triRankChunk 69 28 28 13 70 25 0 = 242216 := by decide +kernel
private theorem rank_w17_7045_stage20_1 : triRankChunk 69 28 28 13 25 0 242216 = 370051 := by decide +kernel
private theorem rank_w17_7045_stage20 : triRankFastB 69 94 28 28 13 = 370051 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage20_0]
  exact rank_w17_7045_stage20_1
private def cML_ug_w17_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_ug_w17_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w17_7045_stage20 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_ug_w17_7045_stage20 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_ug_w17_7045_stage20 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_ug_w17_7045_stage20 := by decide +kernel
private theorem rl_ug_w17_7045_stage20 : buildRInf 5 224 200 1 = rIL_ug_w17_7045_stage20 := by decide +kernel
private theorem ug_w17_7045_stage20_0 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w17_7045_stage20 rIL_ug_w17_7045_stage20 224 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem ug_w17_7045_stage20_1 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w17_7045_stage20 rIL_ug_w17_7045_stage20 224 26 98 134638 1056880 = (497966, 7437644) := by decide +kernel
private theorem ug_w17_7045_stage20_2 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w17_7045_stage20 rIL_ug_w17_7045_stage20 224 26 72 497966 7437644 = (716002, 16628930) := by decide +kernel
private theorem ug_w17_7045_stage20_3 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w17_7045_stage20 rIL_ug_w17_7045_stage20 224 26 46 716002 16628930 = (785448, 21179315) := by decide +kernel
private theorem ug_w17_7045_stage20_4 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w17_7045_stage20 rIL_ug_w17_7045_stage20 224 26 20 785448 21179315 = (786257, 21249155) := by decide +kernel
private theorem ug_w17_7045_stage20_5 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w17_7045_stage20 rIL_ug_w17_7045_stage20 224 20 0 786257 21249155 = (786257, 21249155) := by decide +kernel
private theorem ug_w17_7045_stage20 : pluckerUGFast 94 28 28 13 122 5 = (786257, 21249155) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage20 root_ug_w17_7045_stage20 cm_ug_w17_7045_stage20 rl_ug_w17_7045_stage20
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage20_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage20_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage20_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage20_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage20_4]
  exact ug_w17_7045_stage20_5
private def cML_other_w17_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_other_w17_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_other_w17_7045_stage20 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_other_w17_7045_stage20 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_other_w17_7045_stage20 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_other_w17_7045_stage20 := by decide +kernel
private theorem rl_other_w17_7045_stage20 : buildRInf 13 224 200 1 = rIL_other_w17_7045_stage20 := by decide +kernel
private theorem other_w17_7045_stage20_0 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w17_7045_stage20 rIL_other_w17_7045_stage20 224 26 124 0 0 = (120806, 1915248) := by decide +kernel
private theorem other_w17_7045_stage20_1 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w17_7045_stage20 rIL_other_w17_7045_stage20 224 26 98 120806 1915248 = (429797, 10191205) := by decide +kernel
private theorem other_w17_7045_stage20_2 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w17_7045_stage20 rIL_other_w17_7045_stage20 224 26 72 429797 10191205 = (590295, 18499895) := by decide +kernel
private theorem other_w17_7045_stage20_3 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w17_7045_stage20 rIL_other_w17_7045_stage20 224 26 46 590295 18499895 = (615930, 20376650) := by decide +kernel
private theorem other_w17_7045_stage20_4 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w17_7045_stage20 rIL_other_w17_7045_stage20 224 26 20 615930 20376650 = (615930, 20376650) := by decide +kernel
private theorem other_w17_7045_stage20_5 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w17_7045_stage20 rIL_other_w17_7045_stage20 224 20 0 615930 20376650 = (615930, 20376650) := by decide +kernel
private theorem other_w17_7045_stage20 : pluckerUGFast 94 28 28 13 122 13 = (615930, 20376650) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage20 root_other_w17_7045_stage20 cm_other_w17_7045_stage20 rl_other_w17_7045_stage20
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage20_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage20_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage20_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage20_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage20_4]
  exact other_w17_7045_stage20_5
theorem w17_7045_stage20 : skewCheck 2751 2900 25000 13 ⟨69,94,28,28,13,5,148⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage20 rank_w17_7045_stage20 other_w17_7045_stage20 ug_w17_7045_stage20 (by decide +kernel)

private theorem stats_w17_7045_stage21 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w17_7045_stage21_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem rank_w17_7045_stage21_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
private theorem rank_w17_7045_stage21 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage21_0]
  exact rank_w17_7045_stage21_1
private def cML_ug_w17_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w17_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_ug_w17_7045_stage21 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_ug_w17_7045_stage21 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w17_7045_stage21 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_ug_w17_7045_stage21 := by decide +kernel
private theorem rl_ug_w17_7045_stage21 : buildRInf 5 192 200 1 = rIL_ug_w17_7045_stage21 := by decide +kernel
private theorem ug_w17_7045_stage21_0 : pluckerChunk 90 26 26 11 116 5 13 cML_ug_w17_7045_stage21 rIL_ug_w17_7045_stage21 192 26 116 0 0 = (127491, 1002385) := by decide +kernel
private theorem ug_w17_7045_stage21_1 : pluckerChunk 90 26 26 11 116 5 13 cML_ug_w17_7045_stage21 rIL_ug_w17_7045_stage21 192 26 90 127491 1002385 = (416831, 6568764) := by decide +kernel
private theorem ug_w17_7045_stage21_2 : pluckerChunk 90 26 26 11 116 5 13 cML_ug_w17_7045_stage21 rIL_ug_w17_7045_stage21 192 26 64 416831 6568764 = (577615, 13671028) := by decide +kernel
private theorem ug_w17_7045_stage21_3 : pluckerChunk 90 26 26 11 116 5 13 cML_ug_w17_7045_stage21 rIL_ug_w17_7045_stage21 192 26 38 577615 13671028 = (615387, 16178596) := by decide +kernel
private theorem ug_w17_7045_stage21_4 : pluckerChunk 90 26 26 11 116 5 13 cML_ug_w17_7045_stage21 rIL_ug_w17_7045_stage21 192 26 12 615387 16178596 = (615387, 16178596) := by decide +kernel
private theorem ug_w17_7045_stage21_5 : pluckerChunk 90 26 26 11 116 5 13 cML_ug_w17_7045_stage21 rIL_ug_w17_7045_stage21 192 12 0 615387 16178596 = (615387, 16178596) := by decide +kernel
private theorem ug_w17_7045_stage21 : pluckerUGFast 90 26 26 11 116 5 = (615387, 16178596) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage21 root_ug_w17_7045_stage21 cm_ug_w17_7045_stage21 rl_ug_w17_7045_stage21
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage21_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage21_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage21_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage21_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage21_4]
  exact ug_w17_7045_stage21_5
private def cML_other_w17_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w17_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182]
private theorem cMF_other_w17_7045_stage21 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_other_w17_7045_stage21 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w17_7045_stage21 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_other_w17_7045_stage21 := by decide +kernel
private theorem rl_other_w17_7045_stage21 : buildRInf 11 192 200 1 = rIL_other_w17_7045_stage21 := by decide +kernel
private theorem other_w17_7045_stage21_0 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w17_7045_stage21 rIL_other_w17_7045_stage21 192 26 116 0 0 = (117135, 1624165) := by decide +kernel
private theorem other_w17_7045_stage21_1 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w17_7045_stage21 rIL_other_w17_7045_stage21 192 26 90 117135 1624165 = (370473, 8291668) := by decide +kernel
private theorem other_w17_7045_stage21_2 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w17_7045_stage21 rIL_other_w17_7045_stage21 192 26 64 370473 8291668 = (494025, 14634394) := by decide +kernel
private theorem other_w17_7045_stage21_3 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w17_7045_stage21 rIL_other_w17_7045_stage21 192 26 38 494025 14634394 = (508714, 15694876) := by decide +kernel
private theorem other_w17_7045_stage21_4 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w17_7045_stage21 rIL_other_w17_7045_stage21 192 26 12 508714 15694876 = (508714, 15694876) := by decide +kernel
private theorem other_w17_7045_stage21_5 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w17_7045_stage21 rIL_other_w17_7045_stage21 192 12 0 508714 15694876 = (508714, 15694876) := by decide +kernel
private theorem other_w17_7045_stage21 : pluckerUGFast 90 26 26 11 116 11 = (508714, 15694876) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage21 root_other_w17_7045_stage21 cm_other_w17_7045_stage21 rl_other_w17_7045_stage21
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage21_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage21_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage21_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage21_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage21_4]
  exact other_w17_7045_stage21_5
theorem w17_7045_stage21 : skewCheck 2751 2900 25000 11 ⟨66,90,26,26,11,5,155⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage21 rank_w17_7045_stage21 other_w17_7045_stage21 ug_w17_7045_stage21 (by decide +kernel)

private theorem stats_w17_7045_stage22 : triStatsFast 90 27 27 12 = (16120, 830544, 278798) := by decide +kernel
private theorem rank_w17_7045_stage22_0 : triRankChunk 66 27 27 12 70 21 0 = 230948 := by decide +kernel
private theorem rank_w17_7045_stage22_1 : triRankChunk 66 27 27 12 21 0 230948 = 313894 := by decide +kernel
private theorem rank_w17_7045_stage22 : triRankFastB 66 90 27 27 12 = 313894 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage22_0]
  exact rank_w17_7045_stage22_1
private def cML_ug_w17_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_ug_w17_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195]
private theorem cMF_ug_w17_7045_stage22 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_ug_w17_7045_stage22 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_ug_w17_7045_stage22 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_ug_w17_7045_stage22 := by decide +kernel
private theorem rl_ug_w17_7045_stage22 : buildRInf 4 208 200 1 = rIL_ug_w17_7045_stage22 := by decide +kernel
private theorem ug_w17_7045_stage22_0 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w17_7045_stage22 rIL_ug_w17_7045_stage22 208 26 118 0 0 = (129451, 886899) := by decide +kernel
private theorem ug_w17_7045_stage22_1 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w17_7045_stage22 rIL_ug_w17_7045_stage22 208 26 92 129451 886899 = (452550, 6354289) := by decide +kernel
private theorem ug_w17_7045_stage22_2 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w17_7045_stage22 rIL_ug_w17_7045_stage22 208 26 66 452550 6354289 = (638970, 14082295) := by decide +kernel
private theorem ug_w17_7045_stage22_3 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w17_7045_stage22 rIL_ug_w17_7045_stage22 208 26 40 638970 14082295 = (689978, 17356955) := by decide +kernel
private theorem ug_w17_7045_stage22_4 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w17_7045_stage22 rIL_ug_w17_7045_stage22 208 26 14 689978 17356955 = (690115, 17368687) := by decide +kernel
private theorem ug_w17_7045_stage22_5 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w17_7045_stage22 rIL_ug_w17_7045_stage22 208 14 0 690115 17368687 = (690115, 17368687) := by decide +kernel
private theorem ug_w17_7045_stage22 : pluckerUGFast 90 27 27 12 117 4 = (690115, 17368687) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage22 root_ug_w17_7045_stage22 cm_ug_w17_7045_stage22 rl_ug_w17_7045_stage22
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage22_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage22_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage22_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage22_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage22_4]
  exact ug_w17_7045_stage22_5
private def cML_other_w17_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_other_w17_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w17_7045_stage22 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_other_w17_7045_stage22 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_other_w17_7045_stage22 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_other_w17_7045_stage22 := by decide +kernel
private theorem rl_other_w17_7045_stage22 : buildRInf 12 208 200 1 = rIL_other_w17_7045_stage22 := by decide +kernel
private theorem other_w17_7045_stage22_0 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w17_7045_stage22 rIL_other_w17_7045_stage22 208 26 118 0 0 = (115619, 1717603) := by decide +kernel
private theorem other_w17_7045_stage22_1 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w17_7045_stage22 rIL_other_w17_7045_stage22 208 26 92 115619 1717603 = (385971, 8878142) := by decide +kernel
private theorem other_w17_7045_stage22_2 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w17_7045_stage22 rIL_other_w17_7045_stage22 208 26 66 385971 8878142 = (516569, 15593005) := by decide +kernel
private theorem other_w17_7045_stage22_3 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w17_7045_stage22 rIL_other_w17_7045_stage22 208 26 40 516569 15593005 = (531141, 16646422) := by decide +kernel
private theorem other_w17_7045_stage22_4 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w17_7045_stage22 rIL_other_w17_7045_stage22 208 26 14 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w17_7045_stage22_5 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w17_7045_stage22 rIL_other_w17_7045_stage22 208 14 0 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w17_7045_stage22 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage22 root_other_w17_7045_stage22 cm_other_w17_7045_stage22 rl_other_w17_7045_stage22
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage22_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage22_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage22_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage22_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage22_4]
  exact other_w17_7045_stage22_5
theorem w17_7045_stage22 : skewCheck 2751 2900 25000 12 ⟨66,90,27,27,12,4,128⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage22 rank_w17_7045_stage22 other_w17_7045_stage22 ug_w17_7045_stage22 (by decide +kernel)

private theorem stats_w17_7045_stage23 : triStatsFast 94 28 28 14 = (18225, 979950, 328965) := by decide +kernel
private theorem rank_w17_7045_stage23_0 : triRankChunk 69 28 28 14 70 25 0 = 243311 := by decide +kernel
private theorem rank_w17_7045_stage23_1 : triRankChunk 69 28 28 14 25 0 243311 = 371696 := by decide +kernel
private theorem rank_w17_7045_stage23 : triRankFastB 69 94 28 28 14 = 371696 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage23_0]
  exact rank_w17_7045_stage23_1
private def cML_ug_w17_7045_stage23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 134, 147, 159, 170, 180, 189, 197, 204, 210, 215, 219, 222, 224]
private def rIL_ug_w17_7045_stage23 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem cMF_ug_w17_7045_stage23 : cFastB 28 28 14 122 28 28 = 225 := by decide +kernel
private theorem root_ug_w17_7045_stage23 : Nat.sqrt 225 = 15 := by decide +kernel
private theorem cm_ug_w17_7045_stage23 : buildCMid 28 28 14 122 (nmin (94 + 1) 28) 0 = cML_ug_w17_7045_stage23 := by decide +kernel
private theorem rl_ug_w17_7045_stage23 : buildRInf 4 225 200 1 = rIL_ug_w17_7045_stage23 := by decide +kernel
private theorem ug_w17_7045_stage23_0 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w17_7045_stage23 rIL_ug_w17_7045_stage23 225 26 124 0 0 = (136367, 934023) := by decide +kernel
private theorem ug_w17_7045_stage23_1 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w17_7045_stage23 rIL_ug_w17_7045_stage23 225 26 98 136367 934023 = (509755, 6957710) := by decide +kernel
private theorem ug_w17_7045_stage23_2 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w17_7045_stage23 rIL_ug_w17_7045_stage23 225 26 72 509755 6957710 = (738750, 16221770) := by decide +kernel
private theorem ug_w17_7045_stage23_3 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w17_7045_stage23 rIL_ug_w17_7045_stage23 225 26 46 738750 16221770 = (817716, 21280433) := by decide +kernel
private theorem ug_w17_7045_stage23_4 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w17_7045_stage23 rIL_ug_w17_7045_stage23 225 26 20 817716 21280433 = (819470, 21428407) := by decide +kernel
private theorem ug_w17_7045_stage23_5 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w17_7045_stage23 rIL_ug_w17_7045_stage23 225 20 0 819470 21428407 = (819470, 21428407) := by decide +kernel
private theorem ug_w17_7045_stage23 : pluckerUGFast 94 28 28 14 122 4 = (819470, 21428407) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage23 root_ug_w17_7045_stage23 cm_ug_w17_7045_stage23 rl_ug_w17_7045_stage23
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage23_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage23_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage23_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage23_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage23_4]
  exact ug_w17_7045_stage23_5
private def cML_other_w17_7045_stage23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 134, 147, 159, 170, 180, 189, 197, 204, 210, 215, 219, 222, 224]
private def rIL_other_w17_7045_stage23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_other_w17_7045_stage23 : cFastB 28 28 14 122 28 28 = 225 := by decide +kernel
private theorem root_other_w17_7045_stage23 : Nat.sqrt 225 = 15 := by decide +kernel
private theorem cm_other_w17_7045_stage23 : buildCMid 28 28 14 122 (nmin (94 + 1) 28) 0 = cML_other_w17_7045_stage23 := by decide +kernel
private theorem rl_other_w17_7045_stage23 : buildRInf 14 225 200 1 = rIL_other_w17_7045_stage23 := by decide +kernel
private theorem other_w17_7045_stage23_0 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w17_7045_stage23 rIL_other_w17_7045_stage23 225 26 124 0 0 = (119077, 2006983) := by decide +kernel
private theorem other_w17_7045_stage23_1 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w17_7045_stage23 rIL_other_w17_7045_stage23 225 26 98 119077 2006983 = (423534, 10461473) := by decide +kernel
private theorem other_w17_7045_stage23_2 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w17_7045_stage23 rIL_other_w17_7045_stage23 225 26 72 423534 10461473 = (578897, 18649965) := by decide +kernel
private theorem other_w17_7045_stage23_3 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w17_7045_stage23 rIL_other_w17_7045_stage23 225 26 46 578897 18649965 = (601463, 20319421) := by decide +kernel
private theorem other_w17_7045_stage23_4 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w17_7045_stage23 rIL_other_w17_7045_stage23 225 26 20 601463 20319421 = (601463, 20319421) := by decide +kernel
private theorem other_w17_7045_stage23_5 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w17_7045_stage23 rIL_other_w17_7045_stage23 225 20 0 601463 20319421 = (601463, 20319421) := by decide +kernel
private theorem other_w17_7045_stage23 : pluckerUGFast 94 28 28 14 122 14 = (601463, 20319421) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage23 root_other_w17_7045_stage23 cm_other_w17_7045_stage23 rl_other_w17_7045_stage23
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage23_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage23_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage23_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage23_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage23_4]
  exact other_w17_7045_stage23_5
theorem w17_7045_stage23 : skewCheck 2751 2900 25000 14 ⟨69,94,28,28,14,4,137⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage23 rank_w17_7045_stage23 other_w17_7045_stage23 ug_w17_7045_stage23 (by decide +kernel)

private theorem stats_w17_7045_stage24 : triStatsFast 89 26 26 12 = (15015, 762580, 250887) := by decide +kernel
private theorem rank_w17_7045_stage24_0 : triRankChunk 65 26 26 12 70 20 0 = 215208 := by decide +kernel
private theorem rank_w17_7045_stage24_1 : triRankChunk 65 26 26 12 20 0 215208 = 287728 := by decide +kernel
private theorem rank_w17_7045_stage24 : triRankFastB 65 89 26 26 12 = 287728 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage24_0]
  exact rank_w17_7045_stage24_1
private def cML_ug_w17_7045_stage24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_ug_w17_7045_stage24 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w17_7045_stage24 : cFastB 26 26 12 115 26 26 = 195 := by decide +kernel
private theorem root_ug_w17_7045_stage24 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_ug_w17_7045_stage24 : buildCMid 26 26 12 115 (nmin (89 + 1) 26) 0 = cML_ug_w17_7045_stage24 := by decide +kernel
private theorem rl_ug_w17_7045_stage24 : buildRInf 4 195 200 1 = rIL_ug_w17_7045_stage24 := by decide +kernel
private theorem ug_w17_7045_stage24_0 : pluckerChunk 89 26 26 12 115 4 13 cML_ug_w17_7045_stage24 rIL_ug_w17_7045_stage24 195 26 115 0 0 = (127722, 875118) := by decide +kernel
private theorem ug_w17_7045_stage24_1 : pluckerChunk 89 26 26 12 115 4 13 cML_ug_w17_7045_stage24 rIL_ug_w17_7045_stage24 195 26 89 127722 875118 = (424510, 6123313) := by decide +kernel
private theorem ug_w17_7045_stage24_2 : pluckerChunk 89 26 26 12 115 4 13 cML_ug_w17_7045_stage24 rIL_ug_w17_7045_stage24 195 26 63 424510 6123313 = (591495, 13206103) := by decide +kernel
private theorem ug_w17_7045_stage24_3 : pluckerChunk 89 26 26 12 115 4 13 cML_ug_w17_7045_stage24 rIL_ug_w17_7045_stage24 195 26 37 591495 13206103 = (632985, 15893326) := by decide +kernel
private theorem ug_w17_7045_stage24_4 : pluckerChunk 89 26 26 12 115 4 13 cML_ug_w17_7045_stage24 rIL_ug_w17_7045_stage24 195 26 11 632985 15893326 = (633000, 15894631) := by decide +kernel
private theorem ug_w17_7045_stage24_5 : pluckerChunk 89 26 26 12 115 4 13 cML_ug_w17_7045_stage24 rIL_ug_w17_7045_stage24 195 11 0 633000 15894631 = (633000, 15894631) := by decide +kernel
private theorem ug_w17_7045_stage24 : pluckerUGFast 89 26 26 12 115 4 = (633000, 15894631) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage24 root_ug_w17_7045_stage24 cm_ug_w17_7045_stage24 rl_ug_w17_7045_stage24
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage24_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage24_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage24_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage24_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage24_4]
  exact ug_w17_7045_stage24_5
private def cML_other_w17_7045_stage24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_other_w17_7045_stage24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_other_w17_7045_stage24 : cFastB 26 26 12 115 26 26 = 195 := by decide +kernel
private theorem root_other_w17_7045_stage24 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_other_w17_7045_stage24 : buildCMid 26 26 12 115 (nmin (89 + 1) 26) 0 = cML_other_w17_7045_stage24 := by decide +kernel
private theorem rl_other_w17_7045_stage24 : buildRInf 12 195 200 1 = rIL_other_w17_7045_stage24 := by decide +kernel
private theorem other_w17_7045_stage24_0 : pluckerChunk 89 26 26 12 115 12 13 cML_other_w17_7045_stage24 rIL_other_w17_7045_stage24 195 26 115 0 0 = (113890, 1691990) := by decide +kernel
private theorem other_w17_7045_stage24_1 : pluckerChunk 89 26 26 12 115 12 13 cML_other_w17_7045_stage24 rIL_other_w17_7045_stage24 195 26 89 113890 1691990 = (361259, 8428546) := by decide +kernel
private theorem other_w17_7045_stage24_2 : pluckerChunk 89 26 26 12 115 12 13 cML_other_w17_7045_stage24 rIL_other_w17_7045_stage24 195 26 63 361259 8428546 = (476790, 14450790) := by decide +kernel
private theorem other_w17_7045_stage24_3 : pluckerChunk 89 26 26 12 115 12 13 cML_other_w17_7045_stage24 rIL_other_w17_7045_stage24 195 26 37 476790 14450790 = (487571, 15235105) := by decide +kernel
private theorem other_w17_7045_stage24_4 : pluckerChunk 89 26 26 12 115 12 13 cML_other_w17_7045_stage24 rIL_other_w17_7045_stage24 195 26 11 487571 15235105 = (487571, 15235105) := by decide +kernel
private theorem other_w17_7045_stage24_5 : pluckerChunk 89 26 26 12 115 12 13 cML_other_w17_7045_stage24 rIL_other_w17_7045_stage24 195 11 0 487571 15235105 = (487571, 15235105) := by decide +kernel
private theorem other_w17_7045_stage24 : pluckerUGFast 89 26 26 12 115 12 = (487571, 15235105) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage24 root_other_w17_7045_stage24 cm_other_w17_7045_stage24 rl_other_w17_7045_stage24
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage24_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage24_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage24_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage24_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage24_4]
  exact other_w17_7045_stage24_5
theorem w17_7045_stage24 : skewCheck 2751 2900 25000 12 ⟨65,89,26,26,12,4,142⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage24 rank_w17_7045_stage24 other_w17_7045_stage24 ug_w17_7045_stage24 (by decide +kernel)

private theorem stats_w17_7045_stage25 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w17_7045_stage25_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem rank_w17_7045_stage25_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem rank_w17_7045_stage25 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage25_0]
  exact rank_w17_7045_stage25_1
private def cML_ug_w17_7045_stage25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w17_7045_stage25 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w17_7045_stage25 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_ug_w17_7045_stage25 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w17_7045_stage25 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_ug_w17_7045_stage25 := by decide +kernel
private theorem rl_ug_w17_7045_stage25 : buildRInf 4 192 200 1 = rIL_ug_w17_7045_stage25 := by decide +kernel
private theorem ug_w17_7045_stage25_0 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w17_7045_stage25 rIL_ug_w17_7045_stage25 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem ug_w17_7045_stage25_1 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w17_7045_stage25 rIL_ug_w17_7045_stage25 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem ug_w17_7045_stage25_2 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w17_7045_stage25 rIL_ug_w17_7045_stage25 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem ug_w17_7045_stage25_3 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w17_7045_stage25 rIL_ug_w17_7045_stage25 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem ug_w17_7045_stage25_4 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w17_7045_stage25 rIL_ug_w17_7045_stage25 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem ug_w17_7045_stage25_5 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w17_7045_stage25 rIL_ug_w17_7045_stage25 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
private theorem ug_w17_7045_stage25 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage25 root_ug_w17_7045_stage25 cm_ug_w17_7045_stage25 rl_ug_w17_7045_stage25
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage25_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage25_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage25_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage25_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage25_4]
  exact ug_w17_7045_stage25_5
private def cML_other_w17_7045_stage25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w17_7045_stage25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_other_w17_7045_stage25 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_other_w17_7045_stage25 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w17_7045_stage25 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_other_w17_7045_stage25 := by decide +kernel
private theorem rl_other_w17_7045_stage25 : buildRInf 12 192 200 1 = rIL_other_w17_7045_stage25 := by decide +kernel
private theorem other_w17_7045_stage25_0 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w17_7045_stage25 rIL_other_w17_7045_stage25 192 26 115 0 0 = (113683, 1690126) := by decide +kernel
private theorem other_w17_7045_stage25_1 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w17_7045_stage25 rIL_other_w17_7045_stage25 192 26 89 113683 1690126 = (356797, 8334432) := by decide +kernel
private theorem other_w17_7045_stage25_2 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w17_7045_stage25 rIL_other_w17_7045_stage25 192 26 63 356797 8334432 = (470105, 14252052) := by decide +kernel
private theorem other_w17_7045_stage25_3 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w17_7045_stage25 rIL_other_w17_7045_stage25 192 26 37 470105 14252052 = (480526, 15011439) := by decide +kernel
private theorem other_w17_7045_stage25_4 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w17_7045_stage25 rIL_other_w17_7045_stage25 192 26 11 480526 15011439 = (480526, 15011439) := by decide +kernel
private theorem other_w17_7045_stage25_5 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w17_7045_stage25 rIL_other_w17_7045_stage25 192 11 0 480526 15011439 = (480526, 15011439) := by decide +kernel
private theorem other_w17_7045_stage25 : pluckerUGFast 89 26 26 11 115 12 = (480526, 15011439) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage25 root_other_w17_7045_stage25 cm_other_w17_7045_stage25 rl_other_w17_7045_stage25
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage25_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage25_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage25_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage25_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage25_4]
  exact other_w17_7045_stage25_5
theorem w17_7045_stage25 : skewCheck 2751 2900 25000 12 ⟨65,89,26,26,11,4,145⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage25 rank_w17_7045_stage25 other_w17_7045_stage25 ug_w17_7045_stage25 (by decide +kernel)

private theorem stats_w17_7045_stage26 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w17_7045_stage26_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem rank_w17_7045_stage26_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
private theorem rank_w17_7045_stage26 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage26_0]
  exact rank_w17_7045_stage26_1
private def cML_ug_w17_7045_stage26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_ug_w17_7045_stage26 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_ug_w17_7045_stage26 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_ug_w17_7045_stage26 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_ug_w17_7045_stage26 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_ug_w17_7045_stage26 := by decide +kernel
private theorem rl_ug_w17_7045_stage26 : buildRInf 4 180 200 1 = rIL_ug_w17_7045_stage26 := by decide +kernel
private theorem ug_w17_7045_stage26_0 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w17_7045_stage26 rIL_ug_w17_7045_stage26 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem ug_w17_7045_stage26_1 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w17_7045_stage26 rIL_ug_w17_7045_stage26 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem ug_w17_7045_stage26_2 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w17_7045_stage26 rIL_ug_w17_7045_stage26 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem ug_w17_7045_stage26_3 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w17_7045_stage26 rIL_ug_w17_7045_stage26 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem ug_w17_7045_stage26_4 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w17_7045_stage26 rIL_ug_w17_7045_stage26 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w17_7045_stage26_5 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w17_7045_stage26 rIL_ug_w17_7045_stage26 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w17_7045_stage26 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage26 root_ug_w17_7045_stage26 cm_ug_w17_7045_stage26 rl_ug_w17_7045_stage26
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage26_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage26_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage26_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage26_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage26_4]
  exact ug_w17_7045_stage26_5
private def cML_other_w17_7045_stage26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_other_w17_7045_stage26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_other_w17_7045_stage26 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_other_w17_7045_stage26 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_other_w17_7045_stage26 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_other_w17_7045_stage26 := by decide +kernel
private theorem rl_other_w17_7045_stage26 : buildRInf 11 180 200 1 = rIL_other_w17_7045_stage26 := by decide +kernel
private theorem other_w17_7045_stage26_0 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w17_7045_stage26 rIL_other_w17_7045_stage26 180 26 110 0 0 = (110231, 1528721) := by decide +kernel
private theorem other_w17_7045_stage26_1 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w17_7045_stage26 rIL_other_w17_7045_stage26 180 26 84 110231 1528721 = (327284, 7407390) := by decide +kernel
private theorem other_w17_7045_stage26_2 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w17_7045_stage26 rIL_other_w17_7045_stage26 180 26 58 327284 7407390 = (422657, 12344237) := by decide +kernel
private theorem other_w17_7045_stage26_3 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w17_7045_stage26 rIL_other_w17_7045_stage26 180 26 32 422657 12344237 = (428787, 12786498) := by decide +kernel
private theorem other_w17_7045_stage26_4 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w17_7045_stage26 rIL_other_w17_7045_stage26 180 26 6 428787 12786498 = (428787, 12786498) := by decide +kernel
private theorem other_w17_7045_stage26_5 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w17_7045_stage26 rIL_other_w17_7045_stage26 180 6 0 428787 12786498 = (428787, 12786498) := by decide +kernel
private theorem other_w17_7045_stage26 : pluckerUGFast 86 25 25 11 111 11 = (428787, 12786498) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage26 root_other_w17_7045_stage26 cm_other_w17_7045_stage26 rl_other_w17_7045_stage26
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage26_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage26_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage26_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage26_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage26_4]
  exact other_w17_7045_stage26_5
theorem w17_7045_stage26 : skewCheck 2751 2900 25000 11 ⟨63,86,25,25,11,4,149⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage26 rank_w17_7045_stage26 other_w17_7045_stage26 ug_w17_7045_stage26 (by decide +kernel)

private theorem stats_w17_7045_stage27 : triStatsFast 86 26 26 12 = (14430, 711100, 240864) := by decide +kernel
private theorem rank_w17_7045_stage27_0 : triRankChunk 63 26 26 12 70 17 0 = 219365 := by decide +kernel
private theorem rank_w17_7045_stage27_1 : triRankChunk 63 26 26 12 17 0 219365 = 267640 := by decide +kernel
private theorem rank_w17_7045_stage27 : triRankFastB 63 86 26 26 12 = 267640 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage27_0]
  exact rank_w17_7045_stage27_1
private def cML_ug_w17_7045_stage27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_ug_w17_7045_stage27 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w17_7045_stage27 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem root_ug_w17_7045_stage27 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_ug_w17_7045_stage27 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_ug_w17_7045_stage27 := by decide +kernel
private theorem rl_ug_w17_7045_stage27 : buildRInf 4 195 200 1 = rIL_ug_w17_7045_stage27 := by decide +kernel
private theorem ug_w17_7045_stage27_0 : pluckerChunk 86 26 26 12 112 4 13 cML_ug_w17_7045_stage27 rIL_ug_w17_7045_stage27 195 26 112 0 0 = (122535, 839775) := by decide +kernel
private theorem ug_w17_7045_stage27_1 : pluckerChunk 86 26 26 12 112 4 13 cML_ug_w17_7045_stage27 rIL_ug_w17_7045_stage27 195 26 86 122535 839775 = (404113, 5807164) := by decide +kernel
private theorem ug_w17_7045_stage27_2 : pluckerChunk 86 26 26 12 112 4 13 cML_ug_w17_7045_stage27 rIL_ug_w17_7045_stage27 195 26 60 404113 5807164 = (555888, 12219739) := by decide +kernel
private theorem ug_w17_7045_stage27_3 : pluckerChunk 86 26 26 12 112 4 13 cML_ug_w17_7045_stage27 rIL_ug_w17_7045_stage27 195 26 34 555888 12219739 = (586608, 14183737) := by decide +kernel
private theorem ug_w17_7045_stage27_4 : pluckerChunk 86 26 26 12 112 4 13 cML_ug_w17_7045_stage27 rIL_ug_w17_7045_stage27 195 26 8 586608 14183737 = (586608, 14183737) := by decide +kernel
private theorem ug_w17_7045_stage27_5 : pluckerChunk 86 26 26 12 112 4 13 cML_ug_w17_7045_stage27 rIL_ug_w17_7045_stage27 195 8 0 586608 14183737 = (586608, 14183737) := by decide +kernel
private theorem ug_w17_7045_stage27 : pluckerUGFast 86 26 26 12 112 4 = (586608, 14183737) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage27 root_ug_w17_7045_stage27 cm_ug_w17_7045_stage27 rl_ug_w17_7045_stage27
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage27_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage27_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage27_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage27_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage27_4]
  exact ug_w17_7045_stage27_5
private def cML_other_w17_7045_stage27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_other_w17_7045_stage27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_other_w17_7045_stage27 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem root_other_w17_7045_stage27 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_other_w17_7045_stage27 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_other_w17_7045_stage27 := by decide +kernel
private theorem rl_other_w17_7045_stage27 : buildRInf 12 195 200 1 = rIL_other_w17_7045_stage27 := by decide +kernel
private theorem other_w17_7045_stage27_0 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w17_7045_stage27 rIL_other_w17_7045_stage27 195 26 112 0 0 = (108703, 1615151) := by decide +kernel
private theorem other_w17_7045_stage27_1 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w17_7045_stage27 rIL_other_w17_7045_stage27 195 26 86 108703 1615151 = (340862, 7922644) := by decide +kernel
private theorem other_w17_7045_stage27_2 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w17_7045_stage27 rIL_other_w17_7045_stage27 195 26 60 340862 7922644 = (441199, 13121263) := by decide +kernel
private theorem other_w17_7045_stage27_3 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w17_7045_stage27 rIL_other_w17_7045_stage27 195 26 34 441199 13121263 = (447116, 13549000) := by decide +kernel
private theorem other_w17_7045_stage27_4 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w17_7045_stage27 rIL_other_w17_7045_stage27 195 26 8 447116 13549000 = (447116, 13549000) := by decide +kernel
private theorem other_w17_7045_stage27_5 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w17_7045_stage27 rIL_other_w17_7045_stage27 195 8 0 447116 13549000 = (447116, 13549000) := by decide +kernel
private theorem other_w17_7045_stage27 : pluckerUGFast 86 26 26 12 112 12 = (447116, 13549000) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage27 root_other_w17_7045_stage27 cm_other_w17_7045_stage27 rl_other_w17_7045_stage27
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage27_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage27_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage27_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage27_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage27_4]
  exact other_w17_7045_stage27_5
theorem w17_7045_stage27 : skewCheck 2751 2900 25000 12 ⟨63,86,26,26,12,4,155⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage27 rank_w17_7045_stage27 other_w17_7045_stage27 ug_w17_7045_stage27 (by decide +kernel)

private theorem stats_w17_7045_stage28 : triStatsFast 89 26 26 13 = (15092, 766507, 252889) := by decide +kernel
private theorem rank_w17_7045_stage28_0 : triRankChunk 65 26 26 13 70 20 0 = 216334 := by decide +kernel
private theorem rank_w17_7045_stage28_1 : triRankChunk 65 26 26 13 20 0 216334 = 289197 := by decide +kernel
private theorem rank_w17_7045_stage28 : triRankFastB 65 89 26 26 13 = 289197 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage28_0]
  exact rank_w17_7045_stage28_1
private def cML_ug_w17_7045_stage28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_ug_w17_7045_stage28 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195]
private theorem cMF_ug_w17_7045_stage28 : cFastB 26 26 13 115 26 26 = 196 := by decide +kernel
private theorem root_ug_w17_7045_stage28 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem cm_ug_w17_7045_stage28 : buildCMid 26 26 13 115 (nmin (89 + 1) 26) 0 = cML_ug_w17_7045_stage28 := by decide +kernel
private theorem rl_ug_w17_7045_stage28 : buildRInf 4 196 200 1 = rIL_ug_w17_7045_stage28 := by decide +kernel
private theorem ug_w17_7045_stage28_0 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w17_7045_stage28 rIL_ug_w17_7045_stage28 196 26 115 0 0 = (127722, 875118) := by decide +kernel
private theorem ug_w17_7045_stage28_1 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w17_7045_stage28 rIL_ug_w17_7045_stage28 196 26 89 127722 875118 = (426237, 6141271) := by decide +kernel
private theorem ug_w17_7045_stage28_2 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w17_7045_stage28 rIL_ug_w17_7045_stage28 196 26 63 426237 6141271 = (594301, 13261839) := by decide +kernel
private theorem ug_w17_7045_stage28_3 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w17_7045_stage28 rIL_ug_w17_7045_stage28 196 26 37 594301 13261839 = (636194, 15973306) := by decide +kernel
private theorem ug_w17_7045_stage28_4 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w17_7045_stage28 rIL_ug_w17_7045_stage28 196 26 11 636194 15973306 = (636212, 15974871) := by decide +kernel
private theorem ug_w17_7045_stage28_5 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w17_7045_stage28 rIL_ug_w17_7045_stage28 196 11 0 636212 15974871 = (636212, 15974871) := by decide +kernel
private theorem ug_w17_7045_stage28 : pluckerUGFast 89 26 26 13 115 4 = (636212, 15974871) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage28 root_ug_w17_7045_stage28 cm_ug_w17_7045_stage28 rl_ug_w17_7045_stage28
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage28_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage28_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage28_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage28_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage28_4]
  exact ug_w17_7045_stage28_5
private def cML_other_w17_7045_stage28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_other_w17_7045_stage28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_other_w17_7045_stage28 : cFastB 26 26 13 115 26 26 = 196 := by decide +kernel
private theorem root_other_w17_7045_stage28 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem cm_other_w17_7045_stage28 : buildCMid 26 26 13 115 (nmin (89 + 1) 26) 0 = cML_other_w17_7045_stage28 := by decide +kernel
private theorem rl_other_w17_7045_stage28 : buildRInf 13 196 200 1 = rIL_other_w17_7045_stage28 := by decide +kernel
private theorem other_w17_7045_stage28_0 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w17_7045_stage28 rIL_other_w17_7045_stage28 196 26 115 0 0 = (112161, 1778538) := by decide +kernel
private theorem other_w17_7045_stage28_1 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w17_7045_stage28 rIL_other_w17_7045_stage28 196 26 89 112161 1778538 = (355707, 8649052) := by decide +kernel
private theorem other_w17_7045_stage28_2 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w17_7045_stage28 rIL_other_w17_7045_stage28 196 26 63 355707 8649052 = (466728, 14536799) := by decide +kernel
private theorem other_w17_7045_stage28_3 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w17_7045_stage28 rIL_other_w17_7045_stage28 196 26 37 466728 14536799 = (475722, 15198513) := by decide +kernel
private theorem other_w17_7045_stage28_4 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w17_7045_stage28 rIL_other_w17_7045_stage28 196 26 11 475722 15198513 = (475722, 15198513) := by decide +kernel
private theorem other_w17_7045_stage28_5 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w17_7045_stage28 rIL_other_w17_7045_stage28 196 11 0 475722 15198513 = (475722, 15198513) := by decide +kernel
private theorem other_w17_7045_stage28 : pluckerUGFast 89 26 26 13 115 13 = (475722, 15198513) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage28 root_other_w17_7045_stage28 cm_other_w17_7045_stage28 rl_other_w17_7045_stage28
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage28_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage28_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage28_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage28_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage28_4]
  exact other_w17_7045_stage28_5
theorem w17_7045_stage28 : skewCheck 2751 2900 25000 13 ⟨65,89,26,26,13,4,163⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage28 rank_w17_7045_stage28 other_w17_7045_stage28 ug_w17_7045_stage28 (by decide +kernel)

private theorem stats_w17_7045_stage29 : triStatsFast 86 25 25 12 = (13559, 665028, 218218) := by decide +kernel
private theorem rank_w17_7045_stage29_0 : triRankChunk 63 25 25 12 70 17 0 = 205172 := by decide +kernel
private theorem rank_w17_7045_stage29_1 : triRankChunk 63 25 25 12 17 0 205172 = 253161 := by decide +kernel
private theorem rank_w17_7045_stage29 : triRankFastB 63 86 25 25 12 = 253161 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w17_7045_stage29_0]
  exact rank_w17_7045_stage29_1
private def cML_ug_w17_7045_stage29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_ug_w17_7045_stage29 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w17_7045_stage29 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem root_ug_w17_7045_stage29 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem cm_ug_w17_7045_stage29 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_ug_w17_7045_stage29 := by decide +kernel
private theorem rl_ug_w17_7045_stage29 : buildRInf 4 182 200 1 = rIL_ug_w17_7045_stage29 := by decide +kernel
private theorem ug_w17_7045_stage29_0 : pluckerChunk 86 25 25 12 111 4 13 cML_ug_w17_7045_stage29 rIL_ug_w17_7045_stage29 182 26 110 0 0 = (122535, 839775) := by decide +kernel
private theorem ug_w17_7045_stage29_1 : pluckerChunk 86 25 25 12 111 4 13 cML_ug_w17_7045_stage29 rIL_ug_w17_7045_stage29 182 26 84 122535 839775 = (383368, 5667179) := by decide +kernel
private theorem ug_w17_7045_stage29_2 : pluckerChunk 86 25 25 12 111 4 13 cML_ug_w17_7045_stage29 rIL_ug_w17_7045_stage29 182 26 58 383368 5667179 = (522468, 11684138) := by decide +kernel
private theorem ug_w17_7045_stage29_3 : pluckerChunk 86 25 25 12 111 4 13 cML_ug_w17_7045_stage29 rIL_ug_w17_7045_stage29 182 26 32 522468 11684138 = (549288, 13420609) := by decide +kernel
private theorem ug_w17_7045_stage29_4 : pluckerChunk 86 25 25 12 111 4 13 cML_ug_w17_7045_stage29 rIL_ug_w17_7045_stage29 182 26 6 549288 13420609 = (549288, 13420609) := by decide +kernel
private theorem ug_w17_7045_stage29_5 : pluckerChunk 86 25 25 12 111 4 13 cML_ug_w17_7045_stage29 rIL_ug_w17_7045_stage29 182 6 0 549288 13420609 = (549288, 13420609) := by decide +kernel
private theorem ug_w17_7045_stage29 : pluckerUGFast 86 25 25 12 111 4 = (549288, 13420609) := by
  apply pluckerUGFast_of_chunk cMF_ug_w17_7045_stage29 root_ug_w17_7045_stage29 cm_ug_w17_7045_stage29 rl_ug_w17_7045_stage29
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage29_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage29_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage29_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage29_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w17_7045_stage29_4]
  exact ug_w17_7045_stage29_5
private def cML_other_w17_7045_stage29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_other_w17_7045_stage29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166]
private theorem cMF_other_w17_7045_stage29 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem root_other_w17_7045_stage29 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem cm_other_w17_7045_stage29 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_other_w17_7045_stage29 := by decide +kernel
private theorem rl_other_w17_7045_stage29 : buildRInf 12 182 200 1 = rIL_other_w17_7045_stage29 := by decide +kernel
private theorem other_w17_7045_stage29_0 : pluckerChunk 86 25 25 12 111 12 13 cML_other_w17_7045_stage29 rIL_other_w17_7045_stage29 182 26 110 0 0 = (108703, 1615151) := by decide +kernel
private theorem other_w17_7045_stage29_1 : pluckerChunk 86 25 25 12 111 12 13 cML_other_w17_7045_stage29 rIL_other_w17_7045_stage29 182 26 84 108703 1615151 = (323551, 7638279) := by decide +kernel
private theorem other_w17_7045_stage29_2 : pluckerChunk 86 25 25 12 111 12 13 cML_other_w17_7045_stage29 rIL_other_w17_7045_stage29 182 26 58 323551 7638279 = (415373, 12469690) := by decide +kernel
private theorem other_w17_7045_stage29_3 : pluckerChunk 86 25 25 12 111 12 13 cML_other_w17_7045_stage29 rIL_other_w17_7045_stage29 182 26 32 415373 12469690 = (420324, 12830958) := by decide +kernel
private theorem other_w17_7045_stage29_4 : pluckerChunk 86 25 25 12 111 12 13 cML_other_w17_7045_stage29 rIL_other_w17_7045_stage29 182 26 6 420324 12830958 = (420324, 12830958) := by decide +kernel
private theorem other_w17_7045_stage29_5 : pluckerChunk 86 25 25 12 111 12 13 cML_other_w17_7045_stage29 rIL_other_w17_7045_stage29 182 6 0 420324 12830958 = (420324, 12830958) := by decide +kernel
private theorem other_w17_7045_stage29 : pluckerUGFast 86 25 25 12 111 12 = (420324, 12830958) := by
  apply pluckerUGFast_of_chunk cMF_other_w17_7045_stage29 root_other_w17_7045_stage29 cm_other_w17_7045_stage29 rl_other_w17_7045_stage29
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage29_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage29_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage29_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage29_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w17_7045_stage29_4]
  exact other_w17_7045_stage29_5
theorem w17_7045_stage29 : skewCheck 2751 2900 25000 12 ⟨63,86,25,25,12,4,173⟩ = true :=
  skewCheck_of_vals stats_w17_7045_stage29 rank_w17_7045_stage29 other_w17_7045_stage29 ug_w17_7045_stage29 (by decide +kernel)

theorem w17_7045_window_dimensions : windowCheck win704517 = true :=
  windowCheck_of_rows (W := win704517) (by decide) (by decide) (by decide) w17_7045_row0 w17_7045_row0 w17_7045_row0 w17_7045_row0 w17_7045_row4 w17_7045_row4 w17_7045_row6 w17_7045_row7 w17_7045_row8 w17_7045_row9 w17_7045_row10 w17_7045_row10

#print axioms w17_7045_window_dimensions

end Koala7000.MiddleBanks
