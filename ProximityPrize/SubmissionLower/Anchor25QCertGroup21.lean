import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB160, yT160)
  | 1 => (yB169, yT169)
  | 3 => (yB190, yT190)
  | 4 => (yB233, yT233)
  | 6 => (yB122, yT122)
  | 8 => (yB259, yT259)
  | 12 => (yB180, yT180)
  | 13 => (yB133, yT133)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_5_1_4_0 : statsWU 226 70 32 = (247104, 32107218, 11173668, 4957675866) := by decide +kernel
private theorem hst_Hi_5_1_4_3 : statsWU 212 64 32 = (197109, 23948562, 8180656, 3465657558) := by decide +kernel
private theorem hst_Hi_5_1_4_4 : statsWU 206 58 28 = (160022, 18735160, 6023416, 2627958598) := by decide +kernel
private theorem hst_Hi_5_1_4_8 : statsWU 191 53 24 = (124125, 13451000, 4253325, 1748804750) := by decide +kernel
private def ivs_Hi_5_1_4 : List AQInterval := [⟨4,176,6,517679,661983,0,0,0⟩,⟨8,161,5,661984,749346,7241491849,7037839186,0⟩,⟨8,164,5,749347,866855,155500605,0,0⟩,⟨4,178,5,866856,973066,11079846661,10817538439,0⟩,⟨4,181,5,973067,1095335,2403857024,2147959161,0⟩,⟨4,184,5,1095336,1185225,0,0,0⟩,⟨3,191,5,1185226,1286455,7194717516,6882166959,0⟩,⟨3,194,5,1286456,1395302,0,0,0⟩,⟨3,197,5,1395303,1485243,0,0,0⟩,⟨0,209,5,1485244,1600043,11432053976,11053456514,0⟩,⟨0,213,5,1600044,1727252,14840025494,14449218694,0⟩,⟨0,169,0,1727253,4770000,0,0,0⟩]
private def mask_Hi_5_1_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247104, 32107218, 11173668, 4957675866)
  | 3 => (197109, 23948562, 8180656, 3465657558)
  | 4 => (160022, 18735160, 6023416, 2627958598)
  | 8 => (124125, 13451000, 4253325, 1748804750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_4 : checkProfileFor 0 true 4 5 1 ivs_Hi_5_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_4) (mask := mask_Hi_5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Hi_5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_4_4.symm | inr hi => subst hi; exact hst_Hi_5_1_4_8.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_5_0 : statsWU 225 70 32 = (245817, 31816356, 11114015, 4891941054) := by decide +kernel
private theorem hst_Hi_5_1_5_3 : statsWU 211 64 32 = (196020, 23717694, 8134368, 3416713542) := by decide +kernel
private theorem hst_Hi_5_1_5_4 : statsWU 205 58 28 = (159123, 18549966, 5988819, 2589808634) := by decide +kernel
private def ivs_Hi_5_1_5 : List AQInterval := [⟨3,185,6,648750,779694,4361020906,3971166112,0⟩,⟨4,175,5,779695,871156,10197862226,9941966745,0⟩,⟨4,178,5,871157,966983,11039346661,10777049158,0⟩,⟨4,181,5,966984,1090158,2394857024,2138961543,0⟩,⟨4,184,5,1090159,1179755,0,0,0⟩,⟨3,191,5,1179756,1279942,7137717516,6825182045,0⟩,⟨3,194,5,1279943,1388547,0,0,0⟩,⟨3,197,5,1388548,1478275,0,0,0⟩,⟨0,209,5,1478276,1592149,11405053976,11026463660,0⟩,⟨0,212,5,1592150,1692253,13880032576,13492291410,0⟩,⟨0,215,5,1692254,1821596,669546819,290956503,0⟩,⟨0,168,0,1821597,4770000,0,0,0⟩]
private def mask_Hi_5_1_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (245817, 31816356, 11114015, 4891941054)
  | 3 => (196020, 23717694, 8134368, 3416713542)
  | 4 => (159123, 18549966, 5988819, 2589808634)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_5 : checkProfileFor 0 true 5 5 1 ivs_Hi_5_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_5) (mask := mask_Hi_5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_233.symm)
    (by intro i hi; unfold mask_Hi_5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_5_3.symm | inr hi => subst hi; exact hst_Hi_5_1_5_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_6_0 : statsWU 224 70 32 = (244530, 31526781, 11054362, 4826786679) := by decide +kernel
private theorem hst_Hi_5_1_6_3 : statsWU 210 64 32 = (194931, 23487915, 8088080, 3368230173) := by decide +kernel
private theorem hst_Hi_5_1_6_4 : statsWU 204 58 28 = (158224, 18365671, 5954222, 2552028159) := by decide +kernel
private def ivs_Hi_5_1_6 : List AQInterval := [⟨4,178,5,779821,961015,10982346661,10720064244,0⟩,⟨4,180,5,961016,1053476,2106862226,1853108163,0⟩,⟨4,183,5,1053477,1140620,2948346661,2688190576,0⟩,⟨4,185,5,1140621,1199880,0,0,0⟩,⟨3,191,5,1199881,1272079,7061217516,6748702292,0⟩,⟨3,193,5,1272080,1347758,0,0,0⟩,⟨3,196,5,1347759,1441820,0,0,0⟩,⟨3,198,5,1441821,1496733,0,0,0⟩,⟨0,210,5,1496734,1620323,12155046819,11773416674,0⟩,⟨0,213,5,1620324,1744920,0,0,0⟩,⟨0,217,5,1744921,1873452,2297032576,1912357044,0⟩,⟨0,220,5,1873453,1959808,0,0,0⟩,⟨0,212,4,1959809,2174411,41235723217,40916426439,0⟩,⟨0,169,0,2174412,4770000,0,0,0⟩]
private def mask_Hi_5_1_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244530, 31526781, 11054362, 4826786679)
  | 3 => (194931, 23487915, 8088080, 3368230173)
  | 4 => (158224, 18365671, 5954222, 2552028159)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_6 : checkProfileFor 0 true 6 5 1 ivs_Hi_5_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_6) (mask := mask_Hi_5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_233.symm)
    (by intro i hi; unfold mask_Hi_5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_6_3.symm | inr hi => subst hi; exact hst_Hi_5_1_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_7_0 : statsWU 223 70 32 = (243243, 31238493, 10994709, 4762210167) := by decide +kernel
private theorem hst_Hi_5_1_7_3 : statsWU 209 64 32 = (193842, 23259225, 8041792, 3320205273) := by decide +kernel
private theorem hst_Hi_5_1_7_4 : statsWU 203 58 28 = (157325, 18182275, 5919625, 2514615375) := by decide +kernel
private def ivs_Hi_5_1_7 : List AQInterval := [⟨4,182,5,910892,1107784,2618351835,2360337168,0⟩,⟨4,184,5,1107785,1167430,0,0,0⟩,⟨3,191,5,1167431,1263914,6962217516,6649728494,0⟩,⟨3,193,5,1263915,1340026,0,0,0⟩,⟨3,196,5,1340027,1433700,0,0,0⟩,⟨3,198,5,1433701,1488183,0,0,0⟩,⟨0,209,5,1488184,1575806,11307553976,10928989465,0⟩,⟨0,212,5,1575807,1677842,13656532576,13268850563,0⟩,⟨0,215,5,1677843,1809035,572046819,193482308,0⟩,⟨0,218,5,1809036,1898537,0,0,0⟩,⟨3,200,4,1898538,2056155,12099876468,11849131665,0⟩,⟨0,214,4,2056156,2270674,29433734592,29122077285,0⟩,⟨0,168,0,2270675,4770000,0,0,0⟩]
private def mask_Hi_5_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243243, 31238493, 10994709, 4762210167)
  | 3 => (193842, 23259225, 8041792, 3320205273)
  | 4 => (157325, 18182275, 5919625, 2514615375)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_7 : checkProfileFor 0 true 7 5 1 ivs_Hi_5_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_7) (mask := mask_Hi_5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_233.symm)
    (by intro i hi; unfold mask_Hi_5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_7_3.symm | inr hi => subst hi; exact hst_Hi_5_1_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_8_0 : statsWU 222 70 32 = (241956, 30951492, 10935056, 4698208944) := by decide +kernel
private theorem hst_Hi_5_1_8_1 : statsWU 192 68 32 = (194139, 21812758, 8505596, 2879575468) := by decide +kernel
private theorem hst_Hi_5_1_8_3 : statsWU 208 64 32 = (192753, 23031624, 7995504, 3272636664) := by decide +kernel
private theorem hst_Hi_5_1_8_4 : statsWU 202 58 28 = (156426, 17999778, 5885028, 2477568484) := by decide +kernel
private def ivs_Hi_5_1_8 : List AQInterval := [⟨4,186,5,1041963,1192393,3588831246,3322385887,0⟩,⟨3,191,5,1192394,1255754,6837717516,6525261445,0⟩,⟨3,193,5,1255755,1330503,0,0,0⟩,⟨3,195,5,1330504,1395751,0,0,0⟩,⟨3,197,5,1395752,1452036,0,0,0⟩,⟨0,209,5,1452037,1565805,11231053976,10852509712,0⟩,⟨0,212,5,1565806,1670661,13503532576,13115891057,0⟩,⟨0,215,5,1670662,1802842,495546819,117002555,0⟩,⟨0,218,5,1802843,1892220,0,0,0⟩,⟨3,200,4,1892221,2049040,12072876468,11822138811,0⟩,⟨3,203,4,2049041,2203382,3185381404,2938955564,0⟩,⟨1,196,4,2203383,2409916,0,0,0⟩,⟨0,168,0,2409917,4770000,0,0,0⟩]
private def mask_Hi_5_1_8 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (241956, 30951492, 10935056, 4698208944)
  | 1 => (194139, 21812758, 8505596, 2879575468)
  | 3 => (192753, 23031624, 7995504, 3272636664)
  | 4 => (156426, 17999778, 5885028, 2477568484)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_8 : checkProfileFor 0 true 8 5 1 ivs_Hi_5_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_8) (mask := mask_Hi_5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_233.symm)
    (by intro i hi; unfold mask_Hi_5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_8_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_8_3.symm | inr hi => subst hi; exact hst_Hi_5_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_9_0 : statsWU 221 70 32 = (240669, 30665778, 10875403, 4634780436) := by decide +kernel
private theorem hst_Hi_5_1_9_1 : statsWU 191 68 32 = (192918, 21578326, 8450530, 2834564524) := by decide +kernel
private theorem hst_Hi_5_1_9_3 : statsWU 207 64 32 = (191664, 22805112, 7949216, 3225522168) := by decide +kernel
private def ivs_Hi_5_1_9 : List AQInterval := [⟨3,194,5,1173034,1326649,7917699176,7597676285,0⟩,⟨3,195,5,1326650,1384861,0,0,0⟩,⟨3,197,5,1384862,1440441,0,0,0⟩,⟨3,198,5,1440442,1464824,0,0,0⟩,⟨0,209,5,1464825,1555757,11132053976,10753535914,0⟩,⟨0,211,5,1555758,1629848,12584039685,12199463800,0⟩,⟨0,214,5,1629849,1759330,0,0,0⟩,⟨0,217,5,1759331,1854171,1920532576,1535956691,0⟩,⟨0,220,5,1854172,1937844,0,0,0⟩,⟨3,201,4,1937845,2078410,12768871549,12515996841,0⟩,⟨3,204,4,2078411,2233049,3905376468,3656800476,0⟩,⟨1,196,4,2233050,2402547,0,0,0⟩,⟨0,221,4,2402548,2598324,9078740309,8774739941,0⟩,⟨0,168,0,2598325,4770000,0,0,0⟩]
private def mask_Hi_5_1_9 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240669, 30665778, 10875403, 4634780436)
  | 1 => (192918, 21578326, 8450530, 2834564524)
  | 3 => (191664, 22805112, 7949216, 3225522168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_9 : checkProfileFor 0 true 9 5 1 ivs_Hi_5_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_9) (mask := mask_Hi_5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Hi_5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_9_1.symm | inr hi => subst hi; exact hst_Hi_5_1_9_3.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_10_0 : statsWU 220 70 32 = (239382, 30381351, 10815750, 4571922069) := by decide +kernel
private theorem hst_Hi_5_1_10_1 : statsWU 190 68 32 = (191697, 21345115, 8395464, 2790021223) := by decide +kernel
private theorem hst_Hi_5_1_10_3 : statsWU 206 64 32 = (190575, 22579689, 7902928, 3178859607) := by decide +kernel
private theorem hst_Hi_5_1_10_8 : statsWU 185 53 24 = (119625, 12602750, 4095675, 1588896500) := by decide +kernel
private def ivs_Hi_5_1_10 : List AQInterval := [⟨3,198,5,1304105,1446053,0,0,0⟩,⟨8,175,4,1446054,1542003,2413102238,2254551951,0⟩,⟨0,211,5,1542004,1620329,12399539685,12015012631,0⟩,⟨0,213,5,1620330,1712367,0,0,0⟩,⟨0,216,5,1712368,1818573,1001039685,619529434,0⟩,⟨0,219,5,1818574,1904018,0,0,0⟩,⟨3,200,4,1904019,2033531,11979876468,11729163425,0⟩,⟨3,203,4,2033532,2188976,3141881404,2895467077,0⟩,⟨1,195,4,2188977,2351467,0,0,0⟩,⟨0,220,4,2351468,2551744,8028746044,7727300371,0⟩,⟨0,225,4,2551745,2779047,0,0,0⟩,⟨0,168,0,2779048,4770000,0,0,0⟩]
private def mask_Hi_5_1_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8))))
private def pSt_Hi_5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239382, 30381351, 10815750, 4571922069)
  | 1 => (191697, 21345115, 8395464, 2790021223)
  | 3 => (190575, 22579689, 7902928, 3178859607)
  | 8 => (119625, 12602750, 4095675, 1588896500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_10 : checkProfileFor 0 true 10 5 1 ivs_Hi_5_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_10) (mask := mask_Hi_5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Hi_5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_10_3.symm | inr hi => subst hi; exact hst_Hi_5_1_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_11_0 : statsWU 219 70 32 = (238095, 30098211, 10756097, 4509631269) := by decide +kernel
private theorem hst_Hi_5_1_11_1 : statsWU 189 68 32 = (190476, 21113125, 8340398, 2745943123) := by decide +kernel
private theorem hst_Hi_5_1_11_3 : statsWU 205 64 32 = (189486, 22355355, 7856640, 3132646803) := by decide +kernel
private theorem hst_Hi_5_1_11_8 : statsWU 184 53 24 = (118875, 12464000, 4069400, 1563227750) := by decide +kernel
private def ivs_Hi_5_1_11 : List AQInterval := [⟨3,203,5,1435176,1466752,0,0,0⟩,⟨8,176,4,1466753,1574095,2744598726,2584566438,0⟩,⟨0,212,5,1574096,1643150,12843532576,12456065737,0⟩,⟨0,214,5,1643151,1741614,0,0,0⟩,⟨0,217,5,1741615,1839856,1517032576,1132563484,0⟩,⟨0,219,5,1839857,1895495,0,0,0⟩,⟨3,200,4,1895496,2025166,11907876468,11657182481,0⟩,⟨3,203,4,2025167,2181917,3102881404,2856477399,0⟩,⟨1,195,4,2181918,2342710,0,0,0⟩,⟨0,220,4,2342711,2544581,8001746044,7700307517,0⟩,⟨0,225,4,2544582,2772860,0,0,0⟩,⟨1,192,3,2772861,3105837,21671543401,21484537742,0⟩,⟨0,169,0,3105838,4770000,0,0,0⟩]
private def mask_Hi_5_1_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8))))
private def pSt_Hi_5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238095, 30098211, 10756097, 4509631269)
  | 1 => (190476, 21113125, 8340398, 2745943123)
  | 3 => (189486, 22355355, 7856640, 3132646803)
  | 8 => (118875, 12464000, 4069400, 1563227750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_11 : checkProfileFor 0 true 11 5 1 ivs_Hi_5_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_11) (mask := mask_Hi_5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Hi_5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_11_3.symm | inr hi => subst hi; exact hst_Hi_5_1_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_12_0 : statsWU 218 70 32 = (236808, 29816358, 10696444, 4447905462) := by decide +kernel
private theorem hst_Hi_5_1_12_1 : statsWU 188 68 32 = (189255, 20882356, 8285332, 2702327782) := by decide +kernel
private theorem hst_Hi_5_1_12_3 : statsWU 204 64 32 = (188397, 22132110, 7810352, 3086881578) := by decide +kernel
private theorem hst_Hi_5_1_12_4 : statsWU 198 58 28 = (152830, 17278780, 5746640, 2333003890) := by decide +kernel
private theorem hst_Hi_5_1_12_12 : statsWU 198 66 30 = (190402, 21880172, 8093418, 2969989038) := by decide +kernel
private def ivs_Hi_5_1_12 : List AQInterval := [⟨0,215,5,1566247,1709627,14391511416,13995234353,0⟩,⟨0,216,5,1709628,1802501,597539685,216136227,0⟩,⟨0,218,5,1802502,1859412,0,0,0⟩,⟨4,195,4,1859413,1973947,155487695,0,0⟩,⟨3,202,4,1973948,2133543,2361886355,2117644015,0⟩,⟨3,205,4,2133544,2247085,4437871549,4187201779,0⟩,⟨12,203,4,2247086,2384799,989381566,743601248,0⟩,⟨0,221,4,2384800,2578520,8958740309,8654771701,0⟩,⟨0,225,4,2578521,2766695,0,0,0⟩,⟨1,192,3,2766696,3083711,21550043401,21363069899,0⟩,⟨0,168,0,3083712,4770000,0,0,0⟩]
private def mask_Hi_5_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Hi_5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236808, 29816358, 10696444, 4447905462)
  | 1 => (189255, 20882356, 8285332, 2702327782)
  | 3 => (188397, 22132110, 7810352, 3086881578)
  | 4 => (152830, 17278780, 5746640, 2333003890)
  | 12 => (190402, 21880172, 8093418, 2969989038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_12 : checkProfileFor 0 true 12 5 1 ivs_Hi_5_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_12) (mask := mask_Hi_5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_12_4.symm | inr hi => subst hi; exact hst_Hi_5_1_12_12.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_13_0 : statsWU 217 70 32 = (235521, 29535792, 10636791, 4386742074) := by decide +kernel
private theorem hst_Hi_5_1_13_1 : statsWU 187 68 32 = (188034, 20652808, 8230266, 2659172758) := by decide +kernel
private theorem hst_Hi_5_1_13_3 : statsWU 203 64 32 = (187308, 21909954, 7764064, 3041561754) := by decide +kernel
private theorem hst_Hi_5_1_13_4 : statsWU 197 58 28 = (151931, 17100778, 5712043, 2297759494) := by decide +kernel
private theorem hst_Hi_5_1_13_12 : statsWU 197 66 30 = (189255, 21653066, 8043322, 2925022050) := by decide +kernel
private def ivs_Hi_5_1_13 : List AQInterval := [⟨0,218,5,1697318,1847528,1583025494,1195727380,0⟩,⟨4,195,4,1847529,1965649,128487695,0,0⟩,⟨3,201,4,1965650,2045254,12351871549,12099107207,0⟩,⟨3,203,4,2045255,2166441,2976881404,2730510747,0⟩,⟨3,206,4,2166442,2288005,0,0,0⟩,⟨12,204,4,2288006,2413506,1670376489,1422400364,0⟩,⟨0,222,4,2413507,2610333,9872234592,9565754562,0⟩,⟨0,226,4,2610334,2801193,311234592,7285040,0⟩,⟨1,192,3,2801194,3076395,21406043401,21219108011,0⟩,⟨1,197,3,3076396,3436274,5782047393,5600831979,0⟩,⟨0,168,0,3436275,4770000,0,0,0⟩]
private def mask_Hi_5_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Hi_5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235521, 29535792, 10636791, 4386742074)
  | 1 => (188034, 20652808, 8230266, 2659172758)
  | 3 => (187308, 21909954, 7764064, 3041561754)
  | 4 => (151931, 17100778, 5712043, 2297759494)
  | 12 => (189255, 21653066, 8043322, 2925022050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_13 : checkProfileFor 0 true 13 5 1 ivs_Hi_5_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_13) (mask := mask_Hi_5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_13_4.symm | inr hi => subst hi; exact hst_Hi_5_1_13_12.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_14_0 : statsWU 216 70 32 = (234234, 29256513, 10577138, 4326138531) := by decide +kernel
private theorem hst_Hi_5_1_14_1 : statsWU 186 68 32 = (186813, 20424481, 8175200, 2616475609) := by decide +kernel
private theorem hst_Hi_5_1_14_3 : statsWU 202 64 32 = (186219, 21688887, 7717776, 2996685153) := by decide +kernel
private theorem hst_Hi_5_1_14_12 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) := by decide +kernel
private def ivs_Hi_5_1_14 : List AQInterval := [⟨0,222,5,1828389,1890123,0,0,0⟩,⟨3,200,4,1890124,1996345,11562876468,11312273791,0⟩,⟨3,202,4,1996346,2116063,2235886355,1991677363,0⟩,⟨3,205,4,2116064,2231149,4184371549,3933768872,0⟩,⟨12,203,4,2231150,2369201,683381566,437682236,0⟩,⟨0,221,4,2369202,2564881,8795240309,8491314974,0⟩,⟨0,225,4,2564882,2753599,0,0,0⟩,⟨0,229,4,2753600,2899578,0,0,0⟩,⟨1,194,3,2899579,3228839,12886047393,12702951787,0⟩,⟨1,200,3,3228840,3615282,0,0,0⟩,⟨0,168,0,3615283,4770000,0,0,0⟩]
private def mask_Hi_5_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234234, 29256513, 10577138, 4326138531)
  | 1 => (186813, 20424481, 8175200, 2616475609)
  | 3 => (186219, 21688887, 7717776, 2996685153)
  | 12 => (188108, 21427107, 7993226, 2880508127)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_14 : checkProfileFor 0 true 14 5 1 ivs_Hi_5_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_14) (mask := mask_Hi_5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_14_3.symm | inr hi => subst hi; exact hst_Hi_5_1_14_12.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_15_1 : statsWU 185 68 32 = (185592, 20197375, 8120134, 2574233893) := by decide +kernel
private theorem hst_Hi_5_1_15_6 : statsWU 240 77 37 = (315495, 43729944, 15727098, 7180296954) := by decide +kernel
private theorem hst_Hi_5_1_15_12 : statsWU 195 66 30 = (186961, 21202295, 7943130, 2836444975) := by decide +kernel
private theorem hst_Hi_5_1_15_13 : statsWU 215 75 33 = (260967, 32764151, 12558070, 4838926869) := by decide +kernel
private def ivs_Hi_5_1_15 : List AQInterval := [⟨6,243,5,1959460,2113592,16410185671,15884053481,0⟩,⟨6,245,5,2113593,2221554,307711226,0,0⟩,⟨6,248,5,2221555,2301783,0,0,0⟩,⟨12,205,4,2301784,2432360,2000371434,1750301134,0⟩,⟨13,222,4,2432361,2611619,20841656121,20501119843,0⟩,⟨13,226,4,2611620,2816771,10178156121,9840442116,0⟩,⟨13,231,4,2816772,3045772,708649808,370935803,0⟩,⟨6,254,4,3045773,3264788,7843965551,7431212988,0⟩,⟨1,201,3,3264789,3662285,0,0,0⟩,⟨6,186,0,3662286,4770000,0,0,0⟩]
private def mask_Hi_5_1_15 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Hi_5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (185592, 20197375, 8120134, 2574233893)
  | 6 => (315495, 43729944, 15727098, 7180296954)
  | 12 => (186961, 21202295, 7943130, 2836444975)
  | 13 => (260967, 32764151, 12558070, 4838926869)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_15 : checkProfileFor 0 true 15 5 1 ivs_Hi_5_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_15) (mask := mask_Hi_5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_122.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_133.symm)
    (by intro i hi; unfold mask_Hi_5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_15_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_15_12.symm | inr hi => subst hi; exact hst_Hi_5_1_15_13.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_16_0 : statsWU 214 70 32 = (231660, 28701816, 10457832, 4206600684) := by decide +kernel
private theorem hst_Hi_5_1_16_1 : statsWU 184 68 32 = (184371, 19971490, 8065068, 2532445168) := by decide +kernel
private theorem hst_Hi_5_1_16_3 : statsWU 200 64 32 = (184041, 21250020, 7625200, 2908252908) := by decide +kernel
private theorem hst_Hi_5_1_16_12 : statsWU 194 66 30 = (185814, 20978630, 7893034, 2792830300) := by decide +kernel
private def ivs_Hi_5_1_16 : List AQInterval := [⟨3,206,4,2090531,2245294,4407866648,4155259121,0⟩,⟨12,203,4,2245295,2352025,257381566,11794984,0⟩,⟨0,220,4,2352026,2506374,7631246044,7329905576,0⟩,⟨0,224,4,2506375,2660585,11268723217,10957357705,0⟩,⟨0,227,4,2660586,2816108,905228894,598860024,0⟩,⟨1,193,3,2816109,3105188,21926539429,21737889396,0⟩,⟨1,198,3,3105189,3466672,6584543401,6401530768,0⟩,⟨1,204,3,3466673,3800027,0,0,0⟩,⟨1,146,0,3800028,4770000,0,0,0⟩]
private def mask_Hi_5_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231660, 28701816, 10457832, 4206600684)
  | 1 => (184371, 19971490, 8065068, 2532445168)
  | 3 => (184041, 21250020, 7625200, 2908252908)
  | 12 => (185814, 20978630, 7893034, 2792830300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_16 : checkProfileFor 0 true 16 5 1 ivs_Hi_5_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_16) (mask := mask_Hi_5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_16_3.symm | inr hi => subst hi; exact hst_Hi_5_1_16_12.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_17_0 : statsWU 213 70 32 = (230373, 28426398, 10398179, 4147661232) := by decide +kernel
private theorem hst_Hi_5_1_17_1 : statsWU 183 68 32 = (183150, 19746826, 8010002, 2491106992) := by decide +kernel
private theorem hst_Hi_5_1_17_12 : statsWU 193 66 30 = (184667, 20756112, 7842938, 2749661808) := by decide +kernel
private def ivs_Hi_5_1_17 : List AQInterval := [⟨12,204,4,2221602,2379435,678876489,431162781,0⟩,⟨0,221,4,2379436,2541290,8375240309,8071426134,0⟩,⟨0,225,4,2541291,2731847,0,0,0⟩,⟨0,229,4,2731848,2878282,0,0,0⟩,⟨1,194,3,2878283,3209032,12376047393,12193086767,0⟩,⟨1,200,3,3209033,3550580,8674035478,8487324393,0⟩,⟨1,206,3,3550581,3884156,0,0,0⟩,⟨1,189,2,3884157,4636121,41077194272,40944948411,0⟩,⟨0,171,0,4636122,4770000,0,0,0⟩]
private def mask_Hi_5_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230373, 28426398, 10398179, 4147661232)
  | 1 => (183150, 19746826, 8010002, 2491106992)
  | 12 => (184667, 20756112, 7842938, 2749661808)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_17 : checkProfileFor 0 true 17 5 1 ivs_Hi_5_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_17) (mask := mask_Hi_5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Hi_5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_1_17_1.symm | inr hi => subst hi; exact hst_Hi_5_1_17_12.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_18_0 : statsWU 212 70 32 = (229086, 28152267, 10338526, 4089271329) := by decide +kernel
private theorem hst_Hi_5_1_18_1 : statsWU 182 68 32 = (181929, 19523383, 7954936, 2450216923) := by decide +kernel
private def ivs_Hi_5_1_18 : List AQInterval := [⟨0,221,4,2352673,2533126,8178740309,7874978141,0⟩,⟨0,224,4,2533127,2680222,0,0,0⟩,⟨0,227,4,2680223,2803310,479228894,172972772,0⟩,⟨1,193,3,2803311,3090842,21313039429,21124551769,0⟩,⟨1,197,3,3090843,3406228,5050047393,4869025715,0⟩,⟨1,203,3,3406229,3741396,0,0,0⟩,⟨0,230,3,3741397,4073741,12005423801,11773495210,0⟩,⟨1,191,2,4073742,4770000,35582694272,35451902622,0⟩]
private def mask_Hi_5_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229086, 28152267, 10338526, 4089271329)
  | 1 => (181929, 19523383, 7954936, 2450216923)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_18 : checkProfileFor 0 true 18 5 1 ivs_Hi_5_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_18) (mask := mask_Hi_5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_18_0.symm | inr hi => subst hi; exact hst_Hi_5_1_18_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_19_0 : statsWU 211 70 32 = (227799, 27879423, 10278873, 4031428401) := by decide +kernel
private theorem hst_Hi_5_1_19_1 : statsWU 181 68 32 = (180708, 19301161, 7899870, 2409772519) := by decide +kernel
private def ivs_Hi_5_1_19 : List AQInterval := [⟨0,224,4,2483744,2637546,10361223217,10050097890,0⟩,⟨0,227,4,2637547,2795245,215228894,0,0⟩,⟨1,192,3,2795246,3029163,19945043401,19758494689,0⟩,⟨1,196,3,3029164,3295267,13987039429,13800490717,0⟩,⟨1,201,3,3295268,3634672,0,0,0⟩,⟨1,207,3,3634673,3913129,0,0,0⟩,⟨0,233,3,3913130,4253356,4283423801,4053538966,0⟩,⟨1,193,2,4253357,4770000,30088194272,29958856833,0⟩]
private def mask_Hi_5_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227799, 27879423, 10278873, 4031428401)
  | 1 => (180708, 19301161, 7899870, 2409772519)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_19 : checkProfileFor 0 true 19 5 1 ivs_Hi_5_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_19) (mask := mask_Hi_5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_19_0.symm | inr hi => subst hi; exact hst_Hi_5_1_19_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_20_0 : statsWU 210 70 32 = (226512, 27607866, 10219220, 3974129874) := by decide +kernel
private theorem hst_Hi_5_1_20_1 : statsWU 180 68 32 = (179487, 19080160, 7844804, 2369771338) := by decide +kernel
private def ivs_Hi_5_1_20 : List AQInterval := [⟨0,227,4,2614815,2785156,0,0,0⟩,⟨1,192,3,2785157,3020029,19583543401,19397090366,0⟩,⟨1,196,3,3020030,3288260,13625539429,13439086394,0⟩,⟨1,201,3,3288261,3627059,0,0,0⟩,⟨1,207,3,3627060,3904791,0,0,0⟩,⟨0,233,3,3904792,4247737,4218923801,3989056037,0⟩,⟨1,193,2,4247738,4770000,29989194272,29859883035,0⟩]
private def mask_Hi_5_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226512, 27607866, 10219220, 3974129874)
  | 1 => (179487, 19080160, 7844804, 2369771338)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_20 : checkProfileFor 0 true 20 5 1 ivs_Hi_5_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_20) (mask := mask_Hi_5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_20_0.symm | inr hi => subst hi; exact hst_Hi_5_1_20_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_21_0 : statsWU 209 70 32 = (225225, 27337596, 10159567, 3917373174) := by decide +kernel
private theorem hst_Hi_5_1_21_1 : statsWU 179 68 32 = (178266, 18860380, 7789738, 2330210938) := by decide +kernel
private def ivs_Hi_5_1_21 : List AQInterval := [⟨0,230,4,2745886,2871970,0,0,0⟩,⟨1,194,3,2871971,3178513,11281047393,11098376577,0⟩,⟨1,199,3,3178514,3482920,6299539429,6115025342,0⟩,⟨1,204,3,3482921,3765605,0,0,0⟩,⟨0,230,3,3765606,4110212,492936685,269170017,0⟩,⟨1,191,2,4110213,4722851,35230194272,35099495917,0⟩,⟨1,146,0,4722852,4770000,0,0,0⟩]
private def mask_Hi_5_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225225, 27337596, 10159567, 3917373174)
  | 1 => (178266, 18860380, 7789738, 2330210938)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_21 : checkProfileFor 0 true 21 5 1 ivs_Hi_5_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_21) (mask := mask_Hi_5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_21_0.symm | inr hi => subst hi; exact hst_Hi_5_1_21_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_22_0 : statsWU 208 70 32 = (223938, 27068613, 10099914, 3861155727) := by decide +kernel
private theorem hst_Hi_5_1_22_1 : statsWU 178 68 32 = (177045, 18641821, 7734672, 2291088877) := by decide +kernel
private def ivs_Hi_5_1_22 : List AQInterval := [⟨1,194,3,2876957,3170305,10919547393,10736972254,0⟩,⟨1,199,3,3170306,3476260,5899039429,5714631341,0⟩,⟨1,204,3,3476261,3757791,0,0,0⟩,⟨0,230,3,3757792,4049962,11637923801,11406092475,0⟩,⟨0,235,3,4049963,4347376,0,0,0⟩,⟨1,193,2,4347377,4770000,21589199595,21464224789,0⟩]
private def mask_Hi_5_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223938, 27068613, 10099914, 3861155727)
  | 1 => (177045, 18641821, 7734672, 2291088877)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_22 : checkProfileFor 0 true 22 5 1 ivs_Hi_5_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_22) (mask := mask_Hi_5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_22_0.symm | inr hi => subst hi; exact hst_Hi_5_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_23_0 : statsWU 207 70 32 = (222651, 26800917, 10040261, 3805474959) := by decide +kernel
private theorem hst_Hi_5_1_23_1 : statsWU 177 68 32 = (175824, 18424483, 7679606, 2252402713) := by decide +kernel
private def ivs_Hi_5_1_23 : List AQInterval := [⟨1,196,3,3008028,3265720,12299539429,12113437342,0⟩,⟨1,200,3,3265721,3548231,0,0,0⟩,⟨1,205,3,3548232,3792975,0,0,0⟩,⟨0,231,3,3792976,4145059,1557932377,1332173563,0⟩,⟨1,191,2,4145060,4770000,26867699595,26741327746,0⟩]
private def mask_Hi_5_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222651, 26800917, 10040261, 3805474959)
  | 1 => (175824, 18424483, 7679606, 2252402713)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_23 : checkProfileFor 0 true 23 5 1 ivs_Hi_5_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_23) (mask := mask_Hi_5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_23_0.symm | inr hi => subst hi; exact hst_Hi_5_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_24_0 : statsWU 206 70 32 = (221364, 26534508, 9980608, 3750328296) := by decide +kernel
private theorem hst_Hi_5_1_24_1 : statsWU 176 68 32 = (174603, 18208366, 7624540, 2214150004) := by decide +kernel
private def ivs_Hi_5_1_24 : List AQInterval := [⟨1,198,3,3139099,3414223,4090043401,3907690979,0⟩,⟨1,203,3,3414224,3690771,0,0,0⟩,⟨0,229,3,3690772,3993952,10193428082,9963678624,0⟩,⟨0,234,3,3993953,4288093,0,0,0⟩,⟨1,193,2,4288094,4770000,29398194272,29269039453,0⟩]
private def mask_Hi_5_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221364, 26534508, 9980608, 3750328296)
  | 1 => (174603, 18208366, 7624540, 2214150004)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_24 : checkProfileFor 0 true 24 5 1 ivs_Hi_5_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_24) (mask := mask_Hi_5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_24_0.symm | inr hi => subst hi; exact hst_Hi_5_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_25_0 : statsWU 205 70 32 = (220077, 26269386, 9920955, 3695713164) := by decide +kernel
private theorem hst_Hi_5_1_25_1 : statsWU 175 68 32 = (173382, 17993470, 7569474, 2176328308) := by decide +kernel
private def ivs_Hi_5_1_25 : List AQInterval := [⟨1,201,3,3270170,3579946,0,0,0⟩,⟨1,206,3,3579947,3813640,0,0,0⟩,⟨0,231,3,3813641,4132576,1335932377,1110232319,0⟩,⟨1,191,2,4132577,4770000,26573699595,26447405558,0⟩]
private def mask_Hi_5_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220077, 26269386, 9920955, 3695713164)
  | 1 => (173382, 17993470, 7569474, 2176328308)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_25 : checkProfileFor 0 true 25 5 1 ivs_Hi_5_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_25) (mask := mask_Hi_5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_25_0.symm | inr hi => subst hi; exact hst_Hi_5_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_26_0 : statsWU 204 70 32 = (218790, 26005551, 9861302, 3641626989) := by decide +kernel
private theorem hst_Hi_5_1_26_1 : statsWU 174 68 32 = (172161, 17779795, 7514408, 2138935183) := by decide +kernel
private def ivs_Hi_5_1_26 : List AQInterval := [⟨1,204,3,3401241,3712878,0,0,0⟩,⟨0,229,3,3712879,3981153,9827428082,9597775492,0⟩,⟨0,234,3,3981154,4274924,0,0,0⟩,⟨1,192,2,4274925,4770000,27682196927,27554550311,0⟩]
private def mask_Hi_5_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218790, 26005551, 9861302, 3641626989)
  | 1 => (172161, 17779795, 7514408, 2138935183)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_26 : checkProfileFor 0 true 26 5 1 ivs_Hi_5_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_26) (mask := mask_Hi_5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_26_0.symm | inr hi => subst hi; exact hst_Hi_5_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_27_0 : statsWU 203 70 32 = (217503, 25743003, 9801649, 3588067197) := by decide +kernel
private theorem hst_Hi_5_1_27_1 : statsWU 173 68 32 = (170940, 17567341, 7459342, 2101968187) := by decide +kernel
private def ivs_Hi_5_1_27 : List AQInterval := [⟨1,207,3,3532312,3824842,0,0,0⟩,⟨0,231,3,3824843,4120204,1022432377,796815292,0⟩,⟨1,190,2,4120205,4617392,32690696927,32561724728,0⟩,⟨1,196,2,4617393,4770000,16897196927,16772404741,0⟩]
private def mask_Hi_5_1_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217503, 25743003, 9801649, 3588067197)
  | 1 => (170940, 17567341, 7459342, 2101968187)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_27 : checkProfileFor 0 true 27 5 1 ivs_Hi_5_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_27) (mask := mask_Hi_5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_27_0.symm | inr hi => subst hi; exact hst_Hi_5_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_28_0 : statsWU 202 70 32 = (216216, 25481742, 9741996, 3535031214) := by decide +kernel
private theorem hst_Hi_5_1_28_1 : statsWU 172 68 32 = (169719, 17356108, 7404276, 2065424878) := by decide +kernel
private def ivs_Hi_5_1_28 : List AQInterval := [⟨0,228,3,3663383,3918975,8322932377,8095383093,0⟩,⟨0,233,3,3918976,4201766,2924423801,2694898648,0⟩,⟨1,191,2,4201767,4765477,25960199595,25834067931,0⟩,⟨1,198,2,4765478,4770000,11402696927,11279358952,0⟩]
private def mask_Hi_5_1_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216216, 25481742, 9741996, 3535031214)
  | 1 => (169719, 17356108, 7404276, 2065424878)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_28 : checkProfileFor 0 true 28 5 1 ivs_Hi_5_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_28) (mask := mask_Hi_5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_28_0.symm | inr hi => subst hi; exact hst_Hi_5_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_29_0 : statsWU 201 70 32 = (214929, 25221768, 9682343, 3482516466) := by decide +kernel
private theorem hst_Hi_5_1_29_1 : statsWU 171 68 32 = (168498, 17146096, 7349210, 2029302814) := by decide +kernel
private def ivs_Hi_5_1_29 : List AQInterval := [⟨0,231,3,3794454,4107625,600932377,375426849,0⟩,⟨1,190,2,4107626,4604257,32090696927,31961883528,0⟩,⟨1,196,2,4604258,4770000,16463696927,16339019474,0⟩]
private def mask_Hi_5_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214929, 25221768, 9682343, 3482516466)
  | 1 => (168498, 17146096, 7349210, 2029302814)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_29 : checkProfileFor 0 true 29 5 1 ivs_Hi_5_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_29) (mask := mask_Hi_5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_29_0.symm | inr hi => subst hi; exact hst_Hi_5_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_30_0 : statsWU 200 70 32 = (213642, 24963081, 9622690, 3430520379) := by decide +kernel
private theorem hst_Hi_5_1_30_1 : statsWU 170 68 32 = (167277, 16937305, 7294144, 1993599553) := by decide +kernel
private def ivs_Hi_5_1_30 : List AQInterval := [⟨0,233,3,3925525,4188847,2310923801,2081561021,0⟩,⟨1,191,2,4188848,4752906,25418699595,25292711248,0⟩,⟨1,198,2,4752907,4770000,10969196927,10845973685,0⟩]
private def mask_Hi_5_1_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213642, 24963081, 9622690, 3430520379)
  | 1 => (167277, 16937305, 7294144, 1993599553)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_30 : checkProfileFor 0 true 30 5 1 ivs_Hi_5_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_30) (mask := mask_Hi_5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_30_0.symm | inr hi => subst hi; exact hst_Hi_5_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_31_0 : statsWU 199 70 32 = (212355, 24705681, 9563037, 3379040379) := by decide +kernel
private theorem hst_Hi_5_1_31_1 : statsWU 169 68 32 = (166056, 16729735, 7239078, 1958312653) := by decide +kernel
private def ivs_Hi_5_1_31 : List AQInterval := [⟨0,235,3,4056596,4280929,0,0,0⟩,⟨1,192,2,4280930,4770000,26249696927,26122429446,0⟩]
private def mask_Hi_5_1_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212355, 24705681, 9563037, 3379040379)
  | 1 => (166056, 16729735, 7239078, 1958312653)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_31 : checkProfileFor 0 true 31 5 1 ivs_Hi_5_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_31) (mask := mask_Hi_5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_1_31_0.symm | inr hi => subst hi; exact hst_Hi_5_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_32_1 : statsWU 168 68 32 = (164835, 16523386, 7184012, 1923439672) := by decide +kernel
private def ivs_Hi_5_1_32 : List AQInterval := [⟨1,191,2,4187667,4738885,24757199595,24631386325,0⟩,⟨1,198,2,4738886,4770000,10427696927,10304617002,0⟩]
private def mask_Hi_5_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164835, 16523386, 7184012, 1923439672)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_32 : checkProfileFor 0 true 32 5 1 ivs_Hi_5_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_32) (mask := mask_Hi_5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_5_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_33_1 : statsWU 167 68 32 = (163614, 16318258, 7128946, 1888978168) := by decide +kernel
private def ivs_Hi_5_1_33 : List AQInterval := [⟨1,193,2,4318738,4770000,19262699595,19138340536,0⟩]
private def mask_Hi_5_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_5_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163614, 16318258, 7128946, 1888978168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_33 : checkProfileFor 0 true 33 5 1 ivs_Hi_5_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_33) (mask := mask_Hi_5_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_5_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_1_34_1 : statsWU 166 68 32 = (162393, 16114351, 7073880, 1854925699) := by decide +kernel
private def ivs_Hi_5_1_34 : List AQInterval := [⟨1,194,2,4449809,4770000,19961696927,19836093670,0⟩]
private def mask_Hi_5_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_5_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162393, 16114351, 7073880, 1854925699)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_1_34 : checkProfileFor 0 true 34 5 1 ivs_Hi_5_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_1) (ySt := yStLit) (pSt := pSt_Hi_5_1_34) (mask := mask_Hi_5_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Hi_5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_5_1_34_1.symm)
    (by decide +kernel)

theorem groupHi_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Hi_5_1_4, hpr_Hi_5_1_4⟩
  | 5 => exact ⟨ivs_Hi_5_1_5, hpr_Hi_5_1_5⟩
  | 6 => exact ⟨ivs_Hi_5_1_6, hpr_Hi_5_1_6⟩
  | 7 => exact ⟨ivs_Hi_5_1_7, hpr_Hi_5_1_7⟩
  | 8 => exact ⟨ivs_Hi_5_1_8, hpr_Hi_5_1_8⟩
  | 9 => exact ⟨ivs_Hi_5_1_9, hpr_Hi_5_1_9⟩
  | 10 => exact ⟨ivs_Hi_5_1_10, hpr_Hi_5_1_10⟩
  | 11 => exact ⟨ivs_Hi_5_1_11, hpr_Hi_5_1_11⟩
  | 12 => exact ⟨ivs_Hi_5_1_12, hpr_Hi_5_1_12⟩
  | 13 => exact ⟨ivs_Hi_5_1_13, hpr_Hi_5_1_13⟩
  | 14 => exact ⟨ivs_Hi_5_1_14, hpr_Hi_5_1_14⟩
  | 15 => exact ⟨ivs_Hi_5_1_15, hpr_Hi_5_1_15⟩
  | 16 => exact ⟨ivs_Hi_5_1_16, hpr_Hi_5_1_16⟩
  | 17 => exact ⟨ivs_Hi_5_1_17, hpr_Hi_5_1_17⟩
  | 18 => exact ⟨ivs_Hi_5_1_18, hpr_Hi_5_1_18⟩
  | 19 => exact ⟨ivs_Hi_5_1_19, hpr_Hi_5_1_19⟩
  | 20 => exact ⟨ivs_Hi_5_1_20, hpr_Hi_5_1_20⟩
  | 21 => exact ⟨ivs_Hi_5_1_21, hpr_Hi_5_1_21⟩
  | 22 => exact ⟨ivs_Hi_5_1_22, hpr_Hi_5_1_22⟩
  | 23 => exact ⟨ivs_Hi_5_1_23, hpr_Hi_5_1_23⟩
  | 24 => exact ⟨ivs_Hi_5_1_24, hpr_Hi_5_1_24⟩
  | 25 => exact ⟨ivs_Hi_5_1_25, hpr_Hi_5_1_25⟩
  | 26 => exact ⟨ivs_Hi_5_1_26, hpr_Hi_5_1_26⟩
  | 27 => exact ⟨ivs_Hi_5_1_27, hpr_Hi_5_1_27⟩
  | 28 => exact ⟨ivs_Hi_5_1_28, hpr_Hi_5_1_28⟩
  | 29 => exact ⟨ivs_Hi_5_1_29, hpr_Hi_5_1_29⟩
  | 30 => exact ⟨ivs_Hi_5_1_30, hpr_Hi_5_1_30⟩
  | 31 => exact ⟨ivs_Hi_5_1_31, hpr_Hi_5_1_31⟩
  | 32 => exact ⟨ivs_Hi_5_1_32, hpr_Hi_5_1_32⟩
  | 33 => exact ⟨ivs_Hi_5_1_33, hpr_Hi_5_1_33⟩
  | 34 => exact ⟨ivs_Hi_5_1_34, hpr_Hi_5_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB158, yT158)
  | 1 => (yB166, yT166)
  | 3 => (yB185, yT185)
  | 4 => (yB227, yT227)
  | 6 => (yB119, yT119)
  | 8 => (yB254, yT254)
  | 12 => (yB176, yT176)
  | 13 => (yB129, yT129)
  | 15 => (yB157, yT157)
  | 17 => (yB149, yT149)
  | 56 => (yB228, yT228)
  | 115 => (yB182, yT182)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_4_2_2_0 : statsWU 228 71 31 = (253872, 33299872, 11596208, 5188489648) := by decide +kernel
private theorem hst_Up_4_2_2_4 : statsWU 208 59 27 = (165858, 19623604, 6331934, 2779997374) := by decide +kernel
private theorem hst_Up_4_2_2_8 : statsWU 193 54 23 = (128256, 14057024, 4451484, 1847254336) := by decide +kernel
private def ivs_Up_4_2_2 : List AQInterval := [⟨8,157,7,258538,354419,0,0,0⟩,⟨4,168,7,354420,415496,14102070939,13729501128,0⟩,⟨4,170,7,415497,492059,2315107133,1960025966,0⟩,⟨4,173,7,492060,558945,2777085349,2413233658,0⟩,⟨4,175,7,558946,600658,0,0,0⟩,⟨8,163,6,600659,689744,311398100,72361224,0⟩,⟨8,165,6,689745,738884,677387609,434088938,0⟩,⟨4,178,6,738885,823901,6083244066,5781528036,0⟩,⟨4,181,6,823902,910081,7056725321,6747309873,0⟩,⟨4,184,6,910082,1000295,0,0,0⟩,⟨0,207,7,1000296,1069111,0,0,0⟩,⟨0,210,7,1069112,1137025,388625858,0,0⟩,⟨0,168,0,1137026,4770000,0,0,0⟩]
private def mask_Up_4_2_2 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 8)))
private def pSt_Up_4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (253872, 33299872, 11596208, 5188489648)
  | 4 => (165858, 19623604, 6331934, 2779997374)
  | 8 => (128256, 14057024, 4451484, 1847254336)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_2 : checkProfileFor 3301 true 2 4 2 ivs_Up_4_2_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_2) (mask := mask_Up_4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Up_4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_2_4.symm | inr hi => subst hi; exact hst_Up_4_2_2_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_3_0 : statsWU 227 71 31 = (252560, 33000736, 11534752, 5120286640) := by decide +kernel
private theorem hst_Up_4_2_3_3 : statsWU 213 65 31 = (203280, 24847760, 8557456, 3614247840) := by decide +kernel
private theorem hst_Up_4_2_3_4 : statsWU 207 59 27 = (164934, 19431412, 6295856, 2740021438) := by decide +kernel
private theorem hst_Up_4_2_3_8 : statsWU 192 54 23 = (127488, 13908800, 4424216, 1818647104) := by decide +kernel
private def ivs_Up_4_2_3 : List AQInterval := [⟨4,173,7,389609,551504,2696085349,2332255096,0⟩,⟨4,175,7,551505,592613,0,0,0⟩,⟨8,162,6,592614,655204,146403366,0,0⟩,⟨8,164,6,655205,708329,470392847,229228448,0⟩,⟨8,166,6,708330,753083,842382388,596967310,0⟩,⟨4,179,6,753084,846153,6386237804,6081955566,0⟩,⟨4,182,6,846154,928112,7389719104,7077747373,0⟩,⟨4,184,6,928113,992373,0,0,0⟩,⟨0,207,7,992374,1059972,0,0,0⟩,⟨0,209,7,1059973,1105825,0,0,0⟩,⟨3,194,6,1105826,1183163,518086996,155487046,0⟩,⟨3,197,6,1183164,1267191,2304564723,1932649565,0⟩,⟨0,168,0,1267192,4770000,0,0,0⟩]
private def mask_Up_4_2_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (252560, 33000736, 11534752, 5120286640)
  | 3 => (203280, 24847760, 8557456, 3614247840)
  | 4 => (164934, 19431412, 6295856, 2740021438)
  | 8 => (127488, 13908800, 4424216, 1818647104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_3 : checkProfileFor 3301 true 3 4 2 ivs_Up_4_2_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_3) (mask := mask_Up_4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Up_4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_3_4.symm | inr hi => subst hi; exact hst_Up_4_2_3_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_4_0 : statsWU 226 71 31 = (251248, 32702912, 11473296, 5052680592) := by decide +kernel
private theorem hst_Up_4_2_4_3 : statsWU 212 65 31 = (202160, 24609200, 8509152, 3563434560) := by decide +kernel
private theorem hst_Up_4_2_4_4 : statsWU 206 59 27 = (164010, 19240144, 6259778, 2700428962) := by decide +kernel
private theorem hst_Up_4_2_4_8 : statsWU 191 54 23 = (126720, 13761344, 4396948, 1790335552) := by decide +kernel
private def ivs_Up_4_2_4 : List AQInterval := [⟨4,178,7,520680,598001,3252549540,2874355827,0⟩,⟨8,163,6,598002,674632,285898100,46867973,0⟩,⟨8,165,6,674633,723427,609887609,366606803,0⟩,⟨8,167,6,723428,764565,0,0,0⟩,⟨4,179,6,764566,836569,6377237804,6072957948,0⟩,⟨4,181,6,836570,894056,7013225321,6703821386,0⟩,⟨4,183,6,894057,942622,7695712906,7381199581,0⟩,⟨4,185,6,942623,1010322,0,0,0⟩,⟨0,207,7,1010323,1049586,0,0,0⟩,⟨0,209,7,1049587,1094935,0,0,0⟩,⟨3,194,6,1094936,1173375,501586996,138991413,0⟩,⟨3,197,6,1173376,1259621,2246064723,1874165048,0⟩,⟨0,210,6,1259622,1371125,4069877713,3623252316,0⟩,⟨0,213,6,1371126,1457574,6517851912,6060335614,0⟩,⟨0,168,0,1457575,4770000,0,0,0⟩]
private def mask_Up_4_2_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (251248, 32702912, 11473296, 5052680592)
  | 3 => (202160, 24609200, 8509152, 3563434560)
  | 4 => (164010, 19240144, 6259778, 2700428962)
  | 8 => (126720, 13761344, 4396948, 1790335552)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_4 : checkProfileFor 3301 true 4 4 2 ivs_Up_4_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_4) (mask := mask_Up_4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Up_4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_4_4.symm | inr hi => subst hi; exact hst_Up_4_2_4_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_5_0 : statsWU 225 71 31 = (249936, 32406400, 11411840, 4985668880) := by decide +kernel
private theorem hst_Up_4_2_5_3 : statsWU 211 65 31 = (201040, 24371760, 8460848, 3513097280) := by decide +kernel
private theorem hst_Up_4_2_5_4 : statsWU 205 59 27 = (163086, 19049800, 6223700, 2661218098) := by decide +kernel
private theorem hst_Up_4_2_5_8 : statsWU 190 54 23 = (125952, 13614656, 4369680, 1762318144) := by decide +kernel
private def ivs_Up_4_2_5 : List AQInterval := [⟨8,167,6,651751,750401,861877186,614391753,0⟩,⟨4,178,6,750402,790147,6068244066,5766532006,0⟩,⟨4,180,6,790148,857094,6662231555,6355395416,0⟩,⟨4,182,6,857095,910378,7290719104,6978773575,0⟩,⟨4,184,6,910379,974559,0,0,0⟩,⟨4,186,6,974560,1026431,0,0,0⟩,⟨4,188,6,1026432,1070482,0,0,0⟩,⟨3,193,6,1070483,1104150,14957049996,14575939524,0⟩,⟨3,194,6,1104151,1163318,474586996,111998559,0⟩,⟨3,196,6,1163319,1223507,1589072125,1220284930,0⟩,⟨3,198,6,1223508,1275358,2757557346,2382593625,0⟩,⟨0,210,6,1275359,1361315,4029377713,3582763035,0⟩,⟨0,213,6,1361316,1449954,6414351912,5956863007,0⟩,⟨0,216,6,1449955,1536184,0,0,0⟩,⟨0,219,6,1536185,1613473,0,0,0⟩,⟨0,167,0,1613474,4770000,0,0,0⟩]
private def mask_Up_4_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (249936, 32406400, 11411840, 4985668880)
  | 3 => (201040, 24371760, 8460848, 3513097280)
  | 4 => (163086, 19049800, 6223700, 2661218098)
  | 8 => (125952, 13614656, 4369680, 1762318144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_5 : checkProfileFor 3301 true 5 4 2 ivs_Up_4_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_5) (mask := mask_Up_4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Up_4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_5_4.symm | inr hi => subst hi; exact hst_Up_4_2_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_6_0 : statsWU 224 71 31 = (248624, 32111200, 11350384, 4919248880) := by decide +kernel
private theorem hst_Up_4_2_6_3 : statsWU 210 65 31 = (199920, 24135440, 8412544, 3463233760) := by decide +kernel
private theorem hst_Up_4_2_6_4 : statsWU 204 59 27 = (162162, 18860380, 6187622, 2622386998) := by decide +kernel
private theorem hst_Up_4_2_6_8 : statsWU 189 54 23 = (125184, 13468736, 4342412, 1734593344) := by decide +kernel
private theorem hst_Up_4_2_6_12 : statsWU 204 67 29 = (200655, 23709855, 8624695, 3313558755) := by decide +kernel
private def ivs_Up_4_2_6 : List AQInterval := [⟨4,183,6,782822,921841,7512712906,7198248015,0⟩,⟨4,184,6,921842,962832,0,0,0⟩,⟨4,186,6,962833,1014500,0,0,0⟩,⟨4,187,6,1014501,1037335,0,0,0⟩,⟨8,171,5,1037336,1078591,8402491849,8198531908,0⟩,⟨8,172,5,1078592,1134068,229009401,34180857,0⟩,⟨3,196,6,1134069,1213840,1509572125,1140805971,0⟩,⟨3,198,6,1213841,1266078,2625557346,2250628561,0⟩,⟨0,210,6,1266079,1351325,3970877713,3524278518,0⟩,⟨0,213,6,1351326,1441420,6282351912,5824897943,0⟩,⟨0,216,6,1441421,1527719,0,0,0⟩,⟨0,219,6,1527720,1604714,0,0,0⟩,⟨12,198,5,1604715,1714605,16358211155,16040710008,0⟩,⟨0,215,5,1714606,1851112,22455546819,22071190475,0⟩,⟨0,168,0,1851113,4770000,0,0,0⟩]
private def mask_Up_4_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Up_4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (248624, 32111200, 11350384, 4919248880)
  | 3 => (199920, 24135440, 8412544, 3463233760)
  | 4 => (162162, 18860380, 6187622, 2622386998)
  | 8 => (125184, 13468736, 4342412, 1734593344)
  | 12 => (200655, 23709855, 8624695, 3313558755)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_6 : checkProfileFor 3301 true 6 4 2 ivs_Up_4_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_6) (mask := mask_Up_4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_254.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Up_4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_6_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_6_8.symm | inr hi => subst hi; exact hst_Up_4_2_6_12.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_7_0 : statsWU 223 71 31 = (247312, 31817312, 11288928, 4853417968) := by decide +kernel
private theorem hst_Up_4_2_7_1 : statsWU 193 69 31 = (199056, 22510384, 8818096, 2988592256) := by decide +kernel
private theorem hst_Up_4_2_7_3 : statsWU 209 65 31 = (198800, 23900240, 8364240, 3413841760) := by decide +kernel
private theorem hst_Up_4_2_7_4 : statsWU 203 59 27 = (161238, 18671884, 6151544, 2583933814) := by decide +kernel
private theorem hst_Up_4_2_7_8 : statsWU 188 54 23 = (124416, 13323584, 4315144, 1707159616) := by decide +kernel
private theorem hst_Up_4_2_7_12 : statsWU 203 67 29 = (199485, 23471175, 8573030, 3264868035) := by decide +kernel
private def ivs_Up_4_2_7 : List AQInterval := [⟨4,187,6,913893,1019238,0,0,0⟩,⟨8,171,5,1019239,1059828,8361991849,8158042627,0⟩,⟨8,172,5,1059829,1087969,8678487490,8472723978,0⟩,⟨8,173,5,1087970,1160412,532004999,335348667,0⟩,⟨3,196,6,1160413,1200856,1406072125,1037333364,0⟩,⟨3,198,6,1200857,1254109,2462057346,2087171834,0⟩,⟨3,200,6,1254110,1296581,3540542675,3159547333,0⟩,⟨0,211,6,1296582,1372941,4624869087,4174672278,0⟩,⟨0,214,6,1372942,1458397,6879343367,6418339027,0⟩,⟨0,217,6,1458398,1544982,0,0,0⟩,⟨0,220,6,1544983,1618338,0,0,0⟩,⟨12,198,5,1618339,1742942,1494742941,1193794709,0⟩,⟨1,194,5,1742943,1852109,3936732405,3630955065,0⟩,⟨0,219,5,1852110,2004935,9632053976,9253932914,0⟩,⟨0,168,0,2004936,4770000,0,0,0⟩]
private def mask_Up_4_2_7 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8) || ((i == 12))))))
private def pSt_Up_4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247312, 31817312, 11288928, 4853417968)
  | 1 => (199056, 22510384, 8818096, 2988592256)
  | 3 => (198800, 23900240, 8364240, 3413841760)
  | 4 => (161238, 18671884, 6151544, 2583933814)
  | 8 => (124416, 13323584, 4315144, 1707159616)
  | 12 => (199485, 23471175, 8573030, 3264868035)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_7 : checkProfileFor 3301 true 7 4 2 ivs_Up_4_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_7) (mask := mask_Up_4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_254.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Up_4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_7_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_7_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_7_8.symm | inr hi => subst hi; exact hst_Up_4_2_7_12.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_8_0 : statsWU 222 71 31 = (246000, 31524736, 11227472, 4788173520) := by decide +kernel
private theorem hst_Up_4_2_8_1 : statsWU 192 69 31 = (197808, 22269520, 8761152, 2942105504) := by decide +kernel
private theorem hst_Up_4_2_8_3 : statsWU 208 65 31 = (197680, 23666160, 8315936, 3364919040) := by decide +kernel
private theorem hst_Up_4_2_8_8 : statsWU 187 54 23 = (123648, 13179200, 4287876, 1680015424) := by decide +kernel
private theorem hst_Up_4_2_8_12 : statsWU 202 67 29 = (198315, 23233665, 8521365, 3216653505) := by decide +kernel
private theorem hst_Up_4_2_8_56 : statsWU 222 59 26 = (177633, 22265325, 6771447, 3358977759) := by decide +kernel
private def ivs_Up_4_2_8 : List AQInterval := [⟨56,204,6,1044964,1112570,323123106,0,0⟩,⟨56,205,6,1112571,1124644,0,0,0⟩,⟨8,174,5,1124645,1180398,827500605,629021646,0⟩,⟨3,197,6,1180399,1213840,1767564723,1395791691,0⟩,⟨3,198,6,1213841,1239325,2264057346,1889224238,0⟩,⟨3,199,6,1239326,1260313,2762049996,2384167134,0⟩,⟨3,200,6,1260314,1281574,0,0,0⟩,⟨0,211,6,1281575,1359684,4492869087,4042707214,0⟩,⟨0,213,6,1359685,1421359,5920851912,5463493620,0⟩,⟨0,215,6,1421360,1472918,7368334853,6903821033,0⟩,⟨0,217,6,1472919,1534044,0,0,0⟩,⟨0,219,6,1534045,1583609,0,0,0⟩,⟨12,197,5,1583610,1665389,15065217459,14750561214,0⟩,⟨12,199,5,1665390,1770101,2238736534,1935047811,0⟩,⟨1,195,5,1770102,1873814,4565225821,4256668290,0⟩,⟨0,220,5,1873815,2030102,10571046819,10189835906,0⟩,⟨0,224,5,2030103,2182683,0,0,0⟩,⟨0,168,0,2182684,4770000,0,0,0⟩]
private def mask_Up_4_2_8 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8) || ((i == 12) || ((i == 56))))))
private def pSt_Up_4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (246000, 31524736, 11227472, 4788173520)
  | 1 => (197808, 22269520, 8761152, 2942105504)
  | 3 => (197680, 23666160, 8315936, 3364919040)
  | 8 => (123648, 13179200, 4287876, 1680015424)
  | 12 => (198315, 23233665, 8521365, 3216653505)
  | 56 => (177633, 22265325, 6771447, 3358977759)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_8 : checkProfileFor 3301 true 8 4 2 ivs_Up_4_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_8) (mask := mask_Up_4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_254.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_228.symm)
    (by intro i hi; unfold mask_Up_4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_8_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_8_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_8_12.symm | inr hi => subst hi; exact hst_Up_4_2_8_56.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_9_0 : statsWU 221 71 31 = (244688, 31233472, 11166016, 4723512912) := by decide +kernel
private theorem hst_Up_4_2_9_1 : statsWU 191 69 31 = (196560, 22029904, 8704208, 2896099232) := by decide +kernel
private theorem hst_Up_4_2_9_4 : statsWU 201 59 27 = (159390, 18297664, 6079388, 2508153802) := by decide +kernel
private theorem hst_Up_4_2_9_12 : statsWU 201 67 29 = (197145, 22997325, 8469700, 3168912825) := by decide +kernel
private theorem hst_Up_4_2_9_115 : statsWU 221 66 28 = (213759, 27036178, 9056903, 4076779226) := by decide +kernel
private def ivs_Up_4_2_9 : List AQInterval := [⟨115,210,6,1176035,1286191,6319959726,5905297990,0⟩,⟨115,211,6,1286192,1319936,0,0,0⟩,⟨0,212,6,1319937,1377738,5005860486,4552148242,0⟩,⟨0,214,6,1377739,1435915,6363343367,5902475595,0⟩,⟨0,216,6,1435916,1494486,0,0,0⟩,⟨0,218,6,1494487,1545958,0,0,0⟩,⟨4,196,5,1545959,1605463,132857024,0,0⟩,⟨12,198,5,1605464,1682671,15585711155,15268414463,0⟩,⟨12,200,5,1682672,1794559,2915230150,2608827932,0⟩,⟨1,196,5,1794560,1903227,0,0,0⟩,⟨0,221,5,1903228,2053103,11454539685,11070262741,0⟩,⟨0,225,5,2053104,2208842,0,0,0⟩,⟨1,195,4,2208843,2454059,12024893867,11781076317,0⟩,⟨0,168,0,2454060,4770000,0,0,0⟩]
private def mask_Up_4_2_9 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12) || ((i == 115)))))
private def pSt_Up_4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244688, 31233472, 11166016, 4723512912)
  | 1 => (196560, 22029904, 8704208, 2896099232)
  | 4 => (159390, 18297664, 6079388, 2508153802)
  | 12 => (197145, 22997325, 8469700, 3168912825)
  | 115 => (213759, 27036178, 9056903, 4076779226)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_9 : checkProfileFor 3301 true 9 4 2 ivs_Up_4_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_9) (mask := mask_Up_4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_182.symm)
    (by intro i hi; unfold mask_Up_4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_9_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_9_12.symm | inr hi => subst hi; exact hst_Up_4_2_9_115.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_10_0 : statsWU 220 71 31 = (243376, 30943520, 11104560, 4659433520) := by decide +kernel
private theorem hst_Up_4_2_10_1 : statsWU 190 69 31 = (195312, 21791536, 8647264, 2850570944) := by decide +kernel
private theorem hst_Up_4_2_10_4 : statsWU 200 59 27 = (158466, 18111940, 6043310, 2470823278) := by decide +kernel
private theorem hst_Up_4_2_10_12 : statsWU 200 67 29 = (195975, 22762155, 8418035, 3121643655) := by decide +kernel
private def ivs_Up_4_2_10 : List AQInterval := [⟨0,214,6,1307106,1418675,6039343367,5578561347,0⟩,⟨0,215,6,1418676,1443798,6670834853,6206505638,0⟩,⟨0,216,6,1443799,1476849,0,0,0⟩,⟨0,217,6,1476850,1503564,0,0,0⟩,⟨4,195,5,1503565,1557538,0,0,0⟩,⟨4,197,5,1557539,1620093,567851835,310379867,0⟩,⟨12,198,5,1620094,1707990,1194742941,893874109,0⟩,⟨12,201,5,1707991,1816728,3503223791,3194141426,0⟩,⟨0,218,5,1816729,1943959,8459061155,8084100610,0⟩,⟨0,222,5,1943960,2074581,12261532576,11874219773,0⟩,⟨0,226,5,2074582,2234136,0,0,0⟩,⟨1,195,4,2234137,2446237,11828393867,11584628324,0⟩,⟨1,200,4,2446238,2682547,3864888558,3621123015,0⟩,⟨0,168,0,2682548,4770000,0,0,0⟩]
private def mask_Up_4_2_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Up_4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243376, 30943520, 11104560, 4659433520)
  | 1 => (195312, 21791536, 8647264, 2850570944)
  | 4 => (158466, 18111940, 6043310, 2470823278)
  | 12 => (195975, 22762155, 8418035, 3121643655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_10 : checkProfileFor 3301 true 10 4 2 ivs_Up_4_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_10) (mask := mask_Up_4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Up_4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_10_4.symm | inr hi => subst hi; exact hst_Up_4_2_10_12.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_11_6 : statsWU 244 78 36 = (327746, 46162865, 16517318, 7704788203) := by decide +kernel
private theorem hst_Up_4_2_11_13 : statsWU 219 76 32 = (270270, 34537140, 13120382, 5194336950) := by decide +kernel
private theorem hst_Up_4_2_11_15 : statsWU 235 71 32 = (264660, 35647480, 12134628, 5717559100) := by decide +kernel
private theorem hst_Up_4_2_11_17 : statsWU 235 72 32 = (270600, 36510254, 12562308, 5859181834) := by decide +kernel
private def ivs_Up_4_2_11 : List AQInterval := [⟨15,230,6,1438177,1577067,0,0,0⟩,⟨17,232,6,1577068,1633374,2760204870,2245307383,0⟩,⟨6,240,6,1633375,1714563,4774500004,4177737544,0⟩,⟨6,243,6,1714564,1804961,7679968929,7070100705,0⟩,⟨6,246,6,1804962,1891445,0,0,0⟩,⟨13,220,5,1891446,2021522,18891449121,18469249943,0⟩,⟨13,224,5,2021523,2190988,4707457060,4292163697,0⟩,⟨13,229,5,2190989,2361160,0,0,0⟩,⟨6,251,5,2361161,2541699,1345745665,847418164,0⟩,⟨13,224,4,2541700,2834102,22481168824,22145241716,0⟩,⟨6,186,0,2834103,4770000,0,0,0⟩]
private def mask_Up_4_2_11 (i : Nat) : Bool := (i == 6) || ((i == 13) || ((i == 15) || ((i == 17))))
private def pSt_Up_4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (327746, 46162865, 16517318, 7704788203)
  | 13 => (270270, 34537140, 13120382, 5194336950)
  | 15 => (264660, 35647480, 12134628, 5717559100)
  | 17 => (270600, 36510254, 12562308, 5859181834)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_11 : checkProfileFor 3301 true 11 4 2 ivs_Up_4_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_11) (mask := mask_Up_4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_119.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_129.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Up_4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_11_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_11_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_11_15.symm | inr hi => subst hi; exact hst_Up_4_2_11_17.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_12_6 : statsWU 243 78 36 = (326155, 45774661, 16435067, 7610066427) := by decide +kernel
private theorem hst_Up_4_2_12_13 : statsWU 218 76 32 = (268785, 34211925, 13046176, 5123114865) := by decide +kernel
private theorem hst_Up_4_2_12_17 : statsWU 234 72 32 = (269247, 36192299, 12497936, 5784462409) := by decide +kernel
private def ivs_Up_4_2_12 : List AQInterval := [⟨17,234,6,1569248,1659379,3796687179,3274492038,0⟩,⟨6,241,6,1659380,1736030,5542489620,4941401448,0⟩,⟨6,244,6,1736031,1821363,8327958626,7713828607,0⟩,⟨6,247,6,1821364,1908760,0,0,0⟩,⟨13,221,5,1908761,2045173,19572441214,19146922719,0⟩,⟨13,224,5,2045174,2182729,4410457060,3995242303,0⟩,⟨13,228,5,2182730,2320790,0,0,0⟩,⟨6,250,5,2320791,2466492,20587711226,20070618726,0⟩,⟨6,254,5,2466493,2626304,5148219800,4638617499,0⟩,⟨13,226,4,2626305,2899521,25199156121,24857466558,0⟩,⟨6,185,0,2899522,4770000,0,0,0⟩]
private def mask_Up_4_2_12 (i : Nat) : Bool := (i == 6) || ((i == 13) || ((i == 17)))
private def pSt_Up_4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (326155, 45774661, 16435067, 7610066427)
  | 13 => (268785, 34211925, 13046176, 5123114865)
  | 17 => (269247, 36192299, 12497936, 5784462409)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_12 : checkProfileFor 3301 true 12 4 2 ivs_Up_4_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_12) (mask := mask_Up_4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_119.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_129.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Up_4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_12_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_12_13.symm | inr hi => subst hi; exact hst_Up_4_2_12_17.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_13_0 : statsWU 217 71 31 = (239440, 30081536, 10920192, 4470656400) := by decide +kernel
private theorem hst_Up_4_2_13_1 : statsWU 187 69 31 = (191568, 21083920, 8476432, 2716829024) := by decide +kernel
private theorem hst_Up_4_2_13_12 : statsWU 197 67 29 = (192465, 22063665, 8263040, 2982641805) := by decide +kernel
private def ivs_Up_4_2_13 : List AQInterval := [⟨12,202,5,1700319,1808291,3254217459,2942687192,0⟩,⟨0,218,5,1808292,1907859,8082561155,7707700257,0⟩,⟨0,221,5,1907860,2017064,10641539685,10257477915,0⟩,⟨0,224,5,2017065,2140496,0,0,0⟩,⟨0,227,5,2140497,2239634,0,0,0⟩,⟨1,195,4,2239635,2421554,11033393867,10789838734,0⟩,⟨1,200,4,2421555,2662483,3069888558,2826333425,0⟩,⟨1,205,4,2662484,2861800,0,0,0⟩,⟨1,193,3,2861801,3219046,34459039429,34267072461,0⟩,⟨0,168,0,3219047,4770000,0,0,0⟩]
private def mask_Up_4_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239440, 30081536, 10920192, 4470656400)
  | 1 => (191568, 21083920, 8476432, 2716829024)
  | 12 => (192465, 22063665, 8263040, 2982641805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_13 : checkProfileFor 3301 true 13 4 2 ivs_Up_4_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_13) (mask := mask_Up_4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Up_4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_2_13_1.symm | inr hi => subst hi; exact hst_Up_4_2_13_12.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_14_0 : statsWU 216 71 31 = (238128, 29796832, 10858736, 4408875632) := by decide +kernel
private theorem hst_Up_4_2_14_1 : statsWU 186 69 31 = (190320, 20850544, 8419488, 2673187712) := by decide +kernel
private def ivs_Up_4_2_14 : List AQInterval := [⟨0,219,5,1831390,1934235,8718553976,8340674687,0⟩,⟨0,221,5,1934236,2005561,10344539685,9960556521,0⟩,⟨0,223,5,2005562,2094404,0,0,0⟩,⟨0,226,5,2094405,2196944,0,0,0⟩,⟨1,195,4,2196945,2412181,10691393867,10447929250,0⟩,⟨1,199,4,2412182,2617245,1673393867,1432316014,0⟩,⟨1,204,4,2617246,2815756,0,0,0⟩,⟨0,230,4,2815757,3039140,7772234592,7466310362,0⟩,⟨1,196,3,3039141,3413550,26971039429,26781054285,0⟩,⟨0,168,0,3413551,4770000,0,0,0⟩]
private def mask_Up_4_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238128, 29796832, 10858736, 4408875632)
  | 1 => (190320, 20850544, 8419488, 2673187712)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_14 : checkProfileFor 3301 true 14 4 2 ivs_Up_4_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_14) (mask := mask_Up_4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_14_0.symm | inr hi => subst hi; exact hst_Up_4_2_14_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_15_0 : statsWU 215 71 31 = (236816, 29513440, 10797280, 4347662960) := by decide +kernel
private theorem hst_Up_4_2_15_1 : statsWU 185 69 31 = (189072, 20618416, 8362544, 2630011904) := by decide +kernel
private def ivs_Up_4_2_15 : List AQInterval := [⟨0,223,5,1962461,2051811,11510025494,11120100034,0⟩,⟨0,225,5,2051812,2152680,0,0,0⟩,⟨0,228,5,2152681,2247178,0,0,0⟩,⟨1,196,4,2247179,2444409,11274888558,11029161835,0⟩,⟨1,200,4,2444410,2647219,2343888558,2100525573,0⟩,⟨1,205,4,2647220,2843519,0,0,0⟩,⟨0,230,4,2843520,3032289,7658234592,7352340534,0⟩,⟨1,196,3,3032290,3401460,26746039429,26556113835,0⟩,⟨1,202,3,3401461,3804967,12191539429,12005465926,0⟩,⟨0,169,0,3804968,4770000,0,0,0⟩]
private def mask_Up_4_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236816, 29513440, 10797280, 4347662960)
  | 1 => (189072, 20618416, 8362544, 2630011904)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_15 : checkProfileFor 3301 true 15 4 2 ivs_Up_4_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_15) (mask := mask_Up_4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_15_0.symm | inr hi => subst hi; exact hst_Up_4_2_15_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_16_0 : statsWU 214 71 31 = (235504, 29231360, 10735824, 4287015760) := by decide +kernel
private theorem hst_Up_4_2_16_1 : statsWU 184 69 31 = (187824, 20387536, 8305600, 2587299104) := by decide +kernel
private def ivs_Up_4_2_16 : List AQInterval := [⟨0,228,5,2093532,2232163,0,0,0⟩,⟨1,195,4,2232164,2391239,9878393867,9635144424,0⟩,⟨1,199,4,2391240,2601152,947393867,706508162,0⟩,⟨1,204,4,2601153,2796853,0,0,0⟩,⟨0,229,4,2796854,2988598,6393740309,6090450571,0⟩,⟨1,195,3,2988599,3347761,25216043401,25028099631,0⟩,⟨1,201,3,3347762,3754716,10661543401,10477451722,0⟩,⟨0,168,0,3754717,4770000,0,0,0⟩]
private def mask_Up_4_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235504, 29231360, 10735824, 4287015760)
  | 1 => (187824, 20387536, 8305600, 2587299104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_16 : checkProfileFor 3301 true 16 4 2 ivs_Up_4_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_16) (mask := mask_Up_4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_16_0.symm | inr hi => subst hi; exact hst_Up_4_2_16_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_17_0 : statsWU 213 71 31 = (234192, 28950592, 10674368, 4226931408) := by decide +kernel
private theorem hst_Up_4_2_17_1 : statsWU 183 69 31 = (186576, 20157904, 8248656, 2545046816) := by decide +kernel
private def ivs_Up_4_2_17 : List AQInterval := [⟨1,196,4,2224603,2422765,10271388558,10025927428,0⟩,⟨1,200,4,2422766,2631056,1437888558,1194765361,0⟩,⟨1,205,4,2631057,2821883,0,0,0⟩,⟨0,230,4,2821884,3017176,7352234592,7046421522,0⟩,⟨1,195,3,3017177,3340407,24959543401,24771667518,0⟩,⟨1,201,3,3340408,3748431,10465043401,10281003729,0⟩,⟨1,187,2,3748432,4592111,54725694272,54589836108,0⟩,⟨0,171,0,4592112,4770000,0,0,0⟩]
private def mask_Up_4_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234192, 28950592, 10674368, 4226931408)
  | 1 => (186576, 20157904, 8248656, 2545046816)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_17 : checkProfileFor 3301 true 17 4 2 ivs_Up_4_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_17) (mask := mask_Up_4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_17_0.symm | inr hi => subst hi; exact hst_Up_4_2_17_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_18_0 : statsWU 212 71 31 = (232880, 28671136, 10612912, 4167407280) := by decide +kernel
private theorem hst_Up_4_2_18_1 : statsWU 182 69 31 = (185328, 19929520, 8191712, 2503252544) := by decide +kernel
private def ivs_Up_4_2_18 : List AQInterval := [⟨1,199,4,2355674,2580958,41393867,0,0⟩,⟨1,203,4,2580959,2738458,0,0,0⟩,⟨0,228,4,2738459,2934297,5016746044,4716097547,0⟩,⟨1,194,3,2934298,3282334,23459547393,23273653334,0⟩,⟨1,200,3,3282335,3695582,8965047393,8782989545,0⟩,⟨1,207,3,3695583,4094976,0,0,0⟩,⟨0,167,0,4094977,4770000,0,0,0⟩]
private def mask_Up_4_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232880, 28671136, 10612912, 4167407280)
  | 1 => (185328, 19929520, 8191712, 2503252544)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_18 : checkProfileFor 3301 true 18 4 2 ivs_Up_4_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_18) (mask := mask_Up_4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_18_0.symm | inr hi => subst hi; exact hst_Up_4_2_18_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_19_0 : statsWU 211 71 31 = (231568, 28392992, 10551456, 4108440752) := by decide +kernel
private theorem hst_Up_4_2_19_1 : statsWU 181 69 31 = (184080, 19702384, 8134768, 2461913792) := by decide +kernel
private def ivs_Up_4_2_19 : List AQInterval := [⟨1,201,4,2486745,2648137,1134883276,889743319,0⟩,⟨1,205,4,2648138,2795680,0,0,0⟩,⟨0,229,4,2795681,2965145,5891240309,5588083566,0⟩,⟨1,194,3,2965146,3273736,23170047393,22984229955,0⟩,⟨1,200,3,3273737,3688906,8740047393,8558049095,0⟩,⟨1,207,3,3688907,4087623,0,0,0⟩,⟨1,191,2,4087624,4770000,43493694272,43360808844,0⟩]
private def mask_Up_4_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231568, 28392992, 10551456, 4108440752)
  | 1 => (184080, 19702384, 8134768, 2461913792)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_19 : checkProfileFor 3301 true 19 4 2 ivs_Up_4_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_19) (mask := mask_Up_4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_19_0.symm | inr hi => subst hi; exact hst_Up_4_2_19_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_20_0 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hst_Up_4_2_20_1 : statsWU 180 69 31 = (182832, 19476496, 8077824, 2421028064) := by decide +kernel
private def ivs_Up_4_2_20 : List AQInterval := [⟨1,206,4,2617816,2812140,0,0,0⟩,⟨0,230,4,2812141,2993288,6662234592,6356604142,0⟩,⟨1,195,3,2993289,3316540,23984543401,23796925568,0⟩,⟨1,201,3,3316541,3729156,9694043401,9510207787,0⟩,⟨1,208,3,3729157,4128114,0,0,0⟩,⟨1,191,2,4128115,4770000,34846199595,34717716103,0⟩]
private def mask_Up_4_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (182832, 19476496, 8077824, 2421028064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_20 : checkProfileFor 3301 true 20 4 2 ivs_Up_4_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_20) (mask := mask_Up_4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_20_0.symm | inr hi => subst hi; exact hst_Up_4_2_20_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_21_0 : statsWU 209 71 31 = (228944, 27840640, 10428544, 3992170000) := by decide +kernel
private theorem hst_Up_4_2_21_1 : statsWU 179 69 31 = (181584, 19251856, 8020880, 2380592864) := by decide +kernel
private def ivs_Up_4_2_21 : List AQInterval := [⟨0,228,4,2748887,2907068,4424246044,4123754362,0⟩,⟨1,193,3,2907069,3199795,21374551404,21190801542,0⟩,⟨1,199,3,3199796,3566755,17626039429,17438527595,0⟩,⟨1,205,3,3566756,3959124,3412039429,3228289567,0⟩,⟨1,212,3,3959125,4302270,0,0,0⟩,⟨1,193,2,4302271,4770000,29230199595,29103202471,0⟩]
private def mask_Up_4_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228944, 27840640, 10428544, 3992170000)
  | 1 => (181584, 19251856, 8020880, 2380592864)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_21 : checkProfileFor 3301 true 21 4 2 ivs_Up_4_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_21) (mask := mask_Up_4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_21_0.symm | inr hi => subst hi; exact hst_Up_4_2_21_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_22_0 : statsWU 208 71 31 = (227632, 27566432, 10367088, 3934860528) := by decide +kernel
private theorem hst_Up_4_2_22_1 : statsWU 178 69 31 = (180336, 19028464, 7963936, 2340605696) := by decide +kernel
private def ivs_Up_4_2_22 : List AQInterval := [⟨0,231,4,2879958,3029871,0,0,0⟩,⟨1,195,3,3029872,3299731,23143043401,22955648285,0⟩,⟨1,200,3,3299732,3667689,7870047393,7688279355,0⟩,⟨1,207,3,3667690,4064149,0,0,0⟩,⟨1,214,3,4064150,4374333,0,0,0⟩,⟨1,193,2,4374334,4770000,29131199595,29004228673,0⟩]
private def mask_Up_4_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227632, 27566432, 10367088, 3934860528)
  | 1 => (180336, 19028464, 7963936, 2340605696)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_22 : checkProfileFor 3301 true 22 4 2 ivs_Up_4_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_22) (mask := mask_Up_4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_22_0.symm | inr hi => subst hi; exact hst_Up_4_2_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_23_1 : statsWU 177 69 31 = (179088, 18806320, 7906992, 2301064064) := by decide +kernel
private def ivs_Up_4_2_23 : List AQInterval := [⟨1,195,3,3011029,3290271,22658543401,22471276516,0⟩,⟨1,200,3,3290272,3660468,7508547393,7326875032,0⟩,⟨1,207,3,3660469,4055388,0,0,0⟩,⟨1,214,3,4055389,4364400,0,0,0⟩,⟨1,193,2,4364401,4770000,29014199595,28887259639,0⟩]
private def mask_Up_4_2_23 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (179088, 18806320, 7906992, 2301064064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_23 : checkProfileFor 3301 true 23 4 2 ivs_Up_4_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_23) (mask := mask_Up_4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_2_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_24_0 : statsWU 206 71 31 = (225008, 27021952, 10244176, 3821880272) := by decide +kernel
private theorem hst_Up_4_2_24_1 : statsWU 176 69 31 = (177840, 18585424, 7850048, 2261965472) := by decide +kernel
private def ivs_Up_4_2_24 : List AQInterval := [⟨1,197,3,3142100,3446094,14155047393,13971615925,0⟩,⟨1,203,3,3446095,3850171,20547393,0,0⟩,⟨1,210,3,3850172,4184913,0,0,0⟩,⟨0,237,3,4184914,4582513,0,0,0⟩,⟨1,195,2,4582514,4770000,23398199595,23272746007,0⟩]
private def mask_Up_4_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225008, 27021952, 10244176, 3821880272)
  | 1 => (177840, 18585424, 7850048, 2261965472)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_24 : checkProfileFor 3301 true 24 4 2 ivs_Up_4_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_24) (mask := mask_Up_4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_24_0.symm | inr hi => subst hi; exact hst_Up_4_2_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_25_1 : statsWU 175 69 31 = (176592, 18365776, 7793104, 2223307424) := by decide +kernel
private def ivs_Up_4_2_25 : List AQInterval := [⟨1,200,3,3273171,3644690,6667047393,6485597749,0⟩,⟨1,206,3,3644691,3989723,0,0,0⟩,⟨1,213,3,3989724,4304257,0,0,0⟩,⟨1,192,2,4304258,4770000,27281702275,27156284814,0⟩]
private def mask_Up_4_2_25 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176592, 18365776, 7793104, 2223307424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_25 : checkProfileFor 3301 true 25 4 2 ivs_Up_4_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_25) (mask := mask_Up_4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_2_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_26_0 : statsWU 204 71 31 = (222384, 26482720, 10121264, 3711067440) := by decide +kernel
private theorem hst_Up_4_2_26_1 : statsWU 174 69 31 = (175344, 18147376, 7736160, 2185087424) := by decide +kernel
private def ivs_Up_4_2_26 : List AQInterval := [⟨1,202,3,3404242,3732081,8107039429,7922046957,0⟩,⟨1,208,3,3732082,4072887,0,0,0⟩,⟨0,235,3,4072888,4433897,7218928082,6989965875,0⟩,⟨1,193,2,4433898,4770000,28540199595,28413385091,0⟩]
private def mask_Up_4_2_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222384, 26482720, 10121264, 3711067440)
  | 1 => (175344, 18147376, 7736160, 2185087424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_26 : checkProfileFor 3301 true 26 4 2 ivs_Up_4_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_26) (mask := mask_Up_4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_26_0.symm | inr hi => subst hi; exact hst_Up_4_2_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_27_0 : statsWU 203 71 31 = (221072, 26215072, 10059808, 3656467248) := by decide +kernel
private theorem hst_Up_4_2_27_1 : statsWU 173 69 31 = (174096, 17930224, 7679216, 2147302976) := by decide +kernel
private def ivs_Up_4_2_27 : List AQInterval := [⟨1,204,3,3535313,3871207,0,0,0⟩,⟨1,210,3,3871208,4149589,0,0,0⟩,⟨0,236,3,4149590,4508555,0,0,0⟩,⟨1,194,2,4508556,4770000,21508202275,21384312867,0⟩]
private def mask_Up_4_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221072, 26215072, 10059808, 3656467248)
  | 1 => (174096, 17930224, 7679216, 2147302976)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_27 : checkProfileFor 3301 true 27 4 2 ivs_Up_4_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_27) (mask := mask_Up_4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_27_0.symm | inr hi => subst hi; exact hst_Up_4_2_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_28_1 : statsWU 172 69 31 = (172848, 17714320, 7622272, 2109951584) := by decide +kernel
private def ivs_Up_4_2_28 : List AQInterval := [⟨1,206,3,3666384,3958106,0,0,0⟩,⟨1,212,3,3958107,4218640,0,0,0⟩,⟨1,191,2,4218641,4770000,33466199595,33338081343,0⟩]
private def mask_Up_4_2_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (172848, 17714320, 7622272, 2109951584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_28 : checkProfileFor 3301 true 28 4 2 ivs_Up_4_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_28) (mask := mask_Up_4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_29_0 : statsWU 201 71 31 = (218448, 25683712, 9936896, 3548866192) := by decide +kernel
private theorem hst_Up_4_2_29_1 : statsWU 171 69 31 = (171600, 17499664, 7565328, 2073030752) := by decide +kernel
private def ivs_Up_4_2_29 : List AQInterval := [⟨1,209,3,3797455,4078859,0,0,0⟩,⟨0,235,3,4078860,4412517,6540928082,6312145319,0⟩,⟨1,193,2,4412518,4770000,27850199595,27723567711,0⟩]
private def mask_Up_4_2_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218448, 25683712, 9936896, 3548866192)
  | 1 => (171600, 17499664, 7565328, 2073030752)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_29 : checkProfileFor 3301 true 29 4 2 ivs_Up_4_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_29) (mask := mask_Up_4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_29_0.symm | inr hi => subst hi; exact hst_Up_4_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_30_0 : statsWU 200 71 31 = (217136, 25420000, 9875440, 3495860080) := by decide +kernel
private theorem hst_Up_4_2_30_1 : statsWU 170 69 31 = (170352, 17286256, 7508384, 2036537984) := by decide +kernel
private def ivs_Up_4_2_30 : List AQInterval := [⟨0,232,3,3928526,4210019,13799428082,13568724236,0⟩,⟨1,191,2,4210020,4770000,32866199595,32738240143,0⟩]
private def mask_Up_4_2_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217136, 25420000, 9875440, 3495860080)
  | 1 => (170352, 17286256, 7508384, 2036537984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_30 : checkProfileFor 3301 true 30 4 2 ivs_Up_4_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_30) (mask := mask_Up_4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_30_0.symm | inr hi => subst hi; exact hst_Up_4_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_31_0 : statsWU 199 71 31 = (215824, 25157600, 9813984, 3443380080) := by decide +kernel
private theorem hst_Up_4_2_31_1 : statsWU 169 69 31 = (169104, 17074096, 7451440, 2000470784) := by decide +kernel
private def ivs_Up_4_2_31 : List AQInterval := [⟨0,234,3,4059597,4352468,4821932377,4595309691,0⟩,⟨1,192,2,4352469,4770000,25969202275,25844132189,0⟩]
private def mask_Up_4_2_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215824, 25157600, 9813984, 3443380080)
  | 1 => (169104, 17074096, 7451440, 2000470784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_31 : checkProfileFor 3301 true 31 4 2 ivs_Up_4_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_31) (mask := mask_Up_4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_31_0.symm | inr hi => subst hi; exact hst_Up_4_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_32_0 : statsWU 198 71 31 = (214512, 24896512, 9752528, 3391423568) := by decide +kernel
private theorem hst_Up_4_2_32_1 : statsWU 168 69 31 = (167856, 16863184, 7394496, 1964826656) := by decide +kernel
private def ivs_Up_4_2_32 : List AQInterval := [⟨0,237,3,4190668,4515277,0,0,0⟩,⟨1,194,2,4515278,4770000,20353202275,20229618557,0⟩]
private def mask_Up_4_2_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214512, 24896512, 9752528, 3391423568)
  | 1 => (167856, 16863184, 7394496, 1964826656)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_32 : checkProfileFor 3301 true 32 4 2 ivs_Up_4_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_32) (mask := mask_Up_4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_2_32_0.symm | inr hi => subst hi; exact hst_Up_4_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_33_1 : statsWU 167 69 31 = (166608, 16653520, 7337552, 1929603104) := by decide +kernel
private def ivs_Up_4_2_33 : List AQInterval := [⟨1,192,2,4321739,4770000,25307702275,25182807266,0⟩]
private def mask_Up_4_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166608, 16653520, 7337552, 1929603104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_33 : checkProfileFor 3301 true 33 4 2 ivs_Up_4_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_33) (mask := mask_Up_4_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_2_34_1 : statsWU 166 69 31 = (165360, 16445104, 7280608, 1894797632) := by decide +kernel
private def ivs_Up_4_2_34 : List AQInterval := [⟨1,194,2,4452810,4770000,27274196927,27146658295,0⟩]
private def mask_Up_4_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165360, 16445104, 7280608, 1894797632)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_2_34 : checkProfileFor 3301 true 34 4 2 ivs_Up_4_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_2) (ySt := yStLit) (pSt := pSt_Up_4_2_34) (mask := mask_Up_4_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Up_4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_2_34_1.symm)
    (by decide +kernel)

theorem groupUp_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_Up_4_2_2, hpr_Up_4_2_2⟩
  | 3 => exact ⟨ivs_Up_4_2_3, hpr_Up_4_2_3⟩
  | 4 => exact ⟨ivs_Up_4_2_4, hpr_Up_4_2_4⟩
  | 5 => exact ⟨ivs_Up_4_2_5, hpr_Up_4_2_5⟩
  | 6 => exact ⟨ivs_Up_4_2_6, hpr_Up_4_2_6⟩
  | 7 => exact ⟨ivs_Up_4_2_7, hpr_Up_4_2_7⟩
  | 8 => exact ⟨ivs_Up_4_2_8, hpr_Up_4_2_8⟩
  | 9 => exact ⟨ivs_Up_4_2_9, hpr_Up_4_2_9⟩
  | 10 => exact ⟨ivs_Up_4_2_10, hpr_Up_4_2_10⟩
  | 11 => exact ⟨ivs_Up_4_2_11, hpr_Up_4_2_11⟩
  | 12 => exact ⟨ivs_Up_4_2_12, hpr_Up_4_2_12⟩
  | 13 => exact ⟨ivs_Up_4_2_13, hpr_Up_4_2_13⟩
  | 14 => exact ⟨ivs_Up_4_2_14, hpr_Up_4_2_14⟩
  | 15 => exact ⟨ivs_Up_4_2_15, hpr_Up_4_2_15⟩
  | 16 => exact ⟨ivs_Up_4_2_16, hpr_Up_4_2_16⟩
  | 17 => exact ⟨ivs_Up_4_2_17, hpr_Up_4_2_17⟩
  | 18 => exact ⟨ivs_Up_4_2_18, hpr_Up_4_2_18⟩
  | 19 => exact ⟨ivs_Up_4_2_19, hpr_Up_4_2_19⟩
  | 20 => exact ⟨ivs_Up_4_2_20, hpr_Up_4_2_20⟩
  | 21 => exact ⟨ivs_Up_4_2_21, hpr_Up_4_2_21⟩
  | 22 => exact ⟨ivs_Up_4_2_22, hpr_Up_4_2_22⟩
  | 23 => exact ⟨ivs_Up_4_2_23, hpr_Up_4_2_23⟩
  | 24 => exact ⟨ivs_Up_4_2_24, hpr_Up_4_2_24⟩
  | 25 => exact ⟨ivs_Up_4_2_25, hpr_Up_4_2_25⟩
  | 26 => exact ⟨ivs_Up_4_2_26, hpr_Up_4_2_26⟩
  | 27 => exact ⟨ivs_Up_4_2_27, hpr_Up_4_2_27⟩
  | 28 => exact ⟨ivs_Up_4_2_28, hpr_Up_4_2_28⟩
  | 29 => exact ⟨ivs_Up_4_2_29, hpr_Up_4_2_29⟩
  | 30 => exact ⟨ivs_Up_4_2_30, hpr_Up_4_2_30⟩
  | 31 => exact ⟨ivs_Up_4_2_31, hpr_Up_4_2_31⟩
  | 32 => exact ⟨ivs_Up_4_2_32, hpr_Up_4_2_32⟩
  | 33 => exact ⟨ivs_Up_4_2_33, hpr_Up_4_2_33⟩
  | 34 => exact ⟨ivs_Up_4_2_34, hpr_Up_4_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
