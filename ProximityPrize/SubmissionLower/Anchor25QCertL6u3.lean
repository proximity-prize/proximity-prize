import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g6_3_0 := baseRank_94_44
private abbrev pT_g6_3_0 := tailRank_94_44
private theorem hpT_g6_3_0 : buildWUTables 94 44 = (pB_g6_3_0, pT_g6_3_0) := rank_eq_94_44
private abbrev pB_g6_3_1 := baseRank_65_28
private abbrev pT_g6_3_1 := tailRank_65_28
private theorem hpT_g6_3_1 : buildWUTables 65 28 = (pB_g6_3_1, pT_g6_3_1) := rank_eq_65_28
private abbrev pB_g6_3_2 := baseRank_87_40
private abbrev pT_g6_3_2 := tailRank_87_40
private theorem hpT_g6_3_2 : buildWUTables 87 40 = (pB_g6_3_2, pT_g6_3_2) := rank_eq_87_40
private abbrev pB_g6_3_10 := baseRank_52_22
private abbrev pT_g6_3_10 := tailRank_52_22
private theorem hpT_g6_3_10 : buildWUTables 52 22 = (pB_g6_3_10, pT_g6_3_10) := rank_eq_52_22
private abbrev pB_g6_3_11 := baseRank_82_40
private abbrev pT_g6_3_11 := tailRank_82_40
private theorem hpT_g6_3_11 : buildWUTables 82 40 = (pB_g6_3_11, pT_g6_3_11) := rank_eq_82_40
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 1 => (pB_g6_3_1, pT_g6_3_1)
  | 2 => (pB_g6_3_2, pT_g6_3_2)
  | 10 => (pB_g6_3_10, pT_g6_3_10)
  | 11 => (pB_g6_3_11, pT_g6_3_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_2 : statsWU 297 87 40 = (500856, 84944128, 28229484, 17192593304) := groupStats_297_87_40
private theorem hst_g6_3_3_11 : statsWU 281 82 40 = (424883, 68147002, 22632861, 13048833922) := groupStats_281_82_40
private def ivs_g6_3_3 : List AQInterval := [⟨2, 251, 7, 385407, 902955, 0, 0, 0⟩, ⟨2, 252, 7, 902956, 919245, 0, 0, 0⟩, ⟨11, 243, 6, 919246, 1227691, 0, 0, 0⟩, ⟨11, 244, 5, 1227692, 1500900, 82288301219, 81597550597, 0⟩, ⟨11, 244, 5, 1500901, 1573345, 28570401141, 27929982576, 0⟩, ⟨11, 215, 1, 1573346, 5662275, 451053670182, 450833198217, 0⟩, ⟨11, 212, 1, 5662276, 6000000, 0, 0, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (500856, 84944128, 28229484, 17192593304)
  | 11 => (424883, 68147002, 22632861, 13048833922)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon false 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_3_2.symm | inr hi => subst hi; exact hst_g6_3_3_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_2 : statsWU 296 87 40 = (498888, 84359632, 28115996, 17018997992) := groupStats_296_87_40
private theorem hst_g6_3_4_11 : statsWU 280 82 40 = (423120, 67651599, 22536798, 12909625679) := groupStats_280_82_40
private def ivs_g6_3_4 : List AQInterval := [⟨11, 234, 6, 516478, 664908, 85021873677, 84160846182, 0⟩, ⟨11, 237, 6, 664909, 967737, 59031908514, 58189870323, 0⟩, ⟨11, 237, 6, 967738, 1056714, 2118051192, 1343953596, 0⟩, ⟨2, 256, 6, 1056715, 1285047, 0, 0, 0⟩, ⟨11, 246, 5, 1285048, 1603401, 57406330974, 56732332164, 0⟩, ⟨11, 245, 4, 1603402, 2000120, 145770644921, 145203742816, 0⟩, ⟨11, 245, 4, 2000121, 2332283, 0, 0, 0⟩, ⟨11, 227, 2, 2332284, 6000000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (498888, 84359632, 28115996, 17018997992)
  | 11 => (423120, 67651599, 22536798, 12909625679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon false 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_4_2.symm | inr hi => subst hi; exact hst_g6_3_4_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_2 : statsWU 295 87 40 = (496920, 83777104, 28002508, 16846569704) := groupStats_295_87_40
private theorem hst_g6_3_5_11 : statsWU 279 82 40 = (421357, 67157959, 22440735, 12771406479) := groupStats_279_82_40
private def ivs_g6_3_5 : List AQInterval := [⟨11, 240, 6, 647549, 921691, 60339873677, 59483745559, 0⟩, ⟨11, 243, 6, 921692, 1207023, 0, 0, 0⟩, ⟨2, 262, 6, 1207024, 1440404, 0, 0, 0⟩, ⟨11, 251, 5, 1440405, 1789457, 36250330974, 35580531630, 0⟩, ⟨11, 251, 5, 1789458, 1821396, 0, 0, 0⟩, ⟨11, 239, 3, 1821397, 2573399, 216385004556, 215946860667, 0⟩, ⟨11, 237, 3, 2573400, 3309883, 0, 0, 0⟩, ⟨11, 229, 2, 3309884, 6000000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (496920, 83777104, 28002508, 16846569704)
  | 11 => (421357, 67157959, 22440735, 12771406479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon false 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_5_2.symm | inr hi => subst hi; exact hst_g6_3_5_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_2 : statsWU 294 87 40 = (494952, 83196544, 27889020, 16675304504) := groupStats_294_87_40
private theorem hst_g6_3_6_11 : statsWU 278 82 40 = (419594, 66666082, 22344672, 12634172796) := groupStats_278_82_40
private def ivs_g6_3_6 : List AQInterval := [⟨11, 244, 6, 778620, 1219462, 0, 0, 0⟩, ⟨11, 247, 6, 1219463, 1284796, 0, 0, 0⟩, ⟨2, 267, 6, 1284797, 1548566, 0, 0, 0⟩, ⟨11, 253, 5, 1548567, 1881769, 0, 0, 0⟩, ⟨11, 254, 5, 1881770, 1916210, 0, 0, 0⟩, ⟨11, 252, 4, 1916211, 2309207, 108782652846, 108226239084, 0⟩, ⟨11, 252, 4, 2309208, 2519701, 0, 0, 0⟩, ⟨11, 230, 2, 2519702, 6000000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (494952, 83196544, 27889020, 16675304504)
  | 11 => (419594, 66666082, 22344672, 12634172796)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon false 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_6_2.symm | inr hi => subst hi; exact hst_g6_3_6_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_2 : statsWU 293 87 40 = (492984, 82617952, 27775532, 16505198456) := groupStats_293_87_40
private theorem hst_g6_3_7_11 : statsWU 277 82 40 = (417831, 66175968, 22248609, 12497921104) := groupStats_277_82_40
private def ivs_g6_3_7 : List AQInterval := [⟨2, 263, 6, 909691, 1332246, 79152727573, 78161353862, 0⟩, ⟨2, 262, 6, 1332247, 1420444, 0, 0, 0⟩, ⟨11, 249, 5, 1420445, 1653509, 60630301219, 59943849710, 0⟩, ⟨11, 248, 5, 1653510, 1683836, 6426411225, 5794391592, 0⟩, ⟨11, 257, 5, 1683837, 2003811, 0, 0, 0⟩, ⟨11, 253, 4, 2003812, 2408016, 62150708826, 61625775576, 0⟩, ⟨11, 254, 4, 2408017, 2530449, 0, 0, 0⟩, ⟨11, 232, 2, 2530450, 6000000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (492984, 82617952, 27775532, 16505198456)
  | 11 => (417831, 66175968, 22248609, 12497921104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon false 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_7_2.symm | inr hi => subst hi; exact hst_g6_3_7_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_2 : statsWU 292 87 40 = (491016, 82041328, 27662044, 16336247624) := groupStats_292_87_40
private theorem hst_g6_3_8_11 : statsWU 276 82 40 = (416068, 65687617, 22152546, 12362647877) := groupStats_276_82_40
private def ivs_g6_3_8 : List AQInterval := [⟨2, 265, 6, 1040762, 1480692, 0, 0, 0⟩, ⟨2, 268, 6, 1480693, 1543182, 0, 0, 0⟩, ⟨11, 254, 5, 1543183, 1838605, 39474301219, 38792049176, 0⟩, ⟨11, 253, 5, 1838606, 1858789, 0, 0, 0⟩, ⟨2, 274, 5, 1858790, 2213876, 0, 0, 0⟩, ⟨11, 260, 4, 2213877, 2662898, 73522652846, 72973238194, 0⟩, ⟨11, 259, 4, 2662899, 2738914, 0, 0, 0⟩, ⟨11, 233, 2, 2738915, 6000000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491016, 82041328, 27662044, 16336247624)
  | 11 => (416068, 65687617, 22152546, 12362647877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon false 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_8_2.symm | inr hi => subst hi; exact hst_g6_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_2 : statsWU 291 87 40 = (489048, 81466672, 27548556, 16168448072) := groupStats_291_87_40
private theorem hst_g6_3_9_11 : statsWU 275 82 40 = (414305, 65201029, 22056483, 12228349589) := groupStats_275_82_40
private def ivs_g6_3_9 : List AQInterval := [⟨2, 270, 6, 1171833, 1552158, 0, 0, 0⟩, ⟨11, 254, 5, 1552159, 1825099, 39228301219, 38546098007, 0⟩, ⟨11, 254, 5, 1825100, 1881353, 0, 0, 0⟩, ⟨2, 274, 5, 1881354, 2204593, 0, 0, 0⟩, ⟨2, 275, 5, 2204594, 2236544, 0, 0, 0⟩, ⟨11, 259, 4, 2236545, 2600326, 71784660792, 71238745695, 0⟩, ⟨11, 259, 4, 2600327, 2680462, 23862724942, 23351789912, 0⟩, ⟨11, 235, 2, 2680463, 6000000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489048, 81466672, 27548556, 16168448072)
  | 11 => (414305, 65201029, 22056483, 12228349589)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon false 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_9_2.symm | inr hi => subst hi; exact hst_g6_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_0 : statsWU 295 94 44 = (571455, 97276635, 34766235, 19621311345) := groupStats_295_94_44
private theorem hst_g6_3_10_2 : statsWU 290 87 40 = (487080, 80893984, 27435068, 16001795864) := groupStats_290_87_40
private theorem hst_g6_3_10_11 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) := groupStats_274_82_40
private def ivs_g6_3_10 : List AQInterval := [⟨0, 275, 6, 1302904, 1586987, 69584399118, 68463815802, 0⟩, ⟨0, 276, 6, 1586988, 1697968, 0, 0, 0⟩, ⟨11, 257, 5, 1697969, 1968628, 0, 0, 0⟩, ⟨2, 277, 5, 1968629, 2288470, 0, 0, 0⟩, ⟨2, 278, 5, 2288471, 2318363, 0, 0, 0⟩, ⟨11, 260, 4, 2318364, 2713955, 25366716879, 24852282294, 0⟩, ⟨11, 261, 4, 2713956, 2772310, 3274741093, 2774304728, 0⟩, ⟨0, 256, 2, 2772311, 4505826, 682869491307, 682424021577, 0⟩, ⟨0, 253, 2, 4505827, 6000000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571455, 97276635, 34766235, 19621311345)
  | 2 => (487080, 80893984, 27435068, 16001795864)
  | 11 => (412542, 64716204, 21960420, 12095022714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon false 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_2.symm | inr hi => subst hi; exact hst_g6_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_0 : statsWU 294 94 44 = (569160, 96599610, 34623060, 19421588970) := groupStats_294_94_44
private theorem hst_g6_3_11_2 : statsWU 289 87 40 = (485112, 80323264, 27321580, 15836287064) := groupStats_289_87_40
private theorem hst_g6_3_11_11 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) := groupStats_273_82_40
private def ivs_g6_3_11 : List AQInterval := [⟨11, 254, 5, 1433975, 1792140, 38594301219, 37912223856, 0⟩, ⟨11, 255, 5, 1792141, 1887865, 0, 0, 0⟩, ⟨2, 274, 5, 1887866, 2183561, 0, 0, 0⟩, ⟨0, 286, 5, 2183562, 2504107, 0, 0, 0⟩, ⟨11, 265, 4, 2504108, 2943154, 9260708826, 8746274241, 0⟩, ⟨11, 266, 4, 2943155, 2992266, 0, 0, 0⟩, ⟨11, 238, 2, 2992267, 6000000, 0, 0, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (569160, 96599610, 34623060, 19421588970)
  | 2 => (485112, 80323264, 27321580, 15836287064)
  | 11 => (410779, 64233142, 21864357, 11962663726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon false 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_11_2.symm | inr hi => subst hi; exact hst_g6_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_2 : statsWU 288 87 40 = (483144, 79754512, 27208092, 15671917736) := groupStats_288_87_40
private theorem hst_g6_3_12_11 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) := groupStats_272_82_40
private def ivs_g6_3_12 : List AQInterval := [⟨11, 257, 5, 1565046, 1814304, 41114271719, 40419982636, 0⟩, ⟨11, 260, 5, 1814305, 2031176, 0, 0, 0⟩, ⟨2, 279, 5, 2031177, 2325599, 0, 0, 0⟩, ⟨11, 259, 4, 2325600, 2637263, 23862724942, 23351789912, 0⟩, ⟨11, 261, 4, 2637264, 2739378, 0, 0, 0⟩, ⟨11, 271, 4, 2739379, 3187830, 0, 0, 0⟩, ⟨11, 239, 2, 3187831, 6000000, 0, 0, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483144, 79754512, 27208092, 15671917736)
  | 11 => (409016, 63751843, 21768294, 11831269099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon false 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_12_2.symm | inr hi => subst hi; exact hst_g6_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_0 : statsWU 292 94 44 = (564570, 95252445, 34336710, 19026194895) := groupStats_292_94_44
private theorem hst_g6_3_13_11 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) := groupStats_271_82_40
private def ivs_g6_3_13 : List AQInterval := [⟨11, 263, 5, 1696117, 2090721, 0, 0, 0⟩, ⟨0, 284, 5, 2090722, 2353633, 88247309479, 87327024176, 0⟩, ⟨0, 285, 5, 2353634, 2447570, 0, 0, 0⟩, ⟨11, 264, 4, 2447571, 2785899, 55550652846, 55004805636, 0⟩, ⟨11, 264, 4, 2785900, 2875980, 0, 0, 0⟩, ⟨0, 289, 4, 2875981, 3363053, 70526243454, 69820144812, 0⟩, ⟨0, 289, 4, 3363054, 3386073, 18193484436, 17510148186, 0⟩, ⟨0, 254, 2, 3386074, 6000000, 0, 0, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (564570, 95252445, 34336710, 19026194895)
  | 11 => (407253, 63272307, 21672231, 11700835307)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon false 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_13_0.symm | inr hi => subst hi; exact hst_g6_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_0 : statsWU 291 94 44 = (562275, 94582305, 34193535, 18830514015) := groupStats_291_94_44
private theorem hst_g6_3_14_2 : statsWU 286 87 40 = (479208, 78622912, 26981116, 15346581752) := groupStats_286_87_40
private theorem hst_g6_3_14_11 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private def ivs_g6_3_14 : List AQInterval := [⟨2, 279, 5, 1827188, 2205213, 57655577380, 56845444094, 0⟩, ⟨2, 279, 5, 2205214, 2299564, 0, 0, 0⟩, ⟨0, 289, 5, 2299565, 2572336, 0, 0, 0⟩, ⟨11, 266, 4, 2572337, 2954749, 0, 0, 0⟩, ⟨11, 267, 4, 2954750, 2999382, 0, 0, 0⟩, ⟨0, 292, 4, 2999383, 3510477, 29841453672, 29144459034, 0⟩, ⟨0, 293, 4, 3510478, 3565851, 0, 0, 0⟩, ⟨0, 255, 2, 3565852, 6000000, 0, 0, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (562275, 94582305, 34193535, 18830514015)
  | 2 => (479208, 78622912, 26981116, 15346581752)
  | 11 => (405490, 62794534, 21576168, 11571358824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon false 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_14_2.symm | inr hi => subst hi; exact hst_g6_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_0 : statsWU 290 94 44 = (559980, 93914460, 34050360, 18636171120) := groupStats_290_94_44
private theorem hst_g6_3_15_2 : statsWU 285 87 40 = (477240, 78060064, 26867628, 15185607224) := groupStats_285_87_40
private theorem hst_g6_3_15_11 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) := groupStats_269_82_40
private def ivs_g6_3_15 : List AQInterval := [⟨2, 281, 5, 1958259, 2337184, 0, 0, 0⟩, ⟨2, 283, 5, 2337185, 2384540, 0, 0, 0⟩, ⟨0, 293, 5, 2384541, 2684423, 0, 0, 0⟩, ⟨0, 294, 5, 2684424, 2713523, 0, 0, 0⟩, ⟨11, 271, 4, 2713524, 3118700, 18674660792, 18139288030, 0⟩, ⟨11, 271, 4, 3118701, 3153594, 0, 0, 0⟩, ⟨0, 296, 4, 3153595, 3689902, 0, 0, 0⟩, ⟨0, 297, 4, 3689903, 3732936, 0, 0, 0⟩, ⟨0, 256, 2, 3732937, 6000000, 0, 0, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (559980, 93914460, 34050360, 18636171120)
  | 2 => (477240, 78060064, 26867628, 15185607224)
  | 11 => (403727, 62318524, 21480105, 11442836124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon false 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_15_2.symm | inr hi => subst hi; exact hst_g6_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_0 : statsWU 289 94 44 = (557685, 93248910, 33907185, 18443161620) := groupStats_289_94_44
private theorem hst_g6_3_16_11 : statsWU 268 82 40 = (401964, 61844277, 21384042, 11315263681) := groupStats_268_82_40
private def ivs_g6_3_16 : List AQInterval := [⟨0, 288, 5, 2089330, 2376978, 94330459730, 93389669377, 0⟩, ⟨0, 288, 5, 2376979, 2513305, 0, 0, 0⟩, ⟨11, 265, 4, 2513306, 2839199, 32940676740, 32408803533, 0⟩, ⟨11, 273, 4, 2839200, 3219199, 0, 0, 0⟩, ⟨0, 298, 4, 3219200, 3766449, 0, 0, 0⟩, ⟨0, 299, 4, 3766450, 3805466, 0, 0, 0⟩, ⟨0, 266, 2, 3805467, 5298547, 539154301395, 538730666268, 0⟩, ⟨0, 263, 2, 5298548, 6000000, 0, 0, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (557685, 93248910, 33907185, 18443161620)
  | 11 => (401964, 61844277, 21384042, 11315263681)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon false 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_16_0.symm | inr hi => subst hi; exact hst_g6_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_0 : statsWU 288 94 44 = (555390, 92585655, 33764010, 18251480925) := groupStats_288_94_44
private theorem hst_g6_3_17_10 : statsWU 163 52 22 = (98394, 9254027, 3272854, 1032571591) := groupStats_163_52_22
private theorem hst_g6_3_17_11 : statsWU 267 82 40 = (400201, 61371793, 21287979, 11188637969) := groupStats_267_82_40
private def ivs_g6_3_17 : List AQInterval := [⟨0, 292, 5, 2220401, 2625001, 0, 0, 0⟩, ⟨0, 294, 5, 2625002, 2682449, 0, 0, 0⟩, ⟨11, 268, 4, 2682450, 3000634, 0, 0, 0⟩, ⟨11, 269, 4, 3000635, 3044313, 0, 0, 0⟩, ⟨0, 293, 4, 3044314, 3523450, 33454243454, 32752744057, 0⟩, ⟨0, 293, 4, 3523451, 3536321, 0, 0, 0⟩, ⟨10, 173, 2, 3536322, 4113903, 0, 0, 0⟩, ⟨10, 149, 1, 4113904, 6000000, 0, 0, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 0) || ((i == 10) || ((i == 11)))
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555390, 92585655, 33764010, 18251480925)
  | 10 => (98394, 9254027, 3272854, 1032571591)
  | 11 => (400201, 61371793, 21287979, 11188637969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon false 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_10.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_17_10.symm | inr hi => subst hi; exact hst_g6_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_0 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) := groupStats_287_94_44
private theorem hst_g6_3_18_11 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) := groupStats_266_82_40
private def ivs_g6_3_18 : List AQInterval := [⟨0, 298, 5, 2351472, 2745060, 0, 0, 0⟩, ⟨11, 271, 4, 2745061, 3076371, 18214660792, 17679379340, 0⟩, ⟨11, 272, 4, 3076372, 3152648, 0, 0, 0⟩, ⟨0, 295, 4, 3152649, 3617440, 0, 0, 0⟩, ⟨0, 296, 4, 3617441, 3662005, 0, 0, 0⟩, ⟨11, 268, 3, 3662006, 4194742, 32761046731, 32376095681, 0⟩, ⟨11, 270, 3, 4194743, 4351570, 0, 0, 0⟩, ⟨11, 248, 2, 4351571, 6000000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553095, 91924695, 33620835, 18061124445)
  | 11 => (398438, 60901072, 21191916, 11062955462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon false 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_18_0.symm | inr hi => subst hi; exact hst_g6_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_0 : statsWU 286 94 44 = (550800, 91266030, 33477660, 17872087590) := groupStats_286_94_44
private theorem hst_g6_3_19_1 : statsWU 191 65 28 = (175769, 19537358, 7316033, 2560924576) := groupStats_191_65_28
private theorem hst_g6_3_19_10 : statsWU 161 52 22 = (96968, 9022302, 3224140, 994915922) := groupStats_161_52_22
private theorem hst_g6_3_19_11 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) := groupStats_265_82_40
private def ivs_g6_3_19 : List AQInterval := [⟨0, 297, 5, 2482543, 2694693, 0, 0, 0⟩, ⟨11, 269, 4, 2694694, 2990741, 15036676740, 14508357477, 0⟩, ⟨11, 270, 4, 2990742, 3054774, 0, 0, 0⟩, ⟨0, 294, 4, 3054775, 3495749, 88161392702, 87432957649, 0⟩, ⟨0, 294, 4, 3495750, 3561155, 0, 0, 0⟩, ⟨10, 173, 2, 3561156, 4088434, 0, 0, 0⟩, ⟨1, 202, 2, 4088435, 4996366, 31350090778, 31223440235, 0⟩, ⟨1, 202, 2, 4996367, 5158222, 0, 0, 0⟩, ⟨1, 213, 2, 5158223, 6000000, 0, 0, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550800, 91266030, 33477660, 17872087590)
  | 1 => (175769, 19537358, 7316033, 2560924576)
  | 10 => (96968, 9022302, 3224140, 994915922)
  | 11 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon false 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_10.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_19_10.symm | inr hi => subst hi; exact hst_g6_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_0 : statsWU 285 94 44 = (548505, 90609660, 33334485, 17684365770) := groupStats_285_94_44
private theorem hst_g6_3_20_1 : statsWU 190 65 28 = (174667, 19326876, 7268850, 2520722514) := groupStats_190_65_28
private theorem hst_g6_3_20_11 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private def ivs_g6_3_20 : List AQInterval := [⟨11, 269, 4, 2613614, 2888127, 37818644921, 37273171288, 0⟩, ⟨11, 269, 4, 2888128, 2991526, 0, 0, 0⟩, ⟨0, 292, 4, 2991527, 3345179, 130458972583, 129717302741, 0⟩, ⟨0, 300, 4, 3345180, 3807705, 0, 0, 0⟩, ⟨1, 196, 2, 3807706, 4418385, 47663695886, 47537049313, 0⟩, ⟨1, 197, 2, 4418386, 4651446, 0, 0, 0⟩, ⟨1, 173, 1, 4651447, 6000000, 0, 0, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (548505, 90609660, 33334485, 17684365770)
  | 1 => (174667, 19326876, 7268850, 2520722514)
  | 11 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon false 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_20_1.symm | inr hi => subst hi; exact hst_g6_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_0 : statsWU 284 94 44 = (546210, 89955585, 33191310, 17497954395) := groupStats_284_94_44
private theorem hst_g6_3_21_1 : statsWU 189 65 28 = (173565, 19117496, 7221667, 2480940314) := groupStats_189_65_28
private theorem hst_g6_3_21_10 : statsWU 159 52 22 = (95542, 8793429, 3175426, 958181449) := groupStats_159_52_22
private theorem hst_g6_3_21_11 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g6_3_21 : List AQInterval := [⟨11, 274, 4, 2744685, 3096540, 21556637018, 21011253901, 0⟩, ⟨11, 274, 4, 3096541, 3177251, 0, 0, 0⟩, ⟨0, 295, 4, 3177252, 3584871, 0, 0, 0⟩, ⟨0, 296, 4, 3584872, 3630337, 0, 0, 0⟩, ⟨10, 174, 2, 3630338, 4124600, 0, 0, 0⟩, ⟨1, 202, 2, 4124601, 4967141, 31270090778, 31143450160, 0⟩, ⟨1, 202, 2, 4967142, 5103605, 0, 0, 0⟩, ⟨1, 216, 2, 5103606, 6000000, 0, 0, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (546210, 89955585, 33191310, 17497954395)
  | 1 => (173565, 19117496, 7221667, 2480940314)
  | 10 => (95542, 8793429, 3175426, 958181449)
  | 11 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon false 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_10.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_21_10.symm | inr hi => subst hi; exact hst_g6_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_0 : statsWU 283 94 44 = (543915, 89303805, 33048135, 17312848875) := groupStats_283_94_44
private theorem hst_g6_3_22_1 : statsWU 188 65 28 = (172463, 18909218, 7174484, 2441575772) := groupStats_188_65_28
private theorem hst_g6_3_22_11 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g6_3_22 : List AQInterval := [⟨11, 277, 4, 2875756, 3241977, 2558644921, 2020170398, 0⟩, ⟨0, 298, 4, 3241978, 3707360, 0, 0, 0⟩, ⟨0, 299, 4, 3707361, 3748488, 0, 0, 0⟩, ⟨11, 270, 3, 3748489, 4253967, 36777034636, 36386484695, 0⟩, ⟨11, 271, 3, 4253968, 4357930, 0, 0, 0⟩, ⟨1, 205, 2, 4357931, 5289036, 7769293327, 7646580230, 0⟩, ⟨1, 205, 2, 5289037, 5319627, 0, 0, 0⟩, ⟨1, 216, 2, 5319628, 5997128, 0, 0, 0⟩, ⟨1, 217, 2, 5997129, 6000000, 0, 0, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543915, 89303805, 33048135, 17312848875)
  | 1 => (172463, 18909218, 7174484, 2441575772)
  | 11 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon false 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_22_1.symm | inr hi => subst hi; exact hst_g6_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_0 : statsWU 282 94 44 = (541620, 88654320, 32904960, 17129044620) := groupStats_282_94_44
private theorem hst_g6_3_23_1 : statsWU 187 65 28 = (171361, 18702042, 7127301, 2402626684) := groupStats_187_65_28
private def ivs_g6_3_23 : List AQInterval := [⟨0, 294, 4, 3006827, 3359507, 133111752584, 132361814026, 0⟩, ⟨0, 294, 4, 3359508, 3511190, 0, 0, 0⟩, ⟨0, 305, 4, 3511191, 3960178, 0, 0, 0⟩, ⟨1, 199, 2, 3960179, 4678401, 39270093327, 39143472162, 0⟩, ⟨1, 199, 2, 4678402, 4818128, 0, 0, 0⟩, ⟨1, 211, 2, 4818129, 5706214, 0, 0, 0⟩, ⟨1, 217, 2, 5706215, 6000000, 0, 0, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541620, 88654320, 32904960, 17129044620)
  | 1 => (171361, 18702042, 7127301, 2402626684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon false 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_23_0.symm | inr hi => subst hi; exact hst_g6_3_23_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_0 : statsWU 281 94 44 = (539325, 88007130, 32761785, 16946537040) := groupStats_281_94_44
private theorem hst_g6_3_24_1 : statsWU 186 65 28 = (170259, 18495968, 7080118, 2364090846) := groupStats_186_65_28
private def ivs_g6_3_24 : List AQInterval := [⟨0, 300, 4, 3137898, 3610083, 102641332716, 101887286796, 0⟩, ⟨0, 299, 4, 3610084, 3725699, 0, 0, 0⟩, ⟨0, 311, 4, 3725700, 4140960, 0, 0, 0⟩, ⟨1, 202, 2, 4140961, 4941384, 30998090778, 30871483905, 0⟩, ⟨1, 202, 2, 4941385, 5076849, 0, 0, 0⟩, ⟨0, 276, 2, 5076850, 6000000, 362053521722, 361659927982, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (539325, 88007130, 32761785, 16946537040)
  | 1 => (170259, 18495968, 7080118, 2364090846)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon false 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_24_0.symm | inr hi => subst hi; exact hst_g6_3_24_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_0 : statsWU 280 94 44 = (537030, 87362235, 32618610, 16765321545) := groupStats_280_94_44
private theorem hst_g6_3_25_1 : statsWU 185 65 28 = (169157, 18290996, 7032935, 2325966054) := groupStats_185_65_28
private def ivs_g6_3_25 : List AQInterval := [⟨0, 302, 4, 3268969, 3818998, 11239792702, 10520900735, 0⟩, ⟨0, 303, 4, 3818999, 3864921, 0, 0, 0⟩, ⟨1, 196, 2, 3864922, 4253410, 61954890778, 61824443327, 0⟩, ⟨1, 196, 2, 4253411, 4447999, 2175711405, 2060869230, 0⟩, ⟨1, 205, 2, 4448000, 5295272, 0, 0, 0⟩, ⟨1, 217, 2, 5295273, 6000000, 0, 0, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537030, 87362235, 32618610, 16765321545)
  | 1 => (169157, 18290996, 7032935, 2325966054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon false 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_25_0.symm | inr hi => subst hi; exact hst_g6_3_25_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_0 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) := groupStats_279_94_44
private def ivs_g6_3_26 : List AQInterval := [⟨0, 307, 4, 3400040, 3987679, 0, 0, 0⟩, ⟨0, 308, 4, 3987680, 4019492, 0, 0, 0⟩, ⟨0, 289, 3, 4019493, 4404859, 200373063497, 199817612857, 0⟩, ⟨0, 289, 3, 4404860, 4518214, 114830709470, 114304122715, 0⟩, ⟨0, 289, 3, 4518215, 4529860, 71717132632, 71205089972, 0⟩, ⟨0, 303, 3, 4529861, 5364719, 93909048306, 93360775029, 0⟩, ⟨0, 314, 3, 5364720, 6000000, 16539433195, 15994759517, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534735, 86719635, 32475435, 16585393545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon false 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_0 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) := groupStats_278_94_44
private def ivs_g6_3_27 : List AQInterval := [⟨0, 312, 4, 3531111, 4110075, 0, 0, 0⟩, ⟨0, 290, 3, 4110076, 4572476, 119262701772, 118732509066, 0⟩, ⟨0, 292, 3, 4572477, 4740295, 85454709470, 84931767175, 0⟩, ⟨0, 292, 3, 4740296, 4757410, 42341132632, 41832734432, 0⟩, ⟨0, 305, 3, 4757411, 5580767, 0, 0, 0⟩, ⟨0, 314, 3, 5580768, 6000000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532440, 86079330, 32332260, 16406748450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon false 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_0 : statsWU 277 94 44 = (530145, 85441320, 32189085, 16229381670) := groupStats_277_94_44
private def ivs_g6_3_28 : List AQInterval := [⟨0, 314, 4, 3662182, 4096396, 0, 0, 0⟩, ⟨0, 291, 3, 4096397, 4477098, 207886648306, 207324234683, 0⟩, ⟨0, 292, 3, 4477099, 4741431, 42305932632, 41797538799, 0⟩, ⟨0, 304, 3, 4741432, 5518468, 0, 0, 0⟩, ⟨0, 314, 3, 5518469, 6000000, 0, 0, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530145, 85441320, 32189085, 16229381670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon false 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_29_0 : statsWU 276 94 44 = (527850, 84805605, 32045910, 16053288615) := groupStats_276_94_44
private theorem hst_g6_3_29_1 : statsWU 181 65 28 = (164749, 17482128, 6844203, 2177533266) := groupStats_181_65_28
private def ivs_g6_3_29 : List AQInterval := [⟨0, 312, 4, 3793253, 4035102, 0, 0, 0⟩, ⟨1, 199, 2, 4035103, 4513144, 52383688239, 52253420232, 0⟩, ⟨1, 199, 2, 4513145, 4741801, 0, 0, 0⟩, ⟨1, 211, 2, 4741802, 5656833, 0, 0, 0⟩, ⟨1, 218, 2, 5656834, 6000000, 0, 0, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527850, 84805605, 32045910, 16053288615)
  | 1 => (164749, 17482128, 6844203, 2177533266)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_29 : checkProfileCanon false 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_29_0.symm | inr hi => subst hi; exact hst_g6_3_29_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_30_0 : statsWU 275 94 44 = (525555, 84172185, 31902735, 15878464695) := groupStats_275_94_44
private theorem hst_g6_3_30_1 : statsWU 180 65 28 = (163647, 17282666, 6797020, 2141430644) := groupStats_180_65_28
private def ivs_g6_3_30 : List AQInterval := [⟨0, 313, 4, 3924324, 3980488, 0, 0, 0⟩, ⟨1, 197, 2, 3980489, 4350370, 47942093327, 47814396292, 0⟩, ⟨1, 198, 2, 4350371, 4614511, 6425306205, 6307872414, 0⟩, ⟨1, 206, 2, 4614512, 5322687, 0, 0, 0⟩, ⟨1, 218, 2, 5322688, 6000000, 0, 0, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525555, 84172185, 31902735, 15878464695)
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon false 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_30_0.symm | inr hi => subst hi; exact hst_g6_3_30_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_1 : statsWU 179 65 28 = (162545, 17084306, 6749837, 2105725844) := groupStats_179_65_28
private def ivs_g6_3_31 : List AQInterval := [⟨1, 199, 2, 4055395, 4482933, 51346888239, 51216748860, 0⟩, ⟨1, 199, 2, 4482934, 4711352, 0, 0, 0⟩, ⟨1, 209, 2, 4711353, 5518792, 0, 0, 0⟩, ⟨1, 219, 2, 5518793, 6000000, 0, 0, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162545, 17084306, 6749837, 2105725844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_31 : checkProfileCanon false 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_31_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_32_1 : statsWU 178 65 28 = (161443, 16887048, 6702654, 2070416662) := groupStats_178_65_28
private def ivs_g6_3_32 : List AQInterval := [⟨1, 203, 2, 4186466, 4817538, 44505283195, 44373990134, 0⟩, ⟨1, 203, 2, 4817539, 5076514, 0, 0, 0⟩, ⟨1, 215, 2, 5076515, 5845449, 0, 0, 0⟩, ⟨1, 219, 2, 5845450, 6000000, 0, 0, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161443, 16887048, 6702654, 2070416662)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_32 : checkProfileCanon false 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_33_1 : statsWU 177 65 28 = (160341, 16690892, 6655471, 2035500894) := groupStats_177_65_28
private def ivs_g6_3_33 : List AQInterval := [⟨1, 205, 2, 4317537, 5116576, 20156488239, 20030218419, 0⟩, ⟨1, 205, 2, 5116577, 5218806, 0, 0, 0⟩, ⟨1, 217, 2, 5218807, 5922168, 0, 0, 0⟩, ⟨1, 220, 2, 5922169, 6000000, 0, 0, 0⟩]
private def mask_g6_3_33 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160341, 16690892, 6655471, 2035500894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_33 : checkProfileCanon false 33 6 3 ivs_g6_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_33) (mask := mask_g6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_33_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_34_1 : statsWU 176 65 28 = (159239, 16495838, 6608288, 2000976336) := groupStats_176_65_28
private def ivs_g6_3_34 : List AQInterval := [⟨1, 207, 2, 4448608, 5301849, 9577288239, 9452330901, 0⟩, ⟨1, 208, 2, 5301850, 5420429, 0, 0, 0⟩, ⟨1, 219, 2, 5420430, 5975262, 0, 0, 0⟩, ⟨1, 220, 2, 5975263, 6000000, 0, 0, 0⟩]
private def mask_g6_3_34 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159239, 16495838, 6608288, 2000976336)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_34 : checkProfileCanon false 34 6 3 ivs_g6_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_34) (mask := mask_g6_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_34_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_35_1 : statsWU 175 65 28 = (158137, 16301886, 6561105, 1966840784) := groupStats_175_65_28
private theorem hst_g6_3_35_2 : statsWU 265 87 40 = (437880, 67216384, 24597868, 12196864664) := groupStats_265_87_40
private def ivs_g6_3_35 : List AQInterval := [⟨1, 209, 2, 4579679, 5474319, 0, 0, 0⟩, ⟨1, 219, 2, 5474320, 5954883, 0, 0, 0⟩, ⟨2, 281, 2, 5954884, 6000000, 185189646082, 184867365452, 0⟩]
private def mask_g6_3_35 (i : Nat) : Bool := (i == 1) || (((i == 2)))
private def pSt_g6_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158137, 16301886, 6561105, 1966840784)
  | 2 => (437880, 67216384, 24597868, 12196864664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_35 : checkProfileCanon false 35 6 3 ivs_g6_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_35) (mask := mask_g6_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => subst hi; exact hpT_g6_3_2.symm)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_35_1.symm | inr hi => subst hi; exact hst_g6_3_35_2.symm)
    (by decide +kernel)

private theorem hst_g6_3_36_0 : statsWU 269 94 44 = (511785, 80419860, 31043685, 14855915970) := groupStats_269_94_44
private def ivs_g6_3_36 : List AQInterval := [⟨0, 309, 3, 4710750, 5581598, 70184225672, 69629910055, 0⟩, ⟨0, 309, 3, 5581599, 5700589, 0, 0, 0⟩, ⟨0, 316, 3, 5700590, 6000000, 0, 0, 0⟩]
private def mask_g6_3_36 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511785, 80419860, 31043685, 14855915970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_36 : checkProfileCanon false 36 6 3 ivs_g6_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_36) (mask := mask_g6_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_36_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_37_0 : statsWU 268 94 44 = (509490, 79802505, 30900510, 14689847475) := groupStats_268_94_44
private def ivs_g6_3_37 : List AQInterval := [⟨0, 312, 3, 4841821, 5763065, 40808225672, 40257554515, 0⟩, ⟨0, 312, 3, 5763066, 5836798, 0, 0, 0⟩, ⟨0, 316, 3, 5836799, 6000000, 0, 0, 0⟩]
private def mask_g6_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509490, 79802505, 30900510, 14689847475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_37 : checkProfileCanon false 37 6 3 ivs_g6_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_37) (mask := mask_g6_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_38_0 : statsWU 267 94 44 = (507195, 79187445, 30757335, 14525011395) := groupStats_267_94_44
private def ivs_g6_3_38 : List AQInterval := [⟨0, 314, 3, 4972892, 5913597, 0, 0, 0⟩, ⟨0, 315, 3, 5913598, 5956159, 0, 0, 0⟩, ⟨0, 317, 3, 5956160, 6000000, 0, 0, 0⟩]
private def mask_g6_3_38 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507195, 79187445, 30757335, 14525011395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_38 : checkProfileCanon false 38 6 3 ivs_g6_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_38) (mask := mask_g6_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_38_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_39_0 : statsWU 266 94 44 = (504900, 78574680, 30614160, 14361403140) := groupStats_266_94_44
private def ivs_g6_3_39 : List AQInterval := [⟨0, 317, 3, 5103963, 6000000, 0, 0, 0⟩]
private def mask_g6_3_39 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504900, 78574680, 30614160, 14361403140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_39 : checkProfileCanon false 39 6 3 ivs_g6_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_39) (mask := mask_g6_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_39_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_40_0 : statsWU 265 94 44 = (502605, 77964210, 30470985, 14199018120) := groupStats_265_94_44
private def ivs_g6_3_40 : List AQInterval := [⟨0, 317, 3, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_3_40 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502605, 77964210, 30470985, 14199018120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_40 : checkProfileCanon false 40 6 3 ivs_g6_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_40) (mask := mask_g6_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_40_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_41_0 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) := groupStats_264_94_44
private def ivs_g6_3_41 : List AQInterval := [⟨0, 317, 3, 5366105, 5996435, 0, 0, 0⟩, ⟨0, 318, 3, 5996436, 6000000, 0, 0, 0⟩]
private def mask_g6_3_41 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500310, 77356035, 30327810, 14037851745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_41 : checkProfileCanon false 41 6 3 ivs_g6_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_41) (mask := mask_g6_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_41_0.symm)
    (by decide +kernel)

theorem groupLo_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, hpr_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, hpr_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, hpr_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, hpr_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, hpr_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, hpr_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, hpr_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, hpr_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, hpr_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, hpr_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, hpr_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, hpr_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, hpr_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, hpr_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, hpr_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, hpr_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, hpr_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, hpr_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, hpr_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, hpr_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, hpr_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, hpr_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, hpr_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, hpr_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, hpr_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, hpr_g6_3_28⟩
  | 29 => exact ⟨ivs_g6_3_29, hpr_g6_3_29⟩
  | 30 => exact ⟨ivs_g6_3_30, hpr_g6_3_30⟩
  | 31 => exact ⟨ivs_g6_3_31, hpr_g6_3_31⟩
  | 32 => exact ⟨ivs_g6_3_32, hpr_g6_3_32⟩
  | 33 => exact ⟨ivs_g6_3_33, hpr_g6_3_33⟩
  | 34 => exact ⟨ivs_g6_3_34, hpr_g6_3_34⟩
  | 35 => exact ⟨ivs_g6_3_35, hpr_g6_3_35⟩
  | 36 => exact ⟨ivs_g6_3_36, hpr_g6_3_36⟩
  | 37 => exact ⟨ivs_g6_3_37, hpr_g6_3_37⟩
  | 38 => exact ⟨ivs_g6_3_38, hpr_g6_3_38⟩
  | 39 => exact ⟨ivs_g6_3_39, hpr_g6_3_39⟩
  | 40 => exact ⟨ivs_g6_3_40, hpr_g6_3_40⟩
  | 41 => exact ⟨ivs_g6_3_41, hpr_g6_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
