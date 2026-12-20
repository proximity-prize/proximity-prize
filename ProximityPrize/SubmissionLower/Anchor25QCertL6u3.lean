import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g6_3_0 := baseRank_65_29
private abbrev pT_g6_3_0 := tailRank_65_29
private theorem hpT_g6_3_0 : buildWUTables 65 29 = (pB_g6_3_0, pT_g6_3_0) := rank_eq_65_29
private abbrev pB_g6_3_1 := baseRank_67_33
private abbrev pT_g6_3_1 := tailRank_67_33
private theorem hpT_g6_3_1 : buildWUTables 67 33 = (pB_g6_3_1, pT_g6_3_1) := rank_eq_67_33
private abbrev pB_g6_3_2 := baseRank_64_31
private abbrev pT_g6_3_2 := tailRank_64_31
private theorem hpT_g6_3_2 : buildWUTables 64 31 = (pB_g6_3_2, pT_g6_3_2) := rank_eq_64_31
private abbrev pB_g6_3_3 := baseRank_49_22
private abbrev pT_g6_3_3 := tailRank_49_22
private theorem hpT_g6_3_3 : buildWUTables 49 22 = (pB_g6_3_3, pT_g6_3_3) := rank_eq_49_22
private abbrev pB_g6_3_4 := baseRank_68_33
private abbrev pT_g6_3_4 := tailRank_68_33
private theorem hpT_g6_3_4 : buildWUTables 68 33 = (pB_g6_3_4, pT_g6_3_4) := rank_eq_68_33
private abbrev pB_g6_3_5 := baseRank_82_40
private abbrev pT_g6_3_5 := tailRank_82_40
private theorem hpT_g6_3_5 : buildWUTables 82 40 = (pB_g6_3_5, pT_g6_3_5) := rank_eq_82_40
private abbrev pB_g6_3_6 := baseRank_71_35
private abbrev pT_g6_3_6 := tailRank_71_35
private theorem hpT_g6_3_6 : buildWUTables 71 35 = (pB_g6_3_6, pT_g6_3_6) := rank_eq_71_35
private abbrev pB_g6_3_7 := baseRank_62_28
private abbrev pT_g6_3_7 := tailRank_62_28
private theorem hpT_g6_3_7 : buildWUTables 62 28 = (pB_g6_3_7, pT_g6_3_7) := rank_eq_62_28
private abbrev pB_g6_3_13 := baseRank_74_33
private abbrev pT_g6_3_13 := tailRank_74_33
private theorem hpT_g6_3_13 : buildWUTables 74 33 = (pB_g6_3_13, pT_g6_3_13) := rank_eq_74_33
private abbrev pB_g6_3_14 := baseRank_73_33
private abbrev pT_g6_3_14 := tailRank_73_33
private theorem hpT_g6_3_14 : buildWUTables 73 33 = (pB_g6_3_14, pT_g6_3_14) := rank_eq_73_33
private abbrev pB_g6_3_16 := baseRank_54_24
private abbrev pT_g6_3_16 := tailRank_54_24
private theorem hpT_g6_3_16 : buildWUTables 54 24 = (pB_g6_3_16, pT_g6_3_16) := rank_eq_54_24
private abbrev pB_g6_3_17 := baseRank_63_28
private abbrev pT_g6_3_17 := tailRank_63_28
private theorem hpT_g6_3_17 : buildWUTables 63 28 = (pB_g6_3_17, pT_g6_3_17) := rank_eq_63_28
private abbrev pB_g6_3_18 := baseRank_60_27
private abbrev pT_g6_3_18 := tailRank_60_27
private theorem hpT_g6_3_18 : buildWUTables 60 27 = (pB_g6_3_18, pT_g6_3_18) := rank_eq_60_27
private abbrev pB_g6_3_19 := baseRank_78_35
private abbrev pT_g6_3_19 := tailRank_78_35
private theorem hpT_g6_3_19 : buildWUTables 78 35 = (pB_g6_3_19, pT_g6_3_19) := rank_eq_78_35
private abbrev pB_g6_3_20 := baseRank_77_35
private abbrev pT_g6_3_20 := tailRank_77_35
private theorem hpT_g6_3_20 : buildWUTables 77 35 = (pB_g6_3_20, pT_g6_3_20) := rank_eq_77_35
private abbrev pB_g6_3_36 := baseRank_94_44
private abbrev pT_g6_3_36 := tailRank_94_44
private theorem hpT_g6_3_36 : buildWUTables 94 44 = (pB_g6_3_36, pT_g6_3_36) := rank_eq_94_44
private abbrev pB_g6_3_40 := baseRank_68_31
private abbrev pT_g6_3_40 := tailRank_68_31
private theorem hpT_g6_3_40 : buildWUTables 68 31 = (pB_g6_3_40, pT_g6_3_40) := rank_eq_68_31
private abbrev pB_g6_3_51 := baseRank_87_40
private abbrev pT_g6_3_51 := tailRank_87_40
private theorem hpT_g6_3_51 : buildWUTables 87 40 = (pB_g6_3_51, pT_g6_3_51) := rank_eq_87_40
private abbrev pB_g6_3_54 := baseRank_85_40
private abbrev pT_g6_3_54 := tailRank_85_40
private theorem hpT_g6_3_54 : buildWUTables 85 40 = (pB_g6_3_54, pT_g6_3_54) := rank_eq_85_40
private abbrev pB_g6_3_55 := baseRank_65_28
private abbrev pT_g6_3_55 := tailRank_65_28
private theorem hpT_g6_3_55 : buildWUTables 65 28 = (pB_g6_3_55, pT_g6_3_55) := rank_eq_65_28
private abbrev pB_g6_3_58 := baseRank_85_39
private abbrev pT_g6_3_58 := tailRank_85_39
private theorem hpT_g6_3_58 : buildWUTables 85 39 = (pB_g6_3_58, pT_g6_3_58) := rank_eq_85_39
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 1 => (pB_g6_3_1, pT_g6_3_1)
  | 2 => (pB_g6_3_2, pT_g6_3_2)
  | 3 => (pB_g6_3_3, pT_g6_3_3)
  | 4 => (pB_g6_3_4, pT_g6_3_4)
  | 5 => (pB_g6_3_5, pT_g6_3_5)
  | 6 => (pB_g6_3_6, pT_g6_3_6)
  | 7 => (pB_g6_3_7, pT_g6_3_7)
  | 13 => (pB_g6_3_13, pT_g6_3_13)
  | 14 => (pB_g6_3_14, pT_g6_3_14)
  | 16 => (pB_g6_3_16, pT_g6_3_16)
  | 17 => (pB_g6_3_17, pT_g6_3_17)
  | 18 => (pB_g6_3_18, pT_g6_3_18)
  | 19 => (pB_g6_3_19, pT_g6_3_19)
  | 20 => (pB_g6_3_20, pT_g6_3_20)
  | 36 => (pB_g6_3_36, pT_g6_3_36)
  | 40 => (pB_g6_3_40, pT_g6_3_40)
  | 51 => (pB_g6_3_51, pT_g6_3_51)
  | 54 => (pB_g6_3_54, pT_g6_3_54)
  | 55 => (pB_g6_3_55, pT_g6_3_55)
  | 58 => (pB_g6_3_58, pT_g6_3_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_14 : statsWU 271 73 33 = (328287, 50309460, 15528531, 9265753508) := groupStats_271_73_33
private def ivs_g6_3_3 : List AQInterval := [⟨14, 229, 6, 385407, 865681, 0, 0, 0⟩, ⟨14, 228, 5, 865682, 1175591, 32060307731, 30875098087, 0⟩, ⟨14, 237, 5, 1175592, 1492278, 0, 0, 0⟩, ⟨14, 226, 3, 1492279, 2106581, 181866459770, 181276795701, 0⟩, ⟨14, 223, 2, 2106582, 6000000, 0, 0, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (328287, 50309460, 15528531, 9265753508)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon false 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_3_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_14 : statsWU 270 73 33 = (326893, 49931686, 15461194, 9163376754) := groupStats_270_73_33
private def ivs_g6_3_4 : List AQInterval := [⟨14, 228, 6, 516478, 847283, 0, 0, 0⟩, ⟨14, 228, 5, 847284, 1161951, 37384864745, 35212901210, 0⟩, ⟨14, 237, 5, 1161952, 1478501, 4964661374, 4044702127, 0⟩, ⟨14, 234, 4, 1478502, 1719272, 81358481243, 80289787815, 0⟩, ⟨14, 220, 2, 1719273, 3181501, 269695210448, 269281002873, 0⟩, ⟨14, 275, 3, 3181502, 6000000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (326893, 49931686, 15461194, 9163376754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon false 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_4_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_14 : statsWU 269 73 33 = (325499, 49555306, 15393857, 9061754154) := groupStats_269_73_33
private def ivs_g6_3_5 : List AQInterval := [⟨14, 225, 5, 647549, 984677, 69436380543, 66245419315, 0⟩, ⟨14, 232, 5, 984678, 1310465, 15585282852, 14652177568, 0⟩, ⟨14, 241, 5, 1310466, 1587170, 0, 0, 0⟩, ⟨14, 235, 4, 1587171, 1732063, 65715723739, 62912992505, 0⟩, ⟨14, 241, 4, 1732064, 2069609, 49296632371, 48544988427, 0⟩, ⟨14, 226, 2, 2069610, 6000000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (325499, 49555306, 15393857, 9061754154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon false 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_5_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_1 : statsWU 263 67 33 = (274295, 40546275, 11970210, 7235111345) := groupStats_263_67_33
private theorem hst_g6_3_6_3 : statsWU 185 49 22 = (104006, 10859450, 3294980, 1365574308) := groupStats_185_49_22
private theorem hst_g6_3_6_5 : statsWU 278 82 40 = (419594, 66666082, 22344672, 12634172796) := groupStats_278_82_40
private theorem hst_g6_3_6_16 : statsWU 185 54 24 = (123225, 13010700, 4290075, 1641439150) := groupStats_185_54_24
private theorem hst_g6_3_6_17 : statsWU 233 63 28 = (211410, 27866100, 8611260, 4414226010) := groupStats_233_63_28
private def ivs_g6_3_6 : List AQInterval := [⟨1, 231, 5, 778620, 1308823, 0, 0, 0⟩, ⟨17, 206, 4, 1308824, 1592142, 10782835159, 10065719573, 0⟩, ⟨3, 168, 3, 1592143, 1906147, 86194497, 0, 0⟩, ⟨16, 174, 3, 1906148, 2254249, 5707091913, 5292829064, 0⟩, ⟨5, 232, 2, 2254250, 6000000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 5) || ((i == 16) || ((i == 17)))))
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (274295, 40546275, 11970210, 7235111345)
  | 3 => (104006, 10859450, 3294980, 1365574308)
  | 5 => (419594, 66666082, 22344672, 12634172796)
  | 16 => (123225, 13010700, 4290075, 1641439150)
  | 17 => (211410, 27866100, 8611260, 4414226010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon false 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_16.symm | inr hi => subst hi; exact hpT_g6_3_17.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_6_16.symm | inr hi => subst hi; exact hst_g6_3_6_17.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_0 : statsWU 184 65 29 = (169275, 18219170, 7060740, 2304909080) := groupStats_184_65_29
private theorem hst_g6_3_7_2 : statsWU 252 64 31 = (240448, 34044880, 10018032, 5820796464) := groupStats_252_64_31
private theorem hst_g6_3_7_5 : statsWU 277 82 40 = (417831, 66175968, 22248609, 12497921104) := groupStats_277_82_40
private theorem hst_g6_3_7_6 : statsWU 262 71 35 = (303030, 44927916, 13997322, 8001615930) := groupStats_262_71_35
private theorem hst_g6_3_7_16 : statsWU 184 54 24 = (122450, 12867325, 4262450, 1614914775) := groupStats_184_54_24
private theorem hst_g6_3_7_17 : statsWU 232 63 28 = (210366, 27622848, 8567818, 4357548294) := groupStats_232_63_28
private def ivs_g6_3_7 : List AQInterval := [⟨6, 233, 5, 909691, 1383641, 17513375426, 16352321771, 0⟩, ⟨17, 208, 4, 1383642, 1666386, 8619201045, 7569237945, 0⟩, ⟨2, 229, 4, 1666387, 1951954, 4857444006, 4322450622, 0⟩, ⟨16, 174, 3, 1951955, 2275703, 0, 0, 0⟩, ⟨0, 152, 1, 2275704, 4721565, 164615278713, 164556634367, 0⟩, ⟨5, 283, 3, 4721566, 6000000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 5) || ((i == 6) || ((i == 16) || ((i == 17))))))
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169275, 18219170, 7060740, 2304909080)
  | 2 => (240448, 34044880, 10018032, 5820796464)
  | 5 => (417831, 66175968, 22248609, 12497921104)
  | 6 => (303030, 44927916, 13997322, 8001615930)
  | 16 => (122450, 12867325, 4262450, 1614914775)
  | 17 => (210366, 27622848, 8567818, 4357548294)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon false 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_16.symm | inr hi => subst hi; exact hpT_g6_3_17.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_7_16.symm | inr hi => subst hi; exact hst_g6_3_7_17.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_4 : statsWU 251 68 33 = (266832, 37898610, 11798306, 6466707078) := groupStats_251_68_33
private theorem hst_g6_3_8_5 : statsWU 276 82 40 = (416068, 65687617, 22152546, 12362647877) := groupStats_276_82_40
private theorem hst_g6_3_8_6 : statsWU 261 71 35 = (301698, 44578932, 13934496, 7910182122) := groupStats_261_71_35
private theorem hst_g6_3_8_7 : statsWU 209 62 28 = (181685, 21714910, 7274505, 3096038260) := groupStats_209_62_28
private theorem hst_g6_3_8_14 : statsWU 266 73 33 = (321317, 48434530, 15191846, 8761383398) := groupStats_266_73_33
private theorem hst_g6_3_8_17 : statsWU 231 63 28 = (209322, 27380640, 8524376, 4301356038) := groupStats_231_63_28
private def ivs_g6_3_8 : List AQInterval := [⟨14, 240, 5, 1040762, 1497709, 14448710918, 13527012143, 0⟩, ⟨17, 210, 4, 1497710, 1743513, 0, 0, 0⟩, ⟨4, 230, 4, 1743514, 2019186, 13128973348, 12508373704, 0⟩, ⟨6, 244, 4, 2019187, 2318302, 15810839963, 14807202798, 0⟩, ⟨7, 199, 3, 2318303, 2731304, 12388980726, 12063258855, 0⟩, ⟨5, 235, 2, 2731305, 6000000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 17))))))
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (266832, 37898610, 11798306, 6466707078)
  | 5 => (416068, 65687617, 22152546, 12362647877)
  | 6 => (301698, 44578932, 13934496, 7910182122)
  | 7 => (181685, 21714910, 7274505, 3096038260)
  | 14 => (321317, 48434530, 15191846, 8761383398)
  | 17 => (209322, 27380640, 8524376, 4301356038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon false 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_14.symm | inr hi => subst hi; exact hpT_g6_3_17.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_8_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_8_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_8_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_8_14.symm | inr hi => subst hi; exact hst_g6_3_8_17.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_0 : statsWU 182 65 29 = (167055, 17811800, 6965390, 2230156130) := groupStats_182_65_29
private theorem hst_g6_3_9_2 : statsWU 250 64 31 = (238272, 33497616, 9925584, 5683159024) := groupStats_250_64_31
private theorem hst_g6_3_9_5 : statsWU 275 82 40 = (414305, 65201029, 22056483, 12228349589) := groupStats_275_82_40
private theorem hst_g6_3_9_6 : statsWU 260 71 35 = (300366, 44231280, 13871670, 7819444950) := groupStats_260_71_35
private theorem hst_g6_3_9_14 : statsWU 265 73 33 = (319923, 48063726, 15124509, 8662749534) := groupStats_265_73_33
private theorem hst_g6_3_9_40 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) := groupStats_246_68_31
private def ivs_g6_3_9 : List AQInterval := [⟨14, 244, 5, 1171833, 1607271, 0, 0, 0⟩, ⟨2, 227, 4, 1607272, 1848723, 9346196095, 8798918846, 0⟩, ⟨40, 230, 4, 1848724, 2117947, 8434982426, 7829553240, 0⟩, ⟨6, 246, 4, 2117948, 2407439, 2404811836, 1707976710, 0⟩, ⟨0, 182, 3, 2407440, 2808156, 0, 0, 0⟩, ⟨5, 237, 2, 2808157, 6000000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 5) || ((i == 6) || ((i == 14) || ((i == 40))))))
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167055, 17811800, 6965390, 2230156130)
  | 2 => (238272, 33497616, 9925584, 5683159024)
  | 5 => (414305, 65201029, 22056483, 12228349589)
  | 6 => (300366, 44231280, 13871670, 7819444950)
  | 14 => (319923, 48063726, 15124509, 8662749534)
  | 40 => (259008, 36136176, 11408880, 6047408464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon false 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_14.symm | inr hi => subst hi; exact hpT_g6_3_40.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_9_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_9_14.symm | inr hi => subst hi; exact hst_g6_3_9_40.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_0 : statsWU 181 65 29 = (165945, 17609780, 6917715, 2193388490) := groupStats_181_65_29
private theorem hst_g6_3_10_2 : statsWU 249 64 31 = (237184, 33225616, 9879360, 5615159024) := groupStats_249_64_31
private theorem hst_g6_3_10_5 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) := groupStats_274_82_40
private theorem hst_g6_3_10_14 : statsWU 264 73 33 = (318529, 47694316, 15057172, 8564855884) := groupStats_264_73_33
private theorem hst_g6_3_10_17 : statsWU 229 63 28 = (207234, 26899356, 8437492, 4190419554) := groupStats_229_63_28
private theorem hst_g6_3_10_18 : statsWU 181 60 27 = (144704, 15189398, 5585468, 1884647506) := groupStats_181_60_27
private theorem hst_g6_3_10_40 : statsWU 245 68 31 = (257792, 35837040, 11354144, 5973821008) := groupStats_245_68_31
private def ivs_g6_3_10 : List AQInterval := [⟨17, 209, 4, 1302904, 1609631, 19260524784, 18551026758, 0⟩, ⟨2, 227, 4, 1609632, 1832574, 11134903452, 10587579049, 0⟩, ⟨40, 229, 4, 1832575, 2073600, 5625349156, 5019955312, 0⟩, ⟨14, 248, 4, 2073601, 2334587, 16313523598, 15049449690, 0⟩, ⟨18, 181, 3, 2334588, 2680336, 0, 0, 0⟩, ⟨0, 170, 2, 2680337, 3404205, 69385234585, 69193617963, 0⟩, ⟨5, 238, 2, 3404206, 6000000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 5) || ((i == 14) || ((i == 17) || ((i == 18) || ((i == 40)))))))
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165945, 17609780, 6917715, 2193388490)
  | 2 => (237184, 33225616, 9879360, 5615159024)
  | 5 => (412542, 64716204, 21960420, 12095022714)
  | 14 => (318529, 47694316, 15057172, 8564855884)
  | 17 => (207234, 26899356, 8437492, 4190419554)
  | 18 => (144704, 15189398, 5585468, 1884647506)
  | 40 => (257792, 35837040, 11354144, 5973821008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon false 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_18.symm | inr hi => subst hi; exact hpT_g6_3_40.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_18.symm | inr hi => subst hi; exact hst_g6_3_10_40.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_0 : statsWU 180 65 29 = (164835, 17408870, 6870040, 2157023780) := groupStats_180_65_29
private theorem hst_g6_3_11_4 : statsWU 248 68 33 = (263160, 36980610, 11632505, 6237204630) := groupStats_248_68_33
private theorem hst_g6_3_11_5 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) := groupStats_273_82_40
private theorem hst_g6_3_11_17 : statsWU 228 63 28 = (206190, 26660280, 8394050, 4135671150) := groupStats_228_63_28
private theorem hst_g6_3_11_19 : statsWU 256 78 35 = (345312, 50720340, 17389908, 8863801188) := groupStats_256_78_35
private theorem hst_g6_3_11_20 : statsWU 212 77 35 = (270126, 33630558, 13365744, 4907639364) := groupStats_212_77_35
private theorem hst_g6_3_11_40 : statsWU 244 68 31 = (256576, 35539120, 11299408, 5900830608) := groupStats_244_68_31
private def ivs_g6_3_11 : List AQInterval := [⟨17, 212, 4, 1433975, 1741043, 7252860929, 6760629790, 0⟩, ⟨40, 226, 4, 1741044, 1931227, 10740431872, 10198429785, 0⟩, ⟨4, 234, 4, 1931228, 2161891, 1158452950, 540817231, 0⟩, ⟨19, 245, 4, 2161892, 2421357, 34843227544, 33750384587, 0⟩, ⟨0, 182, 3, 2421358, 2780909, 0, 0, 0⟩, ⟨20, 212, 3, 2780910, 3334883, 29064700114, 28603493744, 0⟩, ⟨5, 240, 2, 3334884, 6000000, 0, 0, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 5) || ((i == 17) || ((i == 19) || ((i == 20) || ((i == 40)))))))
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164835, 17408870, 6870040, 2157023780)
  | 4 => (263160, 36980610, 11632505, 6237204630)
  | 5 => (410779, 64233142, 21864357, 11962663726)
  | 17 => (206190, 26660280, 8394050, 4135671150)
  | 19 => (345312, 50720340, 17389908, 8863801188)
  | 20 => (270126, 33630558, 13365744, 4907639364)
  | 40 => (256576, 35539120, 11299408, 5900830608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon false 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => subst hi; exact hpT_g6_3_40.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_11_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_11_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_11_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_11_20.symm | inr hi => subst hi; exact hst_g6_3_11_40.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_0 : statsWU 179 65 29 = (163725, 17209070, 6822365, 2121059780) := groupStats_179_65_29
private theorem hst_g6_3_12_5 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) := groupStats_272_82_40
private theorem hst_g6_3_12_13 : statsWU 205 74 33 = (241332, 29027551, 11457915, 4095037639) := groupStats_205_74_33
private theorem hst_g6_3_12_19 : statsWU 255 78 35 = (343728, 50314836, 17308182, 8759992164) := groupStats_255_78_35
private theorem hst_g6_3_12_40 : statsWU 243 68 31 = (255360, 35242416, 11244672, 5828434832) := groupStats_243_68_31
private theorem hst_g6_3_12_51 : statsWU 288 87 40 = (483144, 79754512, 27208092, 15671917736) := groupStats_288_87_40
private def ivs_g6_3_12 : List AQInterval := [⟨5, 257, 5, 1565046, 1838487, 18328153722, 16917197934, 0⟩, ⟨40, 229, 4, 1838488, 2032297, 12945599317, 12339166795, 0⟩, ⟨51, 279, 5, 2032298, 2227390, 1575102632, 137553648, 0⟩, ⟨19, 246, 4, 2227391, 2476813, 17449869030, 16171316942, 0⟩, ⟨0, 183, 3, 2476814, 2823139, 0, 0, 0⟩, ⟨13, 209, 3, 2823140, 3367063, 16608010981, 16081985733, 0⟩, ⟨5, 241, 2, 3367064, 6000000, 0, 0, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 40) || ((i == 51))))))
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (163725, 17209070, 6822365, 2121059780)
  | 5 => (409016, 63751843, 21768294, 11831269099)
  | 13 => (241332, 29027551, 11457915, 4095037639)
  | 19 => (343728, 50314836, 17308182, 8759992164)
  | 40 => (255360, 35242416, 11244672, 5828434832)
  | 51 => (483144, 79754512, 27208092, 15671917736)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon false 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_40.symm | inr hi => subst hi; exact hpT_g6_3_51.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_12_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_12_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_12_40.symm | inr hi => subst hi; exact hst_g6_3_12_51.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_5 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) := groupStats_271_82_40
private theorem hst_g6_3_13_6 : statsWU 256 71 35 = (295038, 42853992, 13620366, 7463409342) := groupStats_256_71_35
private theorem hst_g6_3_13_7 : statsWU 204 62 28 = (176610, 20664385, 7066430, 2878569435) := groupStats_204_62_28
private theorem hst_g6_3_13_19 : statsWU 254 78 35 = (342144, 49910916, 17226456, 8656992564) := groupStats_254_78_35
private theorem hst_g6_3_13_20 : statsWU 210 77 35 = (267030, 32975754, 13207908, 4769147544) := groupStats_210_77_35
private theorem hst_g6_3_13_51 : statsWU 287 87 40 = (481176, 79187728, 27094604, 15508683944) := groupStats_287_87_40
private def ivs_g6_3_13 : List AQInterval := [⟨5, 262, 5, 1696117, 1972915, 4873364687, 3667442729, 0⟩, ⟨51, 277, 5, 1972916, 2162811, 64332365, 0, 0⟩, ⟨6, 246, 4, 2162812, 2351010, 5679447114, 4984694754, 0⟩, ⟨19, 249, 4, 2351011, 2613760, 1051733805, 235166478, 0⟩, ⟨7, 204, 3, 2613761, 2967828, 0, 0, 0⟩, ⟨20, 216, 3, 2967829, 3561296, 16805538581, 16241101138, 0⟩, ⟨5, 243, 2, 3561297, 6000000, 0, 0, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 19) || ((i == 20) || ((i == 51))))))
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 63272307, 21672231, 11700835307)
  | 6 => (295038, 42853992, 13620366, 7463409342)
  | 7 => (176610, 20664385, 7066430, 2878569435)
  | 19 => (342144, 49910916, 17226456, 8656992564)
  | 20 => (267030, 32975754, 13207908, 4769147544)
  | 51 => (481176, 79187728, 27094604, 15508683944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon false 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => subst hi; exact hpT_g6_3_51.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_13_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_13_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_13_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_13_20.symm | inr hi => subst hi; exact hst_g6_3_13_51.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_0 : statsWU 177 65 29 = (161505, 16812800, 6727015, 2050325030) := groupStats_177_65_29
private theorem hst_g6_3_14_5 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private theorem hst_g6_3_14_13 : statsWU 203 74 33 = (238476, 28443499, 11318209, 3975598291) := groupStats_203_74_33
private theorem hst_g6_3_14_19 : statsWU 253 78 35 = (340560, 49508580, 17144730, 8554799220) := groupStats_253_78_35
private theorem hst_g6_3_14_36 : statsWU 291 94 44 = (562275, 94582305, 34193535, 18830514015) := groupStats_291_94_44
private theorem hst_g6_3_14_51 : statsWU 286 87 40 = (479208, 78622912, 26981116, 15346581752) := groupStats_286_87_40
private def ivs_g6_3_14 : List AQInterval := [⟨51, 277, 5, 1827188, 2098104, 37344849362, 35353852641, 0⟩, ⟨51, 281, 5, 2098105, 2263872, 614441149, 0, 0⟩, ⟨36, 289, 5, 2263873, 2458986, 15777142969, 14030052337, 0⟩, ⟨19, 252, 4, 2458987, 2730649, 0, 0, 0⟩, ⟨13, 206, 3, 2730650, 3155881, 23714875469, 23130492639, 0⟩, ⟨0, 176, 2, 3155882, 3826503, 53147183621, 52654173233, 0⟩, ⟨5, 244, 2, 3826504, 6000000, 0, 0, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 51))))))
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161505, 16812800, 6727015, 2050325030)
  | 5 => (405490, 62794534, 21576168, 11571358824)
  | 13 => (238476, 28443499, 11318209, 3975598291)
  | 19 => (340560, 49508580, 17144730, 8554799220)
  | 36 => (562275, 94582305, 34193535, 18830514015)
  | 51 => (479208, 78622912, 26981116, 15346581752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon false 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_51.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_14_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_14_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_14_36.symm | inr hi => subst hi; exact hst_g6_3_14_51.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_5 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) := groupStats_269_82_40
private theorem hst_g6_3_15_19 : statsWU 252 78 35 = (338976, 49107828, 17063004, 8453408964) := groupStats_252_78_35
private theorem hst_g6_3_15_20 : statsWU 208 77 35 = (263934, 32327142, 13050072, 4633262556) := groupStats_208_77_35
private theorem hst_g6_3_15_36 : statsWU 290 94 44 = (559980, 93914460, 34050360, 18636171120) := groupStats_290_94_44
private theorem hst_g6_3_15_51 : statsWU 285 87 40 = (477240, 78060064, 26867628, 15185607224) := groupStats_285_87_40
private theorem hst_g6_3_15_54 : statsWU 259 85 40 = (410205, 61540180, 22544465, 10914159410) := groupStats_259_85_40
private def ivs_g6_3_15 : List AQInterval := [⟨51, 281, 5, 1958259, 2244683, 8520261680, 7097629653, 0⟩, ⟨36, 288, 5, 2244684, 2425354, 8218206010, 6504926814, 0⟩, ⟨19, 251, 4, 2425355, 2662482, 8145692774, 7311117494, 0⟩, ⟨54, 262, 4, 2662483, 2952856, 11023503211, 10046822893, 0⟩, ⟨20, 215, 3, 2952857, 3488396, 16356256968, 15801019351, 0⟩, ⟨20, 204, 2, 3488397, 4620819, 100644149883, 100323545947, 0⟩, ⟨5, 299, 3, 4620820, 6000000, 0, 0, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51) || ((i == 54))))))
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403727, 62318524, 21480105, 11442836124)
  | 19 => (338976, 49107828, 17063004, 8453408964)
  | 20 => (263934, 32327142, 13050072, 4633262556)
  | 36 => (559980, 93914460, 34050360, 18636171120)
  | 51 => (477240, 78060064, 26867628, 15185607224)
  | 54 => (410205, 61540180, 22544465, 10914159410)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon false 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_51.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_15_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_15_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_15_51.symm | inr hi => subst hi; exact hst_g6_3_15_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_0 : statsWU 175 65 29 = (159285, 16420970, 6631665, 1981166480) := groupStats_175_65_29
private theorem hst_g6_3_16_5 : statsWU 268 82 40 = (401964, 61844277, 21384042, 11315263681) := groupStats_268_82_40
private theorem hst_g6_3_16_19 : statsWU 251 78 35 = (337392, 48708660, 16981278, 8352818628) := groupStats_251_78_35
private theorem hst_g6_3_16_20 : statsWU 207 77 35 = (262386, 32005158, 12971154, 4566289884) := groupStats_207_77_35
private theorem hst_g6_3_16_36 : statsWU 289 94 44 = (557685, 93248910, 33907185, 18443161620) := groupStats_289_94_44
private theorem hst_g6_3_16_51 : statsWU 284 87 40 = (475272, 77499184, 26754140, 15025756424) := groupStats_284_87_40
private theorem hst_g6_3_16_54 : statsWU 258 85 40 = (408319, 61051706, 22438070, 10787644644) := groupStats_258_85_40
private def ivs_g6_3_16 : List AQInterval := [⟨51, 283, 5, 2089330, 2263718, 0, 0, 0⟩, ⟨36, 290, 5, 2263719, 2455072, 30498373091, 28748476932, 0⟩, ⟨19, 251, 4, 2455073, 2662192, 0, 0, 0⟩, ⟨54, 262, 4, 2662193, 2941177, 15955172556, 14977479289, 0⟩, ⟨20, 215, 3, 2941178, 3439212, 29967105356, 29008008113, 0⟩, ⟨0, 180, 2, 3439213, 4282699, 29670022088, 29441982161, 0⟩, ⟨5, 247, 2, 4282700, 6000000, 0, 0, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51) || ((i == 54)))))))
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159285, 16420970, 6631665, 1981166480)
  | 5 => (401964, 61844277, 21384042, 11315263681)
  | 19 => (337392, 48708660, 16981278, 8352818628)
  | 20 => (262386, 32005158, 12971154, 4566289884)
  | 36 => (557685, 93248910, 33907185, 18443161620)
  | 51 => (475272, 77499184, 26754140, 15025756424)
  | 54 => (408319, 61051706, 22438070, 10787644644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon false 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_51.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_16_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_16_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_16_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_16_51.symm | inr hi => subst hi; exact hst_g6_3_16_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_0 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) := groupStats_174_65_29
private theorem hst_g6_3_17_5 : statsWU 267 82 40 = (400201, 61371793, 21287979, 11188637969) := groupStats_267_82_40
private theorem hst_g6_3_17_13 : statsWU 200 74 33 = (234192, 27578131, 11108650, 3800791099) := groupStats_200_74_33
private theorem hst_g6_3_17_19 : statsWU 250 78 35 = (335808, 48311076, 16899552, 8253025044) := groupStats_250_78_35
private theorem hst_g6_3_17_36 : statsWU 288 94 44 = (555390, 92585655, 33764010, 18251480925) := groupStats_288_94_44
private theorem hst_g6_3_17_54 : statsWU 257 85 40 = (406433, 60565118, 22331675, 10662104940) := groupStats_257_85_40
private def ivs_g6_3_17 : List AQInterval := [⟨36, 292, 5, 2220401, 2493220, 26691940353, 25000989959, 0⟩, ⟨19, 252, 4, 2493221, 2689629, 0, 0, 0⟩, ⟨54, 262, 4, 2689630, 2939926, 4881262101, 3904849538, 0⟩, ⟨13, 210, 3, 2939927, 3409816, 2184341939, 1771252803, 0⟩, ⟨0, 179, 2, 3409817, 4148375, 33634560692, 33258284741, 0⟩, ⟨5, 249, 2, 4148376, 6000000, 0, 0, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 54))))))
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158175, 16226720, 6583990, 1947172730)
  | 5 => (400201, 61371793, 21287979, 11188637969)
  | 13 => (234192, 27578131, 11108650, 3800791099)
  | 19 => (335808, 48311076, 16899552, 8253025044)
  | 36 => (555390, 92585655, 33764010, 18251480925)
  | 54 => (406433, 60565118, 22331675, 10662104940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon false 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_17_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_17_36.symm | inr hi => subst hi; exact hst_g6_3_17_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_0 : statsWU 173 65 29 = (157065, 16033580, 6536315, 1913566370) := groupStats_173_65_29
private theorem hst_g6_3_18_5 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) := groupStats_266_82_40
private theorem hst_g6_3_18_13 : statsWU 199 74 33 = (232764, 27292531, 11038797, 3743671099) := groupStats_199_74_33
private theorem hst_g6_3_18_20 : statsWU 205 77 35 = (259290, 31365834, 12813318, 4434268704) := groupStats_205_77_35
private theorem hst_g6_3_18_36 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) := groupStats_287_94_44
private theorem hst_g6_3_18_54 : statsWU 256 85 40 = (404547, 60080416, 22225280, 10537536526) := groupStats_256_85_40
private def ivs_g6_3_18 : List AQInterval := [⟨36, 297, 5, 2351472, 2636117, 0, 0, 0⟩, ⟨54, 260, 4, 2636118, 2835224, 13682069064, 12757731051, 0⟩, ⟨13, 207, 3, 2835225, 3187570, 14156712843, 13636981835, 0⟩, ⟨20, 220, 3, 3187571, 3766628, 1922572693, 1464097612, 0⟩, ⟨0, 185, 2, 3766629, 4762266, 10837507235, 10613039912, 0⟩, ⟨5, 250, 2, 4762267, 6000000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 54))))))
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157065, 16033580, 6536315, 1913566370)
  | 5 => (398438, 60901072, 21191916, 11062955462)
  | 13 => (232764, 27292531, 11038797, 3743671099)
  | 20 => (259290, 31365834, 12813318, 4434268704)
  | 36 => (553095, 91924695, 33620835, 18061124445)
  | 54 => (404547, 60080416, 22225280, 10537536526)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon false 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_18_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_18_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_18_36.symm | inr hi => subst hi; exact hst_g6_3_18_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_0 : statsWU 172 65 29 = (155955, 15841550, 6488640, 1880345180) := groupStats_172_65_29
private theorem hst_g6_3_19_19 : statsWU 248 78 35 = (332640, 47520660, 16736100, 8055815460) := groupStats_248_78_35
private theorem hst_g6_3_19_20 : statsWU 204 77 35 = (257742, 31048494, 12734400, 4369214004) := groupStats_204_77_35
private theorem hst_g6_3_19_36 : statsWU 286 94 44 = (550800, 91266030, 33477660, 17872087590) := groupStats_286_94_44
private theorem hst_g6_3_19_54 : statsWU 255 85 40 = (402661, 59597600, 22118885, 10413935630) := groupStats_255_85_40
private def ivs_g6_3_19 : List AQInterval := [⟨36, 296, 5, 2482543, 2597173, 0, 0, 0⟩, ⟨19, 255, 4, 2597174, 2762571, 0, 0, 0⟩, ⟨54, 264, 4, 2762572, 3011473, 2402743324, 1405892351, 0⟩, ⟨20, 215, 3, 3011474, 3457583, 10122839951, 9549014872, 0⟩, ⟨0, 179, 2, 3457584, 4162050, 28092432669, 27831302919, 0⟩, ⟨0, 160, 1, 4162051, 6000000, 90652937182, 90556755902, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 0) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 54)))))
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155955, 15841550, 6488640, 1880345180)
  | 19 => (332640, 47520660, 16736100, 8055815460)
  | 20 => (257742, 31048494, 12734400, 4369214004)
  | 36 => (550800, 91266030, 33477660, 17872087590)
  | 54 => (402661, 59597600, 22118885, 10413935630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon false 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_19_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_19_36.symm | inr hi => subst hi; exact hst_g6_3_19_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_0 : statsWU 171 65 29 = (154845, 15650630, 6440965, 1847506940) := groupStats_171_65_29
private theorem hst_g6_3_20_5 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private theorem hst_g6_3_20_20 : statsWU 203 77 35 = (256194, 30732702, 12655482, 4304792436) := groupStats_203_77_35
private theorem hst_g6_3_20_54 : statsWU 254 85 40 = (400775, 59116670, 22012490, 10291298480) := groupStats_254_85_40
private theorem hst_g6_3_20_58 : statsWU 254 85 39 = (399500, 58927660, 21907320, 10258479440) := groupStats_254_85_39
private def ivs_g6_3_20 : List AQInterval := [⟨58, 261, 4, 2613614, 2772210, 39501597460, 37730915071, 0⟩, ⟨54, 265, 4, 2772211, 3027875, 11288712065, 10282840199, 0⟩, ⟨20, 216, 3, 3027876, 3471299, 22157153032, 21566709515, 0⟩, ⟨0, 179, 2, 3471300, 4149273, 28045932478, 27782277234, 0⟩, ⟨0, 191, 2, 4149274, 5228615, 0, 0, 0⟩, ⟨5, 253, 2, 5228616, 6000000, 0, 0, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 54) || ((i == 58)))))
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154845, 15650630, 6440965, 1847506940)
  | 5 => (394912, 59964919, 20999790, 10814405959)
  | 20 => (256194, 30732702, 12655482, 4304792436)
  | 54 => (400775, 59116670, 22012490, 10291298480)
  | 58 => (399500, 58927660, 21907320, 10258479440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon false 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_54.symm | inr hi => subst hi; exact hpT_g6_3_58.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_20_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_20_54.symm | inr hi => subst hi; exact hst_g6_3_20_58.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_0 : statsWU 170 65 29 = (153735, 15460820, 6393290, 1815049430) := groupStats_170_65_29
private theorem hst_g6_3_21_5 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private theorem hst_g6_3_21_13 : statsWU 196 74 33 = (228480, 26444299, 10829238, 3575718307) := groupStats_196_74_33
private theorem hst_g6_3_21_54 : statsWU 253 85 40 = (398889, 58637626, 21906095, 10169621304) := groupStats_253_85_40
private def ivs_g6_3_21 : List AQInterval := [⟨54, 267, 4, 2744685, 3060121, 21635348714, 20635828903, 0⟩, ⟨13, 213, 3, 3060122, 3494895, 9152554754, 8739019178, 0⟩, ⟨0, 180, 2, 3494896, 4150840, 36422742619, 35870059025, 0⟩, ⟨0, 191, 2, 4150841, 5219857, 0, 0, 0⟩, ⟨5, 255, 2, 5219858, 6000000, 0, 0, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 54))))
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153735, 15460820, 6393290, 1815049430)
  | 5 => (393149, 59499487, 20903727, 10691531911)
  | 13 => (228480, 26444299, 10829238, 3575718307)
  | 54 => (398889, 58637626, 21906095, 10169621304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon false 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_13.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_21_13.symm | inr hi => subst hi; exact hst_g6_3_21_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_0 : statsWU 169 65 29 = (152625, 15272120, 6345615, 1782970430) := groupStats_169_65_29
private theorem hst_g6_3_22_5 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private theorem hst_g6_3_22_20 : statsWU 201 77 35 = (253098, 30105762, 12497646, 4177836312) := groupStats_201_77_35
private theorem hst_g6_3_22_54 : statsWU 252 85 40 = (397003, 58160468, 21799700, 10048900330) := groupStats_252_85_40
private theorem hst_g6_3_22_55 : statsWU 188 65 28 = (172463, 18909218, 7174484, 2441575772) := groupStats_188_65_28
private def ivs_g6_3_22 : List AQInterval := [⟨54, 271, 4, 2875756, 3231320, 272367444, 0, 0⟩, ⟨20, 221, 3, 3231321, 3753583, 7129192866, 6671847207, 0⟩, ⟨0, 184, 2, 3753584, 4633446, 12795312045, 12573170494, 0⟩, ⟨55, 209, 2, 4633447, 5429339, 0, 0, 0⟩, ⟨5, 257, 2, 5429340, 6000000, 0, 0, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 54) || ((i == 55)))))
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152625, 15272120, 6345615, 1782970430)
  | 5 => (391386, 59035818, 20807664, 10569586964)
  | 20 => (253098, 30105762, 12497646, 4177836312)
  | 54 => (397003, 58160468, 21799700, 10048900330)
  | 55 => (172463, 18909218, 7174484, 2441575772)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon false 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_54.symm | inr hi => subst hi; exact hpT_g6_3_55.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_22_54.symm | inr hi => subst hi; exact hst_g6_3_22_55.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_0 : statsWU 168 65 29 = (151515, 15084530, 6297940, 1751267720) := groupStats_168_65_29
private theorem hst_g6_3_23_13 : statsWU 194 74 33 = (225624, 25885951, 10689532, 3466560559) := groupStats_194_74_33
private theorem hst_g6_3_23_20 : statsWU 200 77 35 = (251550, 29794614, 12418728, 4115295564) := groupStats_200_77_35
private theorem hst_g6_3_23_36 : statsWU 282 94 44 = (541620, 88654320, 32904960, 17129044620) := groupStats_282_94_44
private def ivs_g6_3_23 : List AQInterval := [⟨13, 212, 3, 3006827, 3419851, 5841792954, 5426153141, 0⟩, ⟨20, 225, 3, 3419852, 3954035, 0, 0, 0⟩, ⟨0, 187, 2, 3954036, 4931369, 257213191, 62161444, 0⟩, ⟨36, 277, 2, 4931370, 6000000, 246564482090, 245853498804, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 20) || ((i == 36))))
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151515, 15084530, 6297940, 1751267720)
  | 13 => (225624, 25885951, 10689532, 3466560559)
  | 20 => (251550, 29794614, 12418728, 4115295564)
  | 36 => (541620, 88654320, 32904960, 17129044620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon false 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_20.symm | inr hi => subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_23_20.symm | inr hi => subst hi; exact hst_g6_3_23_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_5 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) := groupStats_260_82_40
private theorem hst_g6_3_24_36 : statsWU 281 94 44 = (539325, 88007130, 32761785, 16946537040) := groupStats_281_94_44
private theorem hst_g6_3_24_55 : statsWU 186 65 28 = (170259, 18495968, 7080118, 2364090846) := groupStats_186_65_28
private def ivs_g6_3_24 : List AQInterval := [⟨36, 298, 4, 3137898, 3470125, 67660736937, 65389914915, 0⟩, ⟨36, 305, 4, 3470126, 3830243, 7755811518, 6386552675, 0⟩, ⟨36, 312, 4, 3830244, 4049995, 0, 0, 0⟩, ⟨55, 199, 2, 4049996, 4502872, 26273943918, 25953519930, 0⟩, ⟨55, 207, 2, 4502873, 5270119, 2779994972, 2557860659, 0⟩, ⟨5, 262, 2, 5270120, 6000000, 56316152395, 55845286755, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (387860, 58113769, 20615538, 10328470269)
  | 36 => (539325, 88007130, 32761785, 16946537040)
  | 55 => (170259, 18495968, 7080118, 2364090846)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon false 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_55.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_24_36.symm | inr hi => subst hi; exact hst_g6_3_24_55.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_5 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) := groupStats_259_82_40
private theorem hst_g6_3_25_36 : statsWU 280 94 44 = (537030, 87362235, 32618610, 16765321545) := groupStats_280_94_44
private theorem hst_g6_3_25_55 : statsWU 185 65 28 = (169157, 18290996, 7032935, 2325966054) := groupStats_185_65_28
private def ivs_g6_3_25 : List AQInterval := [⟨36, 302, 4, 3268969, 3675671, 31522937779, 29607241402, 0⟩, ⟨36, 309, 4, 3675672, 3958463, 0, 0, 0⟩, ⟨36, 314, 4, 3958464, 4069830, 0, 0, 0⟩, ⟨55, 200, 2, 4069831, 4561486, 29920418302, 29587879165, 0⟩, ⟨55, 208, 2, 4561487, 5342615, 1696373565, 1474311281, 0⟩, ⟨5, 265, 2, 5342616, 6000000, 93158464909, 92663699753, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386097, 57655389, 20519475, 10209291469)
  | 36 => (537030, 87362235, 32618610, 16765321545)
  | 55 => (169157, 18290996, 7032935, 2325966054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon false 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_55.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_25_36.symm | inr hi => subst hi; exact hst_g6_3_25_55.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_5 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) := groupStats_258_82_40
private theorem hst_g6_3_26_36 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) := groupStats_279_94_44
private theorem hst_g6_3_26_55 : statsWU 184 65 28 = (168055, 18087126, 6985752, 2288250104) := groupStats_184_65_28
private def ivs_g6_3_26 : List AQInterval := [⟨36, 306, 4, 3400040, 3845862, 7845854063, 6505478310, 0⟩, ⟨36, 312, 4, 3845863, 4021463, 0, 0, 0⟩, ⟨55, 198, 2, 4021464, 4349237, 31831912191, 31236374332, 0⟩, ⟨55, 205, 2, 4349238, 5036318, 15924070186, 15658635568, 0⟩, ⟨36, 313, 3, 5036319, 5794369, 5595374914, 4598791511, 0⟩, ⟨5, 264, 2, 5794370, 6000000, 0, 0, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384334, 57198772, 20423412, 10091027666)
  | 36 => (534735, 86719635, 32475435, 16585393545)
  | 55 => (168055, 18087126, 6985752, 2288250104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon false 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_55.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_26_36.symm | inr hi => subst hi; exact hst_g6_3_26_55.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_5 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) := groupStats_257_82_40
private theorem hst_g6_3_27_36 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) := groupStats_278_94_44
private theorem hst_g6_3_27_55 : statsWU 183 65 28 = (166953, 17884358, 6938569, 2250940792) := groupStats_183_65_28
private def ivs_g6_3_27 : List AQInterval := [⟨36, 310, 4, 3531111, 3961622, 0, 0, 0⟩, ⟨36, 313, 4, 3961623, 4010860, 0, 0, 0⟩, ⟨55, 197, 2, 4010861, 4195525, 35744762187, 35193088228, 0⟩, ⟨55, 202, 2, 4195526, 4778376, 20707530268, 20396181798, 0⟩, ⟨55, 211, 2, 4778377, 5530969, 0, 0, 0⟩, ⟨5, 267, 2, 5530970, 6000000, 106819828578, 106190172640, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382571, 56743918, 20327349, 9973675334)
  | 36 => (532440, 86079330, 32332260, 16406748450)
  | 55 => (166953, 17884358, 6938569, 2250940792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon false 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_36.symm | inr hi => subst hi; exact hpT_g6_3_55.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_27_36.symm | inr hi => subst hi; exact hst_g6_3_27_55.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_0 : statsWU 163 65 29 = (145965, 14163230, 6059565, 1598320820) := groupStats_163_65_29
private def ivs_g6_3_28 : List AQInterval := [⟨0, 181, 2, 3662182, 4214182, 24867744663, 24476236438, 0⟩, ⟨0, 192, 2, 4214183, 5156508, 6238070654, 6046334819, 0⟩, ⟨0, 164, 1, 5156509, 6000000, 72476188053, 72303521971, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145965, 14163230, 6059565, 1598320820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon false 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_29_0 : statsWU 162 65 29 = (144855, 13982300, 6011890, 1568829230) := groupStats_162_65_29
private def ivs_g6_3_29 : List AQInterval := [⟨0, 185, 2, 3793253, 4565654, 18695644456, 18358206811, 0⟩, ⟨0, 197, 2, 4565655, 5475769, 0, 0, 0⟩, ⟨0, 163, 1, 5475770, 6000000, 44313570057, 44215774911, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144855, 13982300, 6011890, 1568829230)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_29 : checkProfileCanon false 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_30_0 : statsWU 161 65 29 = (143745, 13802480, 5964215, 1539698390) := groupStats_161_65_29
private def ivs_g6_3_30 : List AQInterval := [⟨0, 188, 2, 3924324, 4828747, 11151103910, 10903747602, 0⟩, ⟨0, 200, 2, 4828748, 5593674, 0, 0, 0⟩, ⟨0, 163, 1, 5593675, 6000000, 40753129331, 40659014498, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143745, 13802480, 5964215, 1539698390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon false 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_0 : statsWU 160 65 29 = (142635, 13623770, 5916540, 1510926080) := groupStats_160_65_29
private def ivs_g6_3_31 : List AQInterval := [⟨0, 191, 2, 4055395, 5034336, 7479806623, 7241394611, 0⟩, ⟨0, 202, 2, 5034337, 5640765, 0, 0, 0⟩, ⟨0, 163, 1, 5640766, 6000000, 43724141101, 43597147185, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142635, 13623770, 5916540, 1510926080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_31 : checkProfileCanon false 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_31_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_32_0 : statsWU 159 65 29 = (141525, 13446170, 5868865, 1482510080) := groupStats_159_65_29
private def ivs_g6_3_32 : List AQInterval := [⟨0, 194, 2, 4186466, 5211669, 5004308065, 4812323164, 0⟩, ⟨0, 203, 2, 5211670, 5626373, 0, 0, 0⟩, ⟨0, 164, 1, 5626374, 6000000, 42406680144, 42287057356, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141525, 13446170, 5868865, 1482510080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_32 : checkProfileCanon false 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_32_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_33_0 : statsWU 158 65 29 = (140415, 13269680, 5821190, 1454448170) := groupStats_158_65_29
private def ivs_g6_3_33 : List AQInterval := [⟨0, 196, 2, 4317537, 5348064, 0, 0, 0⟩, ⟨0, 203, 2, 5348065, 5570125, 0, 0, 0⟩, ⟨0, 164, 1, 5570126, 6000000, 56401665383, 56141309415, 0⟩]
private def mask_g6_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140415, 13269680, 5821190, 1454448170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_33 : checkProfileCanon false 33 6 3 ivs_g6_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_33) (mask := mask_g6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_33_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_34_0 : statsWU 157 65 29 = (139305, 13094300, 5773515, 1426738130) := groupStats_157_65_29
private def ivs_g6_3_34 : List AQInterval := [⟨0, 199, 2, 4448608, 5443724, 350729074, 171117495, 0⟩, ⟨0, 202, 2, 5443725, 5503361, 0, 0, 0⟩, ⟨0, 166, 1, 5503362, 6000000, 61362017373, 61105793811, 0⟩]
private def mask_g6_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139305, 13094300, 5773515, 1426738130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_34 : checkProfileCanon false 34 6 3 ivs_g6_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_34) (mask := mask_g6_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_34_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_35_36 : statsWU 270 94 44 = (514080, 81039510, 31186860, 15023221470) := groupStats_270_94_44
private def ivs_g6_3_35 : List AQInterval := [⟨36, 304, 3, 4579679, 5192283, 65808944034, 64368112996, 0⟩, ⟨36, 316, 3, 5192284, 5876135, 7242220409, 6226001005, 0⟩, ⟨36, 319, 3, 5876136, 6000000, 0, 0, 0⟩]
private def mask_g6_3_35 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (514080, 81039510, 31186860, 15023221470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_35 : checkProfileCanon false 35 6 3 ivs_g6_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_35) (mask := mask_g6_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_35_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_36_36 : statsWU 269 94 44 = (511785, 80419860, 31043685, 14855915970) := groupStats_269_94_44
private def ivs_g6_3_36 : List AQInterval := [⟨36, 307, 3, 4710750, 5389958, 40380372735, 39194043393, 0⟩, ⟨36, 319, 3, 5389959, 6000000, 0, 0, 0⟩]
private def mask_g6_3_36 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (511785, 80419860, 31043685, 14855915970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_36 : checkProfileCanon false 36 6 3 ivs_g6_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_36) (mask := mask_g6_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_36_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_37_36 : statsWU 268 94 44 = (509490, 79802505, 30900510, 14689847475) := groupStats_268_94_44
private def ivs_g6_3_37 : List AQInterval := [⟨36, 311, 3, 4841821, 5588244, 32193467827, 30848078072, 0⟩, ⟨36, 320, 3, 5588245, 6000000, 0, 0, 0⟩]
private def mask_g6_3_37 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (509490, 79802505, 30900510, 14689847475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_37 : checkProfileCanon false 37 6 3 ivs_g6_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_37) (mask := mask_g6_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_37_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_38_36 : statsWU 267 94 44 = (507195, 79187445, 30757335, 14525011395) := groupStats_267_94_44
private def ivs_g6_3_38 : List AQInterval := [⟨36, 314, 3, 4972892, 5754930, 14338576843, 13077072779, 0⟩, ⟨36, 320, 3, 5754931, 6000000, 0, 0, 0⟩]
private def mask_g6_3_38 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (507195, 79187445, 30757335, 14525011395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_38 : checkProfileCanon false 38 6 3 ivs_g6_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_38) (mask := mask_g6_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_38_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_39_36 : statsWU 266 94 44 = (504900, 78574680, 30614160, 14361403140) := groupStats_266_94_44
private def ivs_g6_3_39 : List AQInterval := [⟨36, 317, 3, 5103963, 5904667, 0, 0, 0⟩, ⟨36, 320, 3, 5904668, 6000000, 0, 0, 0⟩]
private def mask_g6_3_39 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (504900, 78574680, 30614160, 14361403140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_39 : checkProfileCanon false 39 6 3 ivs_g6_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_39) (mask := mask_g6_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_39_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_40_36 : statsWU 265 94 44 = (502605, 77964210, 30470985, 14199018120) := groupStats_265_94_44
private def ivs_g6_3_40 : List AQInterval := [⟨36, 320, 3, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_3_40 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502605, 77964210, 30470985, 14199018120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_40 : checkProfileCanon false 40 6 3 ivs_g6_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_40) (mask := mask_g6_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_40_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_41_36 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) := groupStats_264_94_44
private def ivs_g6_3_41 : List AQInterval := [⟨36, 321, 3, 5366105, 6000000, 0, 0, 0⟩]
private def mask_g6_3_41 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500310, 77356035, 30327810, 14037851745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_41 : checkProfileCanon false 41 6 3 ivs_g6_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_41) (mask := mask_g6_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_41_36.symm)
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
