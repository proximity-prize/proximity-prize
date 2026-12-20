import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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
private abbrev pB_g6_3_3 := baseRank_49_22
private abbrev pT_g6_3_3 := tailRank_49_22
private theorem hpT_g6_3_3 : buildWUTables 49 22 = (pB_g6_3_3, pT_g6_3_3) := rank_eq_49_22
private abbrev pB_g6_3_5 := baseRank_82_40
private abbrev pT_g6_3_5 := tailRank_82_40
private theorem hpT_g6_3_5 : buildWUTables 82 40 = (pB_g6_3_5, pT_g6_3_5) := rank_eq_82_40
private abbrev pB_g6_3_9 := baseRank_79_37
private abbrev pT_g6_3_9 := tailRank_79_37
private theorem hpT_g6_3_9 : buildWUTables 79 37 = (pB_g6_3_9, pT_g6_3_9) := rank_eq_79_37
private abbrev pB_g6_3_13 := baseRank_74_33
private abbrev pT_g6_3_13 := tailRank_74_33
private theorem hpT_g6_3_13 : buildWUTables 74 33 = (pB_g6_3_13, pT_g6_3_13) := rank_eq_74_33
private abbrev pB_g6_3_14 := baseRank_73_33
private abbrev pT_g6_3_14 := tailRank_73_33
private theorem hpT_g6_3_14 : buildWUTables 73 33 = (pB_g6_3_14, pT_g6_3_14) := rank_eq_73_33
private abbrev pB_g6_3_17 := baseRank_63_28
private abbrev pT_g6_3_17 := tailRank_63_28
private theorem hpT_g6_3_17 : buildWUTables 63 28 = (pB_g6_3_17, pT_g6_3_17) := rank_eq_63_28
private abbrev pB_g6_3_33 := baseRank_112_54
private abbrev pT_g6_3_33 := tailRank_112_54
private theorem hpT_g6_3_33 : buildWUTables 112 54 = (pB_g6_3_33, pT_g6_3_33) := rank_eq_112_54
private abbrev pB_g6_3_36 := baseRank_94_44
private abbrev pT_g6_3_36 := tailRank_94_44
private theorem hpT_g6_3_36 : buildWUTables 94 44 = (pB_g6_3_36, pT_g6_3_36) := rank_eq_94_44
private abbrev pB_g6_3_44 := baseRank_106_48
private abbrev pT_g6_3_44 := tailRank_106_48
private theorem hpT_g6_3_44 : buildWUTables 106 48 = (pB_g6_3_44, pT_g6_3_44) := rank_eq_106_48
private abbrev pB_g6_3_51 := baseRank_87_40
private abbrev pT_g6_3_51 := tailRank_87_40
private theorem hpT_g6_3_51 : buildWUTables 87 40 = (pB_g6_3_51, pT_g6_3_51) := rank_eq_87_40
private abbrev pB_g6_3_54 := baseRank_85_40
private abbrev pT_g6_3_54 := tailRank_85_40
private theorem hpT_g6_3_54 : buildWUTables 85 40 = (pB_g6_3_54, pT_g6_3_54) := rank_eq_85_40
private abbrev pB_g6_3_56 := baseRank_52_22
private abbrev pT_g6_3_56 := tailRank_52_22
private theorem hpT_g6_3_56 : buildWUTables 52 22 = (pB_g6_3_56, pT_g6_3_56) := rank_eq_52_22
private abbrev pB_g6_3_58 := baseRank_85_39
private abbrev pT_g6_3_58 := tailRank_85_39
private theorem hpT_g6_3_58 : buildWUTables 85 39 = (pB_g6_3_58, pT_g6_3_58) := rank_eq_85_39
private abbrev pB_g6_3_63 := baseRank_129_59
private abbrev pT_g6_3_63 := tailRank_129_59
private theorem hpT_g6_3_63 : buildWUTables 129 59 = (pB_g6_3_63, pT_g6_3_63) := rank_eq_129_59
private abbrev pB_g6_3_75 := baseRank_116_53
private abbrev pT_g6_3_75 := tailRank_116_53
private theorem hpT_g6_3_75 : buildWUTables 116 53 = (pB_g6_3_75, pT_g6_3_75) := rank_eq_116_53
private abbrev pB_g6_3_77 := baseRank_83_37
private abbrev pT_g6_3_77 := tailRank_83_37
private theorem hpT_g6_3_77 : buildWUTables 83 37 = (pB_g6_3_77, pT_g6_3_77) := rank_eq_83_37
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 3 => (pB_g6_3_3, pT_g6_3_3)
  | 5 => (pB_g6_3_5, pT_g6_3_5)
  | 9 => (pB_g6_3_9, pT_g6_3_9)
  | 13 => (pB_g6_3_13, pT_g6_3_13)
  | 14 => (pB_g6_3_14, pT_g6_3_14)
  | 17 => (pB_g6_3_17, pT_g6_3_17)
  | 33 => (pB_g6_3_33, pT_g6_3_33)
  | 36 => (pB_g6_3_36, pT_g6_3_36)
  | 44 => (pB_g6_3_44, pT_g6_3_44)
  | 51 => (pB_g6_3_51, pT_g6_3_51)
  | 54 => (pB_g6_3_54, pT_g6_3_54)
  | 56 => (pB_g6_3_56, pT_g6_3_56)
  | 58 => (pB_g6_3_58, pT_g6_3_58)
  | 63 => (pB_g6_3_63, pT_g6_3_63)
  | 75 => (pB_g6_3_75, pT_g6_3_75)
  | 77 => (pB_g6_3_77, pT_g6_3_77)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_14 : statsWU 271 73 33 = (328287, 50309460, 15528531, 9265753508) := groupStats_271_73_33
private def ivs_g6_3_3 : List AQInterval := [⟨14, 225, 6, 382920, 1465676, 0, 0, 0⟩, ⟨14, 201, 2, 1465677, 6950000, 0, 0, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (328287, 50309460, 15528531, 9265753508)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon true 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_3_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_14 : statsWU 270 73 33 = (326893, 49931686, 15461194, 9163376754) := groupStats_270_73_33
private def ivs_g6_3_4 : List AQInterval := [⟨14, 222, 6, 513991, 888140, 0, 0, 0⟩, ⟨14, 228, 5, 888141, 2267682, 31894477277, 30680212810, 0⟩, ⟨14, 257, 3, 2267683, 6950000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (326893, 49931686, 15461194, 9163376754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon true 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_4_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_14 : statsWU 269 73 33 = (325499, 49555306, 15393857, 9061754154) := groupStats_269_73_33
private def ivs_g6_3_5 : List AQInterval := [⟨14, 226, 6, 645062, 797023, 0, 0, 0⟩, ⟨14, 225, 5, 797024, 2069617, 43306186807, 41318885145, 0⟩, ⟨14, 203, 2, 2069618, 6950000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (325499, 49555306, 15393857, 9061754154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon true 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_5_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_14 : statsWU 268 73 33 = (324105, 49180320, 15326520, 8960882920) := groupStats_268_73_33
private def ivs_g6_3_6 : List AQInterval := [⟨14, 228, 5, 776133, 2062399, 47336253617, 45523081478, 0⟩, ⟨14, 205, 2, 2062400, 6950000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (324105, 49180320, 15326520, 8960882920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon true 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_6_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_14 : statsWU 267 73 33 = (322711, 48806728, 15259183, 8860760264) := groupStats_267_73_33
private def ivs_g6_3_7 : List AQInterval := [⟨14, 233, 5, 907204, 2239701, 27367203753, 26117333859, 0⟩, ⟨14, 206, 2, 2239702, 6950000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (322711, 48806728, 15259183, 8860760264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon true 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_7_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_14 : statsWU 266 73 33 = (321317, 48434530, 15191846, 8761383398) := groupStats_266_73_33
private def ivs_g6_3_8 : List AQInterval := [⟨14, 238, 5, 1038275, 2369305, 13505181142, 12575443557, 0⟩, ⟨14, 207, 2, 2369306, 6950000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (321317, 48434530, 15191846, 8761383398)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon true 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_8_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_14 : statsWU 265 73 33 = (319923, 48063726, 15124509, 8662749534) := groupStats_265_73_33
private def ivs_g6_3_9 : List AQInterval := [⟨14, 242, 5, 1169346, 2444206, 0, 0, 0⟩, ⟨14, 209, 2, 2444207, 6950000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 14)
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (319923, 48063726, 15124509, 8662749534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon true 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_9_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_3 : statsWU 181 49 22 = (101430, 10386754, 3211628, 1278831372) := groupStats_181_49_22
private theorem hst_g6_3_10_5 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) := groupStats_274_82_40
private theorem hst_g6_3_10_14 : statsWU 264 73 33 = (318529, 47694316, 15057172, 8564855884) := groupStats_264_73_33
private def ivs_g6_3_10 : List AQInterval := [⟨14, 240, 5, 1300417, 1577408, 0, 0, 0⟩, ⟨3, 164, 3, 1577409, 3275757, 2490303123, 2033986313, 0⟩, ⟨5, 226, 2, 3275758, 6950000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (101430, 10386754, 3211628, 1278831372)
  | 5 => (412542, 64716204, 21960420, 12095022714)
  | 14 => (318529, 47694316, 15057172, 8564855884)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon true 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_14.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_5.symm | inr hi => subst hi; exact hst_g6_3_10_14.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_5 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) := groupStats_273_82_40
private theorem hst_g6_3_11_17 : statsWU 228 63 28 = (206190, 26660280, 8394050, 4135671150) := groupStats_228_63_28
private def ivs_g6_3_11 : List AQInterval := [⟨17, 209, 4, 1431488, 2711671, 8164572371, 7671602206, 0⟩, ⟨5, 201, 1, 2711672, 6950000, 309681286811, 309596070047, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 5) || ((i == 17))
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (410779, 64233142, 21864357, 11962663726)
  | 17 => (206190, 26660280, 8394050, 4135671150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon true 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_17.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_11_5.symm | inr hi => subst hi; exact hst_g6_3_11_17.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_5 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) := groupStats_272_82_40
private theorem hst_g6_3_12_9 : statsWU 287 79 37 = (406049, 66063437, 20831676, 12893460173) := groupStats_287_79_37
private def ivs_g6_3_12 : List AQInterval := [⟨9, 268, 5, 1562559, 2785109, 6949193331, 5766314371, 0⟩, ⟨5, 201, 1, 2785110, 6950000, 384969719025, 384886167391, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 5) || ((i == 9))
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (409016, 63751843, 21768294, 11831269099)
  | 9 => (406049, 66063437, 20831676, 12893460173)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon true 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_9.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_12_5.symm | inr hi => subst hi; exact hst_g6_3_12_9.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_5 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) := groupStats_271_82_40
private theorem hst_g6_3_13_77 : statsWU 293 83 37 = (450965, 75152201, 24206912, 14988316497) := groupStats_293_83_37
private def ivs_g6_3_13 : List AQInterval := [⟨77, 274, 5, 1693630, 2827571, 22646186798, 20551606411, 0⟩, ⟨5, 229, 2, 2827572, 5385182, 245452007481, 244929072086, 0⟩, ⟨5, 287, 3, 5385183, 6950000, 0, 0, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 5) || ((i == 77))
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 63272307, 21672231, 11700835307)
  | 77 => (450965, 75152201, 24206912, 14988316497)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon true 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_77.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_13_5.symm | inr hi => subst hi; exact hst_g6_3_13_77.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_5 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private theorem hst_g6_3_14_77 : statsWU 292 83 37 = (449179, 74628903, 24108891, 14834990183) := groupStats_292_83_37
private def ivs_g6_3_14 : List AQInterval := [⟨77, 278, 5, 1824701, 2929002, 2918379948, 1596578988, 0⟩, ⟨5, 229, 2, 2929003, 5322647, 240101852690, 239597538312, 0⟩, ⟨5, 289, 3, 5322648, 6950000, 0, 0, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 5) || ((i == 77))
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (405490, 62794534, 21576168, 11571358824)
  | 77 => (449179, 74628903, 24108891, 14834990183)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon true 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_77.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_14_5.symm | inr hi => subst hi; exact hst_g6_3_14_77.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_5 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) := groupStats_269_82_40
private theorem hst_g6_3_15_44 : statsWU 340 106 48 = (832608, 162899177, 57049426, 37829414385) := groupStats_340_106_48
private def ivs_g6_3_15 : List AQInterval := [⟨44, 331, 6, 1955772, 3027796, 30458171402, 27528708955, 0⟩, ⟨5, 229, 2, 3027797, 5238374, 237889143867, 237327618256, 0⟩, ⟨5, 290, 3, 5238375, 6950000, 0, 0, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 5) || ((i == 44))
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403727, 62318524, 21480105, 11442836124)
  | 44 => (832608, 162899177, 57049426, 37829414385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon true 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_44.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_15_5.symm | inr hi => subst hi; exact hst_g6_3_15_44.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_0 : statsWU 175 65 29 = (159285, 16420970, 6631665, 1981166480) := groupStats_175_65_29
private theorem hst_g6_3_16_44 : statsWU 339 106 48 = (829717, 161916237, 56846419, 37495214785) := groupStats_339_106_48
private def ivs_g6_3_16 : List AQInterval := [⟨44, 336, 6, 2086843, 3104695, 0, 0, 0⟩, ⟨0, 135, 1, 3104696, 6950000, 54925668733, 54902091023, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 0) || ((i == 44))
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159285, 16420970, 6631665, 1981166480)
  | 44 => (829717, 161916237, 56846419, 37495214785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon true 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_44.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_16_0.symm | inr hi => subst hi; exact hst_g6_3_16_44.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_0 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) := groupStats_174_65_29
private theorem hst_g6_3_17_33 : statsWU 343 112 54 = (934560, 185565325, 67826330, 43557709635) := groupStats_343_112_54
private def ivs_g6_3_17 : List AQInterval := [⟨33, 344, 6, 2217914, 3119174, 39457654474, 36067685431, 0⟩, ⟨0, 135, 1, 3119175, 6950000, 74469392320, 74448035407, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 0) || ((i == 33))
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158175, 16226720, 6583990, 1947172730)
  | 33 => (934560, 185565325, 67826330, 43557709635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon true 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_33.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_17_0.symm | inr hi => subst hi; exact hst_g6_3_17_33.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_36 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) := groupStats_287_94_44
private def ivs_g6_3_18 : List AQInterval := [⟨36, 293, 5, 2348985, 2994674, 0, 0, 0⟩, ⟨36, 290, 4, 2994675, 4218366, 27143968842, 25528424977, 0⟩, ⟨36, 248, 2, 4218367, 6950000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (553095, 91924695, 33620835, 18061124445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon true 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_18_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_5 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) := groupStats_265_82_40
private theorem hst_g6_3_19_75 : statsWU 368 116 53 = (1074816, 227926368, 80643987, 57310258464) := groupStats_368_116_53
private def ivs_g6_3_19 : List AQInterval := [⟨75, 372, 6, 2480056, 3602560, 17705484558, 13908037438, 0⟩, ⟨5, 237, 2, 3602561, 5933207, 192870017570, 192216296012, 0⟩, ⟨5, 296, 3, 5933208, 6950000, 0, 0, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 5) || ((i == 75))
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396675, 60432114, 21095853, 10938212634)
  | 75 => (1074816, 227926368, 80643987, 57310258464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon true 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_75.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_19_5.symm | inr hi => subst hi; exact hst_g6_3_19_75.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_5 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private theorem hst_g6_3_20_56 : statsWU 160 52 22 = (96255, 8907509, 3199783, 976434249) := groupStats_160_52_22
private theorem hst_g6_3_20_63 : statsWU 346 129 59 = (1203450, 245474690, 99890280, 58505606020) := groupStats_346_129_59
private def ivs_g6_3_20 : List AQInterval := [⟨63, 363, 6, 2611127, 3816222, 28564737361, 21209570027, 0⟩, ⟨56, 147, 1, 3816223, 6525772, 52165397706, 52087250158, 0⟩, ⟨5, 297, 3, 6525773, 6950000, 0, 0, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 5) || ((i == 56) || ((i == 63)))
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (394912, 59964919, 20999790, 10814405959)
  | 56 => (96255, 8907509, 3199783, 976434249)
  | 63 => (1203450, 245474690, 99890280, 58505606020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon true 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_56.symm | inr hi => subst hi; exact hpT_g6_3_63.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_20_56.symm | inr hi => subst hi; exact hst_g6_3_20_63.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_0 : statsWU 170 65 29 = (153735, 15460820, 6393290, 1815049430) := groupStats_170_65_29
private theorem hst_g6_3_21_5 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private theorem hst_g6_3_21_58 : statsWU 253 85 39 = (397620, 58450140, 21801420, 10137189360) := groupStats_253_85_39
private def ivs_g6_3_21 : List AQInterval := [⟨58, 262, 4, 2742198, 3243497, 14711717170, 13732911197, 0⟩, ⟨0, 171, 2, 3243498, 6325486, 22513784984, 22287326684, 0⟩, ⟨5, 298, 3, 6325487, 6950000, 0, 0, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 58)))
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153735, 15460820, 6393290, 1815049430)
  | 5 => (393149, 59499487, 20903727, 10691531911)
  | 58 => (397620, 58450140, 21801420, 10137189360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon true 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_58.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_21_5.symm | inr hi => subst hi; exact hst_g6_3_21_58.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_5 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private theorem hst_g6_3_22_54 : statsWU 252 85 40 = (397003, 58160468, 21799700, 10048900330) := groupStats_252_85_40
private def ivs_g6_3_22 : List AQInterval := [⟨54, 268, 4, 2873269, 3901159, 0, 0, 0⟩, ⟨5, 239, 2, 3901160, 5976720, 177897619263, 177232644357, 0⟩, ⟨5, 299, 3, 5976721, 6950000, 0, 0, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391386, 59035818, 20807664, 10569586964)
  | 54 => (397003, 58160468, 21799700, 10048900330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon true 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_22_5.symm | inr hi => subst hi; exact hst_g6_3_22_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_5 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) := groupStats_261_82_40
private theorem hst_g6_3_23_13 : statsWU 194 74 33 = (225624, 25885951, 10689532, 3466560559) := groupStats_194_74_33
private theorem hst_g6_3_23_54 : statsWU 251 85 40 = (395117, 57685196, 21693305, 9929131786) := groupStats_251_85_40
private def ivs_g6_3_23 : List AQInterval := [⟨54, 270, 4, 3004340, 3161655, 0, 0, 0⟩, ⟨13, 214, 3, 3161656, 5102662, 0, 0, 0⟩, ⟨5, 243, 2, 5102663, 6950000, 0, 0, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389623, 58573912, 20711601, 10448567592)
  | 13 => (225624, 25885951, 10689532, 3466560559)
  | 54 => (395117, 57685196, 21693305, 9929131786)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon true 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_13.symm | inr hi => subst hi; exact hpT_g6_3_54.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_23_13.symm | inr hi => subst hi; exact hst_g6_3_23_54.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_36 : statsWU 281 94 44 = (539325, 88007130, 32761785, 16946537040) := groupStats_281_94_44
private def ivs_g6_3_24 : List AQInterval := [⟨36, 294, 4, 3135411, 4047154, 55655758865, 53441710216, 0⟩, ⟨36, 289, 3, 4047155, 5834516, 61426135450, 60225477258, 0⟩, ⟨36, 309, 3, 5834517, 6950000, 0, 0, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (539325, 88007130, 32761785, 16946537040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon true 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_24_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_36 : statsWU 280 94 44 = (537030, 87362235, 32618610, 16765321545) := groupStats_280_94_44
private def ivs_g6_3_25 : List AQInterval := [⟨36, 300, 4, 3266482, 4299581, 30587515030, 28687160327, 0⟩, ⟨36, 258, 2, 4299582, 6251079, 266096653073, 264801197860, 0⟩, ⟨36, 309, 3, 6251080, 6950000, 0, 0, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (537030, 87362235, 32618610, 16765321545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon true 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_25_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_36 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) := groupStats_279_94_44
private def ivs_g6_3_26 : List AQInterval := [⟨36, 304, 4, 3397553, 4472059, 4401217720, 3060464471, 0⟩, ⟨36, 261, 2, 4472060, 6651558, 226750775937, 225919343021, 0⟩, ⟨36, 312, 3, 6651559, 6950000, 0, 0, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (534735, 86719635, 32475435, 16585393545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon true 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_26_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_36 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) := groupStats_278_94_44
private def ivs_g6_3_27 : List AQInterval := [⟨36, 308, 4, 3528624, 4538163, 0, 0, 0⟩, ⟨36, 261, 2, 4538164, 6580240, 227363401177, 226447866582, 0⟩, ⟨36, 311, 3, 6580241, 6950000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (532440, 86079330, 32332260, 16406748450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon true 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_27_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_0 : statsWU 163 65 29 = (145965, 14163230, 6059565, 1598320820) := groupStats_163_65_29
private def ivs_g6_3_28 : List AQInterval := [⟨0, 180, 2, 3659695, 6315607, 29630557712, 29251086779, 0⟩, ⟨0, 188, 2, 6315608, 6950000, 0, 0, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145965, 14163230, 6059565, 1598320820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon true 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_29_0 : statsWU 162 65 29 = (144855, 13982300, 6011890, 1568829230) := groupStats_162_65_29
private def ivs_g6_3_29 : List AQInterval := [⟨0, 183, 2, 3790766, 6725222, 13077162046, 12855730341, 0⟩, ⟨0, 193, 2, 6725223, 6950000, 0, 0, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144855, 13982300, 6011890, 1568829230)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_29 : checkProfileCanon true 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_30_0 : statsWU 161 65 29 = (143745, 13802480, 5964215, 1539698390) := groupStats_161_65_29
private def ivs_g6_3_30 : List AQInterval := [⟨0, 186, 2, 3921837, 6950000, 5592492302, 5401535619, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143745, 13802480, 5964215, 1539698390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon true 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_0 : statsWU 160 65 29 = (142635, 13623770, 5916540, 1510926080) := groupStats_160_65_29
private def ivs_g6_3_31 : List AQInterval := [⟨0, 186, 2, 4052908, 6950000, 0, 0, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142635, 13623770, 5916540, 1510926080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_31 : checkProfileCanon true 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_31_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_32_0 : statsWU 159 65 29 = (141525, 13446170, 5868865, 1482510080) := groupStats_159_65_29
private def ivs_g6_3_32 : List AQInterval := [⟨0, 188, 2, 4183979, 6950000, 0, 0, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141525, 13446170, 5868865, 1482510080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_32 : checkProfileCanon true 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_32_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_33_0 : statsWU 158 65 29 = (140415, 13269680, 5821190, 1454448170) := groupStats_158_65_29
private def ivs_g6_3_33 : List AQInterval := [⟨0, 189, 2, 4315050, 6950000, 0, 0, 0⟩]
private def mask_g6_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140415, 13269680, 5821190, 1454448170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_33 : checkProfileCanon true 33 6 3 ivs_g6_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_33) (mask := mask_g6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_33_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_34_0 : statsWU 157 65 29 = (139305, 13094300, 5773515, 1426738130) := groupStats_157_65_29
private def ivs_g6_3_34 : List AQInterval := [⟨0, 191, 2, 4446121, 6950000, 0, 0, 0⟩]
private def mask_g6_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139305, 13094300, 5773515, 1426738130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_34 : checkProfileCanon true 34 6 3 ivs_g6_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_34) (mask := mask_g6_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_34_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_35_0 : statsWU 156 65 29 = (138195, 12920030, 5725840, 1399377740) := groupStats_156_65_29
private def ivs_g6_3_35 : List AQInterval := [⟨0, 194, 2, 4577192, 6950000, 0, 0, 0⟩]
private def mask_g6_3_35 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138195, 12920030, 5725840, 1399377740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_35 : checkProfileCanon true 35 6 3 ivs_g6_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_35) (mask := mask_g6_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_35_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_36_0 : statsWU 155 65 29 = (137085, 12746870, 5678165, 1372364780) := groupStats_155_65_29
private def ivs_g6_3_36 : List AQInterval := [⟨0, 193, 2, 4708263, 6499907, 0, 0, 0⟩, ⟨0, 154, 1, 6499908, 6950000, 0, 0, 0⟩]
private def mask_g6_3_36 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137085, 12746870, 5678165, 1372364780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_36 : checkProfileCanon true 36 6 3 ivs_g6_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_36) (mask := mask_g6_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_36_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_37_0 : statsWU 154 65 29 = (135975, 12574820, 5630490, 1345697030) := groupStats_154_65_29
private def ivs_g6_3_37 : List AQInterval := [⟨0, 194, 2, 4839334, 5340595, 0, 0, 0⟩, ⟨0, 147, 1, 5340596, 6950000, 0, 0, 0⟩]
private def mask_g6_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135975, 12574820, 5630490, 1345697030)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_37 : checkProfileCanon true 37 6 3 ivs_g6_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_37) (mask := mask_g6_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_38_51 : statsWU 262 87 40 = (431976, 65657728, 24257404, 11785375544) := groupStats_262_87_40
private def ivs_g6_3_38 : List AQInterval := [⟨51, 305, 3, 4970405, 6196355, 3055183173, 2106355726, 0⟩, ⟨51, 266, 2, 6196356, 6950000, 0, 0, 0⟩]
private def mask_g6_3_38 (i : Nat) : Bool := (i == 51)
private def pSt_g6_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431976, 65657728, 24257404, 11785375544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_38 : checkProfileCanon true 38 6 3 ivs_g6_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_38) (mask := mask_g6_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_51.symm)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_38_51.symm)
    (by decide +kernel)

private theorem hst_g6_3_39_51 : statsWU 261 87 40 = (430008, 65142112, 24143916, 11650284152) := groupStats_261_87_40
private def ivs_g6_3_39 : List AQInterval := [⟨51, 307, 3, 5101476, 6199829, 0, 0, 0⟩, ⟨51, 266, 2, 6199830, 6950000, 0, 0, 0⟩]
private def mask_g6_3_39 (i : Nat) : Bool := (i == 51)
private def pSt_g6_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430008, 65142112, 24143916, 11650284152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_39 : checkProfileCanon true 39 6 3 ivs_g6_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_39) (mask := mask_g6_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_51.symm)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_39_51.symm)
    (by decide +kernel)

private theorem hst_g6_3_40_51 : statsWU 260 87 40 = (428040, 64628464, 24030428, 11516222024) := groupStats_260_87_40
private def ivs_g6_3_40 : List AQInterval := [⟨51, 305, 3, 5232547, 5916242, 0, 0, 0⟩, ⟨51, 263, 2, 5916243, 6950000, 0, 0, 0⟩]
private def mask_g6_3_40 (i : Nat) : Bool := (i == 51)
private def pSt_g6_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428040, 64628464, 24030428, 11516222024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_40 : checkProfileCanon true 40 6 3 ivs_g6_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_40) (mask := mask_g6_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_51.symm)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_40_51.symm)
    (by decide +kernel)

private theorem hst_g6_3_41_36 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) := groupStats_264_94_44
private def ivs_g6_3_41 : List AQInterval := [⟨36, 323, 3, 5363618, 6903253, 0, 0, 0⟩, ⟨36, 325, 3, 6903254, 6950000, 0, 0, 0⟩]
private def mask_g6_3_41 (i : Nat) : Bool := (i == 36)
private def pSt_g6_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500310, 77356035, 30327810, 14037851745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_41 : checkProfileCanon true 41 6 3 ivs_g6_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_41) (mask := mask_g6_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_36.symm)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_41_36.symm)
    (by decide +kernel)

private theorem hst_g6_3_42_0 : statsWU 149 65 29 = (130425, 11731220, 5392115, 1217458730) := groupStats_149_65_29
private def ivs_g6_3_42 : List AQInterval := [⟨0, 155, 1, 5494689, 6950000, 45818155989, 45679701154, 0⟩]
private def mask_g6_3_42 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (130425, 11731220, 5392115, 1217458730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_42 : checkProfileCanon true 42 6 3 ivs_g6_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_42) (mask := mask_g6_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_42_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_43_0 : statsWU 148 65 29 = (129315, 11565830, 5344440, 1192815620) := groupStats_148_65_29
private def ivs_g6_3_43 : List AQInterval := [⟨0, 153, 1, 5625760, 6950000, 28007688147, 27993971424, 0⟩]
private def mask_g6_3_43 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (129315, 11565830, 5344440, 1192815620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_43 : checkProfileCanon true 43 6 3 ivs_g6_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_43) (mask := mask_g6_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_43_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_44_0 : statsWU 147 65 29 = (128205, 11401550, 5296765, 1168502180) := groupStats_147_65_29
private def ivs_g6_3_44 : List AQInterval := [⟨0, 152, 1, 5756831, 6950000, 18940506863, 18952863811, 0⟩]
private def mask_g6_3_44 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (128205, 11401550, 5296765, 1168502180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_44 : checkProfileCanon true 44 6 3 ivs_g6_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_44) (mask := mask_g6_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_44_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_45_0 : statsWU 146 65 29 = (127095, 11238380, 5249090, 1144516190) := groupStats_146_65_29
private def ivs_g6_3_45 : List AQInterval := [⟨0, 151, 1, 5887902, 6950000, 13331101972, 13373453074, 0⟩]
private def mask_g6_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (127095, 11238380, 5249090, 1144516190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_45 : checkProfileCanon true 45 6 3 ivs_g6_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_45) (mask := mask_g6_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_46_0 : statsWU 145 65 29 = (125985, 11076320, 5201415, 1120855430) := groupStats_145_65_29
private def ivs_g6_3_46 : List AQInterval := [⟨0, 151, 1, 6018973, 6950000, 5704850637, 5744607632, 0⟩]
private def mask_g6_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (125985, 11076320, 5201415, 1120855430)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_46 : checkProfileCanon true 46 6 3 ivs_g6_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_46) (mask := mask_g6_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_46_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_47_0 : statsWU 144 65 29 = (124875, 10915370, 5153740, 1097517680) := groupStats_144_65_29
private def ivs_g6_3_47 : List AQInterval := [⟨0, 152, 1, 6150044, 6950000, 0, 0, 0⟩]
private def mask_g6_3_47 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (124875, 10915370, 5153740, 1097517680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_47 : checkProfileCanon true 47 6 3 ivs_g6_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_47) (mask := mask_g6_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_47_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_48_0 : statsWU 143 65 29 = (123765, 10755530, 5106065, 1074500720) := groupStats_143_65_29
private def ivs_g6_3_48 : List AQInterval := [⟨0, 153, 1, 6281115, 6950000, 0, 0, 0⟩]
private def mask_g6_3_48 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (123765, 10755530, 5106065, 1074500720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_48 : checkProfileCanon true 48 6 3 ivs_g6_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_48) (mask := mask_g6_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_48_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_49_0 : statsWU 142 65 29 = (122655, 10596800, 5058390, 1051802330) := groupStats_142_65_29
private def ivs_g6_3_49 : List AQInterval := [⟨0, 153, 1, 6412186, 6950000, 0, 0, 0⟩]
private def mask_g6_3_49 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122655, 10596800, 5058390, 1051802330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_49 : checkProfileCanon true 49 6 3 ivs_g6_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_49) (mask := mask_g6_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_49_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_50_0 : statsWU 141 65 29 = (121545, 10439180, 5010715, 1029420290) := groupStats_141_65_29
private def ivs_g6_3_50 : List AQInterval := [⟨0, 154, 1, 6543257, 6950000, 0, 0, 0⟩]
private def mask_g6_3_50 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (121545, 10439180, 5010715, 1029420290)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_50 : checkProfileCanon true 50 6 3 ivs_g6_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_50) (mask := mask_g6_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_50_0.symm)
    (by decide +kernel)

theorem groupHi_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 3 ivs = true := by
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
  | 42 => exact ⟨ivs_g6_3_42, hpr_g6_3_42⟩
  | 43 => exact ⟨ivs_g6_3_43, hpr_g6_3_43⟩
  | 44 => exact ⟨ivs_g6_3_44, hpr_g6_3_44⟩
  | 45 => exact ⟨ivs_g6_3_45, hpr_g6_3_45⟩
  | 46 => exact ⟨ivs_g6_3_46, hpr_g6_3_46⟩
  | 47 => exact ⟨ivs_g6_3_47, hpr_g6_3_47⟩
  | 48 => exact ⟨ivs_g6_3_48, hpr_g6_3_48⟩
  | 49 => exact ⟨ivs_g6_3_49, hpr_g6_3_49⟩
  | 50 => exact ⟨ivs_g6_3_50, hpr_g6_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
