import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g2_1_a_0 := baseRank_56_24
private abbrev pT_g2_1_a_0 := tailRank_56_24
private theorem hpT_g2_1_a_0 : buildWUTables 56 24 = (pB_g2_1_a_0, pT_g2_1_a_0) := rank_eq_56_24
private abbrev pB_g2_1_a_5 := baseRank_90_38
private abbrev pT_g2_1_a_5 := tailRank_90_38
private theorem hpT_g2_1_a_5 : buildWUTables 90 38 = (pB_g2_1_a_5, pT_g2_1_a_5) := rank_eq_90_38
private abbrev pB_g2_1_a_6 := baseRank_106_47
private abbrev pT_g2_1_a_6 := tailRank_106_47
private theorem hpT_g2_1_a_6 : buildWUTables 106 47 = (pB_g2_1_a_6, pT_g2_1_a_6) := rank_eq_106_47
private abbrev pB_g2_1_a_8 := baseRank_86_42
private abbrev pT_g2_1_a_8 := tailRank_86_42
private theorem hpT_g2_1_a_8 : buildWUTables 86 42 = (pB_g2_1_a_8, pT_g2_1_a_8) := rank_eq_86_42
private abbrev pB_g2_1_a_10 := baseRank_106_48
private abbrev pT_g2_1_a_10 := tailRank_106_48
private theorem hpT_g2_1_a_10 : buildWUTables 106 48 = (pB_g2_1_a_10, pT_g2_1_a_10) := rank_eq_106_48
private abbrev pB_g2_1_a_11 := baseRank_105_48
private abbrev pT_g2_1_a_11 := tailRank_105_48
private theorem hpT_g2_1_a_11 : buildWUTables 105 48 = (pB_g2_1_a_11, pT_g2_1_a_11) := rank_eq_105_48
private abbrev pB_g2_1_a_12 := baseRank_98_46
private abbrev pT_g2_1_a_12 := tailRank_98_46
private theorem hpT_g2_1_a_12 : buildWUTables 98 46 = (pB_g2_1_a_12, pT_g2_1_a_12) := rank_eq_98_46
private abbrev pB_g2_1_a_17 := baseRank_149_66
private abbrev pT_g2_1_a_17 := tailRank_149_66
private theorem hpT_g2_1_a_17 : buildWUTables 149 66 = (pB_g2_1_a_17, pT_g2_1_a_17) := rank_eq_149_66
private abbrev pB_g2_1_a_26 := baseRank_146_67
private abbrev pT_g2_1_a_26 := tailRank_146_67
private theorem hpT_g2_1_a_26 : buildWUTables 146 67 = (pB_g2_1_a_26, pT_g2_1_a_26) := rank_eq_146_67
private abbrev pB_g2_1_a_28 := baseRank_158_71
private abbrev pT_g2_1_a_28 := tailRank_158_71
private theorem hpT_g2_1_a_28 : buildWUTables 158 71 = (pB_g2_1_a_28, pT_g2_1_a_28) := rank_eq_158_71
private abbrev pB_g2_1_a_29 := baseRank_166_81
private abbrev pT_g2_1_a_29 := tailRank_166_81
private theorem hpT_g2_1_a_29 : buildWUTables 166 81 = (pB_g2_1_a_29, pT_g2_1_a_29) := rank_eq_166_81
private def pTbl_g2_1_a (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g2_1_a_0, pT_g2_1_a_0)
  | 5 => (pB_g2_1_a_5, pT_g2_1_a_5)
  | 6 => (pB_g2_1_a_6, pT_g2_1_a_6)
  | 8 => (pB_g2_1_a_8, pT_g2_1_a_8)
  | 10 => (pB_g2_1_a_10, pT_g2_1_a_10)
  | 11 => (pB_g2_1_a_11, pT_g2_1_a_11)
  | 12 => (pB_g2_1_a_12, pT_g2_1_a_12)
  | 17 => (pB_g2_1_a_17, pT_g2_1_a_17)
  | 26 => (pB_g2_1_a_26, pT_g2_1_a_26)
  | 28 => (pB_g2_1_a_28, pT_g2_1_a_28)
  | 29 => (pB_g2_1_a_29, pT_g2_1_a_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_a_1_6 : statsWU 359 106 47 = (884160, 181428720, 60565592, 44390041200) := groupStats_359_106_47
private def ivs_g2_1_a_1 : List AQInterval := [⟨6, 291, 25, 133669, 221133, 251039922632, 241425308693, 0⟩, ⟨6, 301, 25, 221134, 310143, 0, 0, 0⟩, ⟨6, 308, 24, 310144, 370647, 122753235069, 113553144370, 0⟩, ⟨6, 310, 22, 370648, 434411, 0, 0, 0⟩, ⟨6, 319, 22, 434412, 508291, 22256166165, 14009305593, 0⟩, ⟨6, 286, 9, 508292, 653233, 1907036901634, 1902919319031, 0⟩, ⟨6, 256, 0, 653234, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_1 (i : Nat) : Bool := (i == 6)
private def pSt_g2_1_a_1 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (884160, 181428720, 60565592, 44390041200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_1 : checkProfileCanon false 1 2 1 ivs_g2_1_a_1 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_1) (mask := mask_g2_1_a_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_a_6.symm)
    (by intro i hi; unfold mask_g2_1_a_1 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_a_1_6.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_2_6 : statsWU 358 106 47 = (881280, 180394800, 60363696, 44018863920) := groupStats_358_106_47
private def ivs_g2_1_a_2 : List AQInterval := [⟨6, 308, 23, 264740, 372200, 239333831270, 230691307573, 0⟩, ⟨6, 310, 22, 372201, 427931, 0, 0, 0⟩, ⟨6, 319, 22, 427932, 502826, 19047645874, 10837422969, 0⟩, ⟨6, 327, 22, 502827, 559121, 28586152822, 19921275056, 0⟩, ⟨6, 326, 20, 559122, 620631, 0, 0, 0⟩, ⟨6, 335, 20, 620632, 701616, 0, 0, 0⟩, ⟨6, 260, 0, 701617, 3930000, 2957780027956, 2956125128668, 0⟩]
private def mask_g2_1_a_2 (i : Nat) : Bool := (i == 6)
private def pSt_g2_1_a_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (881280, 180394800, 60363696, 44018863920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_2 : checkProfileCanon false 2 2 1 ivs_g2_1_a_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_2) (mask := mask_g2_1_a_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_a_6.symm)
    (by intro i hi; unfold mask_g2_1_a_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_a_2_6.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_3_6 : statsWU 357 106 47 = (878400, 179363760, 60161800, 43649751600) := groupStats_357_106_47
private def ivs_g2_1_a_3 : List AQInterval := [⟨6, 325, 22, 395811, 537551, 30346336055, 22185668957, 0⟩, ⟨6, 322, 20, 537552, 573220, 0, 0, 0⟩, ⟨6, 328, 20, 573221, 632504, 0, 0, 0⟩, ⟨6, 336, 20, 632505, 703723, 0, 0, 0⟩, ⟨6, 334, 18, 703724, 768083, 58953941119, 50607611695, 0⟩, ⟨6, 342, 18, 768084, 854717, 0, 0, 0⟩, ⟨6, 304, 9, 854718, 1003035, 1603658973871, 1599765973935, 0⟩, ⟨6, 256, 0, 1003036, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_3 (i : Nat) : Bool := (i == 6)
private def pSt_g2_1_a_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (878400, 179363760, 60161800, 43649751600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_3 : checkProfileCanon false 3 2 1 ivs_g2_1_a_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_3) (mask := mask_g2_1_a_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_a_6.symm)
    (by intro i hi; unfold mask_g2_1_a_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_a_3_6.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_4_6 : statsWU 356 106 47 = (875520, 178335600, 59959904, 43282698480) := groupStats_356_106_47
private theorem hst_g2_1_a_4_8 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private theorem hst_g2_1_a_4_17 : statsWU 529 149 66 = (2563554, 770845586, 247340550, 277342519664) := groupStats_529_149_66
private def ivs_g2_1_a_4 : List AQInterval := [⟨17, 485, 29, 526882, 632041, 140586093216, 103368728231, 0⟩, ⟨8, 265, 16, 632042, 731632, 1380885439, 0, 0⟩, ⟨8, 263, 14, 731633, 836773, 12804417486, 10362409284, 0⟩, ⟨8, 268, 13, 836774, 973521, 52361175660, 49740530095, 0⟩, ⟨8, 241, 7, 973522, 1204097, 271881652677, 270478070928, 0⟩, ⟨6, 256, 0, 1204098, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_4 (i : Nat) : Bool := (i == 6) || ((i == 8) || ((i == 17)))
private def pSt_g2_1_a_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (875520, 178335600, 59959904, 43282698480)
  | 8 => (460530, 74063415, 25697488, 14158940025)
  | 17 => (2563554, 770845586, 247340550, 277342519664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_4 : checkProfileCanon false 4 2 1 ivs_g2_1_a_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_4) (mask := mask_g2_1_a_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_8.symm | inr hi => subst hi; exact hpT_g2_1_a_17.symm)
    (by intro i hi; unfold mask_g2_1_a_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_4_8.symm | inr hi => subst hi; exact hst_g2_1_a_4_17.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_5_0 : statsWU 175 56 24 = (122100, 12334300, 4381500, 1477531000) := groupStats_175_56_24
private theorem hst_g2_1_a_5_8 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private theorem hst_g2_1_a_5_26 : statsWU 387 146 67 = (1713600, 391629680, 160997650, 104456370800) := groupStats_387_146_67
private theorem hst_g2_1_a_5_28 : statsWU 515 158 71 = (2768832, 818930640, 283026684, 287763337488) := groupStats_515_158_71
private theorem hst_g2_1_a_5_29 : statsWU 495 166 81 = (2912476, 837557225, 313447255, 283966365925) := groupStats_495_166_81
private def ivs_g2_1_a_5 : List AQInterval := [⟨28, 487, 27, 657953, 766882, 1066867659481, 1033544447944, 0⟩, ⟨29, 487, 27, 766883, 894679, 98027819808, 60368642805, 0⟩, ⟨8, 272, 13, 894680, 1033765, 797159533, 0, 0⟩, ⟨26, 394, 18, 1033766, 1213407, 686148840898, 656429826130, 0⟩, ⟨0, 128, 0, 1213408, 3930000, 295030565103, 295018651139, 0⟩]
private def mask_g2_1_a_5 (i : Nat) : Bool := (i == 0) || ((i == 8) || ((i == 26) || ((i == 28) || ((i == 29)))))
private def pSt_g2_1_a_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (122100, 12334300, 4381500, 1477531000)
  | 8 => (458595, 73521615, 25586892, 14007236025)
  | 26 => (1713600, 391629680, 160997650, 104456370800)
  | 28 => (2768832, 818930640, 283026684, 287763337488)
  | 29 => (2912476, 837557225, 313447255, 283966365925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_5 : checkProfileCanon false 5 2 1 ivs_g2_1_a_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_5) (mask := mask_g2_1_a_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_26.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_28.symm | inr hi => subst hi; exact hpT_g2_1_a_29.symm)
    (by intro i hi; unfold mask_g2_1_a_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_5_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_5_26.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_5_28.symm | inr hi => subst hi; exact hst_g2_1_a_5_29.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_6_5 : statsWU 259 90 38 = (444405, 67176811, 25572222, 11946206519) := groupStats_259_90_38
private theorem hst_g2_1_a_6_10 : statsWU 293 106 48 = (696731, 119826168, 47508097, 24150269164) := groupStats_293_106_48
private theorem hst_g2_1_a_6_11 : statsWU 298 105 48 = (700553, 122089478, 47396034, 24992010862) := groupStats_298_105_48
private theorem hst_g2_1_a_6_12 : statsWU 299 98 46 = (625241, 108271315, 39634818, 22161811723) := groupStats_299_98_46
private def ivs_g2_1_a_6 : List AQInterval := [⟨12, 299, 16, 789024, 922151, 25399918877, 21082194068, 0⟩, ⟨11, 301, 15, 922152, 1055052, 0, 0, 0⟩, ⟨10, 296, 13, 1055053, 1217540, 109571259561, 95112614774, 0⟩, ⟨10, 302, 12, 1217541, 1437923, 28788470514, 25399755996, 0⟩, ⟨5, 187, 0, 1437924, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_6 (i : Nat) : Bool := (i == 5) || ((i == 10) || ((i == 11) || ((i == 12))))
private def pSt_g2_1_a_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (444405, 67176811, 25572222, 11946206519)
  | 10 => (696731, 119826168, 47508097, 24150269164)
  | 11 => (700553, 122089478, 47396034, 24992010862)
  | 12 => (625241, 108271315, 39634818, 22161811723)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_6 : checkProfileCanon false 6 2 1 ivs_g2_1_a_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_6) (mask := mask_g2_1_a_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_10.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_a_11.symm | inr hi => subst hi; exact hpT_g2_1_a_12.symm)
    (by intro i hi; unfold mask_g2_1_a_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_6_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_a_6_11.symm | inr hi => subst hi; exact hst_g2_1_a_6_12.symm)
    (by decide +kernel)

private theorem hst_g2_1_a_7_5 : statsWU 258 90 38 = (442338, 66641458, 25449814, 11807550092) := groupStats_258_90_38
private theorem hst_g2_1_a_7_10 : statsWU 292 106 48 = (693840, 118979105, 47305090, 23902079705) := groupStats_292_106_48
private def ivs_g2_1_a_7 : List AQInterval := [⟨10, 301, 15, 920095, 1084135, 0, 0, 0⟩, ⟨10, 299, 13, 1084136, 1256540, 61591439148, 57887386041, 0⟩, ⟨10, 306, 12, 1256541, 1487523, 59203582779, 55743427692, 0⟩, ⟨10, 240, 3, 1487524, 2732819, 1298554598415, 1297556454306, 0⟩, ⟨5, 187, 0, 2732820, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_7 (i : Nat) : Bool := (i == 5) || ((i == 10))
private def pSt_g2_1_a_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (442338, 66641458, 25449814, 11807550092)
  | 10 => (693840, 118979105, 47305090, 23902079705)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_a_7 : checkProfileCanon false 7 2 1 ivs_g2_1_a_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a) (ySt := yStLit) (pSt := pSt_g2_1_a_7) (mask := mask_g2_1_a_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_a_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_a_5.symm | inr hi => subst hi; exact hpT_g2_1_a_10.symm)
    (by intro i hi; unfold mask_g2_1_a_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_a_7_5.symm | inr hi => subst hi; exact hst_g2_1_a_7_10.symm)
    (by decide +kernel)

theorem groupLo_2_1_a_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_g2_1_a_1, hpr_g2_1_a_1⟩
  | 2 => exact ⟨ivs_g2_1_a_2, hpr_g2_1_a_2⟩
  | 3 => exact ⟨ivs_g2_1_a_3, hpr_g2_1_a_3⟩
  | 4 => exact ⟨ivs_g2_1_a_4, hpr_g2_1_a_4⟩
  | 5 => exact ⟨ivs_g2_1_a_5, hpr_g2_1_a_5⟩
  | 6 => exact ⟨ivs_g2_1_a_6, hpr_g2_1_a_6⟩
  | 7 => exact ⟨ivs_g2_1_a_7, hpr_g2_1_a_7⟩
  | _ + 8 => omega

end Koala7000.Anchor25QCert
