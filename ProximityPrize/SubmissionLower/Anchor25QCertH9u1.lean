import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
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

private abbrev pB_g9_1_0 := baseRank_91_46
private abbrev pT_g9_1_0 := tailRank_91_46
private theorem hpT_g9_1_0 : buildWUTables 91 46 = (pB_g9_1_0, pT_g9_1_0) := rank_eq_91_46
private abbrev pB_g9_1_2 := baseRank_84_42
private abbrev pT_g9_1_2 := tailRank_84_42
private theorem hpT_g9_1_2 : buildWUTables 84 42 = (pB_g9_1_2, pT_g9_1_2) := rank_eq_84_42
private abbrev pB_g9_1_7 := baseRank_74_37
private abbrev pT_g9_1_7 := tailRank_74_37
private theorem hpT_g9_1_7 : buildWUTables 74 37 = (pB_g9_1_7, pT_g9_1_7) := rank_eq_74_37
private abbrev pB_g9_1_8 := baseRank_71_35
private abbrev pT_g9_1_8 := tailRank_71_35
private theorem hpT_g9_1_8 : buildWUTables 71 35 = (pB_g9_1_8, pT_g9_1_8) := rank_eq_71_35
private abbrev pB_g9_1_11 := baseRank_79_42
private abbrev pT_g9_1_11 := tailRank_79_42
private theorem hpT_g9_1_11 : buildWUTables 79 42 = (pB_g9_1_11, pT_g9_1_11) := rank_eq_79_42
private abbrev pB_g9_1_16 := baseRank_75_37
private abbrev pT_g9_1_16 := tailRank_75_37
private theorem hpT_g9_1_16 : buildWUTables 75 37 = (pB_g9_1_16, pT_g9_1_16) := rank_eq_75_37
private abbrev pB_g9_1_21 := baseRank_82_41
private abbrev pT_g9_1_21 := tailRank_82_41
private theorem hpT_g9_1_21 : buildWUTables 82 41 = (pB_g9_1_21, pT_g9_1_21) := rank_eq_82_41
private abbrev pB_g9_1_34 := baseRank_71_35
private abbrev pT_g9_1_34 := tailRank_71_35
private theorem hpT_g9_1_34 : buildWUTables 71 35 = (pB_g9_1_34, pT_g9_1_34) := rank_eq_71_35
private def pTbl_g9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 34 => (pB_g9_1_34, pT_g9_1_34)
  | 0 => (pB_g9_1_0, pT_g9_1_0)
  | 2 => (pB_g9_1_2, pT_g9_1_2)
  | 7 => (pB_g9_1_7, pT_g9_1_7)
  | 8 => (pB_g9_1_8, pT_g9_1_8)
  | 11 => (pB_g9_1_11, pT_g9_1_11)
  | 16 => (pB_g9_1_16, pT_g9_1_16)
  | 21 => (pB_g9_1_21, pT_g9_1_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_1_8_2 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) := groupStats_292_84_42
private def ivs_g9_1_8 : List AQInterval := [⟨2, 253, 4, 1028627, 2356142, 66756812442, 66118269702, 0⟩, ⟨2, 254, 4, 2356143, 2552553, 0, 0, 0⟩, ⟨2, 242, 2, 2552554, 5113777, 363951259497, 363612127011, 0⟩, ⟨2, 239, 2, 5113778, 6374216, 0, 0, 0⟩, ⟨2, 241, 2, 6374217, 6560000, 0, 0, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464099, 77219787, 25344501, 15356142843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon true 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_8_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_2 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) := groupStats_291_84_42
private def ivs_g9_1_9 : List AQInterval := [⟨2, 257, 4, 1159698, 2528181, 37172812442, 36537939967, 0⟩, ⟨2, 258, 4, 2528182, 2658838, 0, 0, 0⟩, ⟨2, 244, 2, 2658839, 5282034, 346200859497, 345863929170, 0⟩, ⟨2, 241, 2, 5282035, 6455309, 0, 0, 0⟩, ⟨2, 242, 2, 6455310, 6560000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462250, 76679879, 25241258, 15198489707)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon true 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_9_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_2 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) := groupStats_290_84_42
private def ivs_g9_1_10 : List AQInterval := [⟨2, 264, 4, 1290769, 2613479, 46107151688, 45447051451, 0⟩, ⟨2, 261, 4, 2613480, 2712995, 0, 0, 0⟩, ⟨2, 244, 2, 2712996, 5196693, 346200859497, 345863929170, 0⟩, ⟨2, 242, 2, 5196694, 6429401, 0, 0, 0⟩, ⟨2, 244, 2, 6429402, 6560000, 0, 0, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460401, 76141820, 25138015, 15041914538)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon true 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_10_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_2 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) := groupStats_289_84_42
private def ivs_g9_1_11 : List AQInterval := [⟨2, 265, 4, 1421840, 2774126, 0, 0, 0⟩, ⟨2, 266, 4, 2774127, 2800363, 0, 0, 0⟩, ⟨2, 244, 2, 2800364, 5220065, 321631268460, 321300944610, 0⟩, ⟨2, 243, 2, 5220066, 6405758, 0, 0, 0⟩, ⟨2, 245, 2, 6405759, 6560000, 0, 0, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon true 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_11_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_2 : statsWU 288 84 42 = (456703, 75071249, 24931529, 14731983309) := groupStats_288_84_42
private def ivs_g9_1_12 : List AQInterval := [⟨2, 268, 4, 1552911, 2726058, 0, 0, 0⟩, ⟨2, 264, 3, 2726059, 4480648, 0, 0, 0⟩, ⟨2, 267, 3, 4480649, 4642217, 0, 0, 0⟩, ⟨2, 247, 2, 4642218, 6560000, 0, 0, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456703, 75071249, 24931529, 14731983309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon true 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_12_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_2 : statsWU 287 84 42 = (454854, 74538737, 24828286, 14578619853) := groupStats_287_84_42
private def ivs_g9_1_13 : List AQInterval := [⟨2, 262, 4, 1683982, 2386996, 0, 0, 0⟩, ⟨2, 255, 3, 2386997, 3765769, 84952506054, 84507669936, 0⟩, ⟨2, 258, 3, 3765770, 4102067, 0, 0, 0⟩, ⟨2, 247, 2, 4102068, 6560000, 0, 0, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454854, 74538737, 24828286, 14578619853)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon true 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_0 : statsWU 291 91 46 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_46
private def ivs_g9_1_14 : List AQInterval := [⟨0, 275, 4, 1815053, 2997227, 17396542633, 16657009445, 0⟩, ⟨0, 275, 4, 2997228, 3057749, 0, 0, 0⟩, ⟨0, 273, 3, 3057750, 4836165, 0, 0, 0⟩, ⟨0, 275, 3, 4836166, 4944955, 0, 0, 0⟩, ⟨0, 312, 3, 4944956, 6560000, 0, 0, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532933, 89276547, 31463586, 17749724887)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon true 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_0 : statsWU 290 91 46 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_46
private def ivs_g9_1_15 : List AQInterval := [⟨0, 278, 4, 1946124, 3005474, 0, 0, 0⟩, ⟨0, 274, 3, 3005475, 4698966, 85925086416, 85392933324, 0⟩, ⟨0, 274, 3, 4698967, 4859454, 0, 0, 0⟩, ⟨0, 254, 2, 4859455, 6560000, 0, 0, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon true 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_0 : statsWU 289 91 46 = (528609, 88020425, 31201984, 17384820365) := groupStats_289_91_46
private theorem hst_g9_1_16_11 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_42
private def ivs_g9_1_16 : List AQInterval := [⟨0, 275, 4, 2077195, 2464119, 0, 0, 0⟩, ⟨11, 250, 3, 2464120, 3967332, 12079028600, 11690984920, 0⟩, ⟨11, 252, 3, 3967333, 4129865, 0, 0, 0⟩, ⟨11, 241, 2, 4129866, 6560000, 0, 0, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528609, 88020425, 31201984, 17384820365)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon true 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_16_0.symm | inr hi => subst hi; exact hst_g9_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_0 : statsWU 288 91 46 = (526447, 87395607, 31071183, 17204247963) := groupStats_288_91_46
private theorem hst_g9_1_17_11 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_42
private def ivs_g9_1_17 : List AQInterval := [⟨0, 279, 4, 2208266, 2396228, 0, 0, 0⟩, ⟨11, 251, 3, 2396229, 3721460, 45752986656, 45341606919, 0⟩, ⟨11, 248, 2, 3721461, 6414226, 101179354410, 100902970950, 0⟩, ⟨11, 250, 2, 6414227, 6560000, 0, 0, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 0) || (((i == 11)))
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526447, 87395607, 31071183, 17204247963)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon true 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_17_0.symm | inr hi => subst hi; exact hst_g9_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_11 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_42
private def ivs_g9_1_18 : List AQInterval := [⟨11, 253, 3, 2339337, 3693751, 47702974801, 47286501554, 0⟩, ⟨11, 252, 3, 3693752, 4027892, 0, 0, 0⟩, ⟨11, 246, 2, 4027893, 6560000, 0, 0, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon true 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_11 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_42
private def ivs_g9_1_19 : List AQInterval := [⟨11, 253, 3, 2470408, 3521958, 47440974801, 47024553561, 0⟩, ⟨11, 255, 3, 3521959, 4121449, 0, 0, 0⟩, ⟨11, 244, 2, 4121450, 6560000, 0, 0, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon true 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_11 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_42
private def ivs_g9_1_20 : List AQInterval := [⟨11, 256, 3, 2601479, 3718876, 34320974801, 33907157881, 0⟩, ⟨11, 258, 3, 3718877, 4196783, 0, 0, 0⟩, ⟨11, 244, 2, 4196784, 6560000, 0, 0, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon true 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_11 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_42
private def ivs_g9_1_21 : List AQInterval := [⟨11, 260, 3, 2732550, 4206806, 0, 0, 0⟩, ⟨11, 261, 3, 4206807, 4247947, 0, 0, 0⟩, ⟨11, 245, 2, 4247948, 6560000, 0, 0, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon true 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_2 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) := groupStats_278_84_42
private theorem hst_g9_1_22_11 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_42
private def ivs_g9_1_22 : List AQInterval := [⟨11, 264, 3, 2863621, 4246558, 0, 0, 0⟩, ⟨2, 263, 2, 4246559, 6560000, 189874455021, 189555141966, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438213, 69829334, 23899099, 13245747864)
  | 11 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon true 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_22_2.symm | inr hi => subst hi; exact hst_g9_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_2 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private def ivs_g9_1_23 : List AQInterval := [⟨2, 275, 3, 2994692, 4128038, 97829192936, 97337851444, 0⟩, ⟨2, 275, 3, 4128039, 4626086, 0, 0, 0⟩, ⟨2, 257, 2, 4626087, 6560000, 0, 0, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436364, 69315312, 23795856, 13102849748)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon true 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_23_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_2 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g9_1_24 : List AQInterval := [⟨2, 278, 3, 3125763, 4315959, 74161992936, 73673587656, 0⟩, ⟨2, 278, 3, 4315960, 4716315, 0, 0, 0⟩, ⟨2, 256, 2, 4716316, 6557657, 0, 0, 0⟩, ⟨2, 257, 2, 6557658, 6560000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon true 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_2 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private def ivs_g9_1_25 : List AQInterval := [⟨2, 280, 3, 3256834, 4666762, 18674019214, 18202930280, 0⟩, ⟨2, 281, 3, 4666763, 4791232, 0, 0, 0⟩, ⟨2, 257, 2, 4791233, 6560000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon true 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_2 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private def ivs_g9_1_26 : List AQInterval := [⟨2, 283, 3, 3387905, 4802217, 0, 0, 0⟩, ⟨2, 284, 3, 4802218, 4842742, 0, 0, 0⟩, ⟨2, 257, 2, 4842743, 6560000, 0, 0, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon true 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_2 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) := groupStats_273_84_42
private def ivs_g9_1_27 : List AQInterval := [⟨2, 287, 3, 3518976, 4830088, 0, 0, 0⟩, ⟨2, 258, 2, 4830089, 6560000, 0, 0, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428968, 67277714, 23382884, 12541482254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon true 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_2 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) := groupStats_272_84_42
private def ivs_g9_1_28 : List AQInterval := [⟨2, 283, 3, 3650047, 4333444, 0, 0, 0⟩, ⟨2, 254, 2, 4333445, 5684119, 159282495384, 158983001760, 0⟩, ⟨2, 267, 2, 5684120, 6560000, 56168890896, 55880408067, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427119, 66772937, 23279641, 12403678133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon true 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_29_0 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_46
private def ivs_g9_1_29 : List AQInterval := [⟨0, 295, 3, 3781118, 5280947, 0, 0, 0⟩, ⟨0, 261, 2, 5280948, 6560000, 0, 0, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_29 : checkProfileCanon true 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_30_0 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_46
private def ivs_g9_1_30 : List AQInterval := [⟨0, 299, 3, 3912189, 5298110, 0, 0, 0⟩, ⟨0, 262, 2, 5298111, 6560000, 0, 0, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_30 : checkProfileCanon true 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_31_0 : statsWU 274 91 46 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_46
private def ivs_g9_1_31 : List AQInterval := [⟨0, 294, 3, 4043260, 4946727, 0, 0, 0⟩, ⟨0, 265, 2, 4946728, 6560000, 133163988705, 132825383832, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_31 : checkProfileCanon true 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_32_0 : statsWU 273 91 46 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_46
private theorem hst_g9_1_32_8 : statsWU 185 71 35 = (200466, 21953580, 9159720, 2804698050) := groupStats_185_71_35
private def ivs_g9_1_32 : List AQInterval := [⟨0, 297, 3, 4174331, 4510390, 0, 0, 0⟩, ⟨8, 205, 2, 4510391, 6560000, 0, 0, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 0) || (((i == 8)))
private def pSt_g9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494017, 78282777, 29109168, 14642937373)
  | 8 => (200466, 21953580, 9159720, 2804698050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_32 : checkProfileCanon true 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_32_0.symm | inr hi => subst hi; exact hst_g9_1_32_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_33_8 : statsWU 184 71 35 = (199134, 21707160, 9096894, 2759110350) := groupStats_184_71_35
private def ivs_g9_1_33 : List AQInterval := [⟨8, 207, 2, 4305402, 6560000, 0, 0, 0⟩]
private def mask_g9_1_33 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199134, 21707160, 9096894, 2759110350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_33 : checkProfileCanon true 33 9 1 ivs_g9_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_33) (mask := mask_g9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_33_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_34_8 : statsWU 183 71 35 = (197802, 21462072, 9034068, 2714014158) := groupStats_183_71_35
private def ivs_g9_1_34 : List AQInterval := [⟨8, 210, 2, 4436473, 6560000, 0, 0, 0⟩]
private def mask_g9_1_34 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197802, 21462072, 9034068, 2714014158)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_34 : checkProfileCanon true 34 9 1 ivs_g9_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_34) (mask := mask_g9_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_34_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_35_7 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) := groupStats_188_74_37
private def ivs_g9_1_35 : List AQInterval := [⟨7, 211, 2, 4567544, 6560000, 0, 0, 0⟩]
private def mask_g9_1_35 (i : Nat) : Bool := (i == 7)
private def pSt_g9_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219488, 24518759, 10445174, 3187788479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_35 : checkProfileCanon true 35 9 1 ivs_g9_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_35) (mask := mask_g9_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_7.symm)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_35_7.symm)
    (by decide +kernel)

private theorem hst_g9_1_36_7 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) := groupStats_187_74_37
private def ivs_g9_1_36 : List AQInterval := [⟨7, 215, 2, 4698615, 6560000, 0, 0, 0⟩]
private def mask_g9_1_36 (i : Nat) : Bool := (i == 7)
private def pSt_g9_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218044, 24247287, 10374171, 3136751743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_36 : checkProfileCanon true 36 9 1 ivs_g9_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_36) (mask := mask_g9_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_7.symm)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_36_7.symm)
    (by decide +kernel)

private theorem hst_g9_1_37_34 : statsWU 218 71 35 = (244422, 30832692, 11232978, 4602264018) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 71 35 = (47286, 2346540, 1934730, 126192570)) (by decide +kernel : tailPlate 71 35 = (1332, 62826)) (by decide +kernel)
private def ivs_g9_1_37 : List AQInterval := [⟨34, 235, 2, 4829686, 6560000, 22060325541, 21869228400, 0⟩]
private def mask_g9_1_37 (i : Nat) : Bool := (i == 34)
private def pSt_g9_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 34 => (244422, 30832692, 11232978, 4602264018)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_37 : checkProfileCanon true 37 9 1 ivs_g9_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_37) (mask := mask_g9_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g9_1_34.symm)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g9_1_37_34.symm)
    (by decide +kernel)

private theorem hst_g9_1_38_21 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) := groupStats_236_82_41
private def ivs_g9_1_38 : List AQInterval := [⟨21, 256, 2, 4960757, 6139900, 64629330019, 64350518507, 0⟩, ⟨21, 256, 2, 6139901, 6560000, 0, 0, 0⟩]
private def mask_g9_1_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345744, 47626383, 18326098, 7717968783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_38 : checkProfileCanon true 38 9 1 ivs_g9_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_38) (mask := mask_g9_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_21.symm)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_1_39_21 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) := groupStats_235_82_41
private def ivs_g9_1_39 : List AQInterval := [⟨21, 260, 2, 5091828, 6436748, 57605321699, 57324601411, 0⟩, ⟨21, 258, 2, 6436749, 6560000, 0, 0, 0⟩]
private def mask_g9_1_39 (i : Nat) : Bool := (i == 21)
private def pSt_g9_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343980, 47210079, 18229953, 7619721039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_39 : checkProfileCanon true 39 9 1 ivs_g9_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_39) (mask := mask_g9_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_21.symm)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_39_21.symm)
    (by decide +kernel)

private theorem hst_g9_1_40_11 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_42
private def ivs_g9_1_40 : List AQInterval := [⟨11, 259, 2, 5222899, 6560000, 26857366505, 26600537677, 0⟩]
private def mask_g9_1_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_40 : checkProfileCanon true 40 9 1 ivs_g9_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_40) (mask := mask_g9_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_41_11 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_42
private def ivs_g9_1_41 : List AQInterval := [⟨11, 260, 2, 5353970, 6560000, 28497362469, 28238605809, 0⟩]
private def mask_g9_1_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_41 : checkProfileCanon true 41 9 1 ivs_g9_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_41) (mask := mask_g9_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_41_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_42_11 : statsWU 242 79 42 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_42
private def ivs_g9_1_42 : List AQInterval := [⟨11, 259, 2, 5485041, 6560000, 13545374588, 13294397143, 0⟩]
private def mask_g9_1_42 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_42 : checkProfileCanon true 42 9 1 ivs_g9_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_42) (mask := mask_g9_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_42_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_43_0 : statsWU 262 91 46 = (470235, 71909201, 27670357, 12934581185) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 91 46 = (98371, 6275205, 5172585, 433443165)) (by decide +kernel : tailPlate 91 46 = (2162, 130801)) (by decide +kernel)
private def ivs_g9_1_43 : List AQInterval := [⟨0, 275, 2, 5616112, 6560000, 116155957666, 115807140365, 0⟩]
private def mask_g9_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (470235, 71909201, 27670357, 12934581185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_43 : checkProfileCanon true 43 9 1 ivs_g9_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_43) (mask := mask_g9_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g9_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_44_2 : statsWU 256 84 42 = (397535, 58947969, 21627753, 10333345437) := groupStats_256_84_42
private def ivs_g9_1_44 : List AQInterval := [⟨2, 274, 2, 5747183, 6560000, 55263268460, 54965990890, 0⟩]
private def mask_g9_1_44 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397535, 58947969, 21627753, 10333345437)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_44 : checkProfileCanon true 44 9 1 ivs_g9_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_44) (mask := mask_g9_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_44_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_45_2 : statsWU 255 84 42 = (395686, 58474625, 21524510, 10212169373) := groupStats_255_84_42
private def ivs_g9_1_45 : List AQInterval := [⟨2, 273, 2, 5878254, 6560000, 51864872945, 51569797534, 0⟩]
private def mask_g9_1_45 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395686, 58474625, 21524510, 10212169373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_45 : checkProfileCanon true 45 9 1 ivs_g9_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_45) (mask := mask_g9_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_45_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_46_2 : statsWU 254 84 42 = (393837, 58003130, 21421267, 10091938148) := groupStats_254_84_42
private def ivs_g9_1_46 : List AQInterval := [⟨2, 274, 2, 6009325, 6560000, 30770477432, 30479800384, 0⟩]
private def mask_g9_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393837, 58003130, 21421267, 10091938148)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_46 : checkProfileCanon true 46 9 1 ivs_g9_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_46) (mask := mask_g9_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g9_1_8, hpr_g9_1_8⟩
  | 9 => exact ⟨ivs_g9_1_9, hpr_g9_1_9⟩
  | 10 => exact ⟨ivs_g9_1_10, hpr_g9_1_10⟩
  | 11 => exact ⟨ivs_g9_1_11, hpr_g9_1_11⟩
  | 12 => exact ⟨ivs_g9_1_12, hpr_g9_1_12⟩
  | 13 => exact ⟨ivs_g9_1_13, hpr_g9_1_13⟩
  | 14 => exact ⟨ivs_g9_1_14, hpr_g9_1_14⟩
  | 15 => exact ⟨ivs_g9_1_15, hpr_g9_1_15⟩
  | 16 => exact ⟨ivs_g9_1_16, hpr_g9_1_16⟩
  | 17 => exact ⟨ivs_g9_1_17, hpr_g9_1_17⟩
  | 18 => exact ⟨ivs_g9_1_18, hpr_g9_1_18⟩
  | 19 => exact ⟨ivs_g9_1_19, hpr_g9_1_19⟩
  | 20 => exact ⟨ivs_g9_1_20, hpr_g9_1_20⟩
  | 21 => exact ⟨ivs_g9_1_21, hpr_g9_1_21⟩
  | 22 => exact ⟨ivs_g9_1_22, hpr_g9_1_22⟩
  | 23 => exact ⟨ivs_g9_1_23, hpr_g9_1_23⟩
  | 24 => exact ⟨ivs_g9_1_24, hpr_g9_1_24⟩
  | 25 => exact ⟨ivs_g9_1_25, hpr_g9_1_25⟩
  | 26 => exact ⟨ivs_g9_1_26, hpr_g9_1_26⟩
  | 27 => exact ⟨ivs_g9_1_27, hpr_g9_1_27⟩
  | 28 => exact ⟨ivs_g9_1_28, hpr_g9_1_28⟩
  | 29 => exact ⟨ivs_g9_1_29, hpr_g9_1_29⟩
  | 30 => exact ⟨ivs_g9_1_30, hpr_g9_1_30⟩
  | 31 => exact ⟨ivs_g9_1_31, hpr_g9_1_31⟩
  | 32 => exact ⟨ivs_g9_1_32, hpr_g9_1_32⟩
  | 33 => exact ⟨ivs_g9_1_33, hpr_g9_1_33⟩
  | 34 => exact ⟨ivs_g9_1_34, hpr_g9_1_34⟩
  | 35 => exact ⟨ivs_g9_1_35, hpr_g9_1_35⟩
  | 36 => exact ⟨ivs_g9_1_36, hpr_g9_1_36⟩
  | 37 => exact ⟨ivs_g9_1_37, hpr_g9_1_37⟩
  | 38 => exact ⟨ivs_g9_1_38, hpr_g9_1_38⟩
  | 39 => exact ⟨ivs_g9_1_39, hpr_g9_1_39⟩
  | 40 => exact ⟨ivs_g9_1_40, hpr_g9_1_40⟩
  | 41 => exact ⟨ivs_g9_1_41, hpr_g9_1_41⟩
  | 42 => exact ⟨ivs_g9_1_42, hpr_g9_1_42⟩
  | 43 => exact ⟨ivs_g9_1_43, hpr_g9_1_43⟩
  | 44 => exact ⟨ivs_g9_1_44, hpr_g9_1_44⟩
  | 45 => exact ⟨ivs_g9_1_45, hpr_g9_1_45⟩
  | 46 => exact ⟨ivs_g9_1_46, hpr_g9_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
