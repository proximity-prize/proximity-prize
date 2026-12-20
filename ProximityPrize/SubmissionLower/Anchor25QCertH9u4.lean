import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g9_4_0 := baseRank_91_43
private abbrev pT_g9_4_0 := tailRank_91_43
private theorem hpT_g9_4_0 : buildWUTables 91 43 = (pB_g9_4_0, pT_g9_4_0) := rank_eq_91_43
private abbrev pB_g9_4_2 := baseRank_84_39
private abbrev pT_g9_4_2 := tailRank_84_39
private theorem hpT_g9_4_2 : buildWUTables 84 39 = (pB_g9_4_2, pT_g9_4_2) := rank_eq_84_39
private abbrev pB_g9_4_7 := baseRank_74_34
private abbrev pT_g9_4_7 := tailRank_74_34
private theorem hpT_g9_4_7 : buildWUTables 74 34 = (pB_g9_4_7, pT_g9_4_7) := rank_eq_74_34
private abbrev pB_g9_4_8 := baseRank_71_32
private abbrev pT_g9_4_8 := tailRank_71_32
private theorem hpT_g9_4_8 : buildWUTables 71 32 = (pB_g9_4_8, pT_g9_4_8) := rank_eq_71_32
private abbrev pB_g9_4_11 := baseRank_79_39
private abbrev pT_g9_4_11 := tailRank_79_39
private theorem hpT_g9_4_11 : buildWUTables 79 39 = (pB_g9_4_11, pT_g9_4_11) := rank_eq_79_39
private abbrev pB_g9_4_16 := baseRank_75_34
private abbrev pT_g9_4_16 := tailRank_75_34
private theorem hpT_g9_4_16 : buildWUTables 75 34 = (pB_g9_4_16, pT_g9_4_16) := rank_eq_75_34
private abbrev pB_g9_4_21 := baseRank_82_38
private abbrev pT_g9_4_21 := tailRank_82_38
private theorem hpT_g9_4_21 : buildWUTables 82 38 = (pB_g9_4_21, pT_g9_4_21) := rank_eq_82_38
private def pTbl_g9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_4_0, pT_g9_4_0)
  | 2 => (pB_g9_4_2, pT_g9_4_2)
  | 7 => (pB_g9_4_7, pT_g9_4_7)
  | 8 => (pB_g9_4_8, pT_g9_4_8)
  | 11 => (pB_g9_4_11, pT_g9_4_11)
  | 16 => (pB_g9_4_16, pT_g9_4_16)
  | 21 => (pB_g9_4_21, pT_g9_4_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_4_5_2 : statsWU 295 84 39 = (467360, 78465420, 25465520, 15758412740) := groupStats_295_84_39
private def ivs_g9_4_5 : List AQInterval := [⟨2, 244, 4, 635414, 1685882, 167387151688, 166712005151, 0⟩, ⟨2, 244, 4, 1685883, 2200774, 0, 0, 0⟩, ⟨2, 232, 2, 2200775, 5941190, 0, 0, 0⟩, ⟨2, 302, 3, 5941191, 6560000, 0, 0, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467360, 78465420, 25465520, 15758412740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_5 : checkProfileCanon true 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_5_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_6_2 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) := groupStats_294_84_39
private def ivs_g9_4_6 : List AQInterval := [⟨2, 249, 4, 766485, 2099976, 105390377556, 104733192093, 0⟩, ⟨2, 249, 4, 2099977, 2370063, 0, 0, 0⟩, ⟨2, 237, 2, 2370064, 4781327, 358351272945, 358018174065, 0⟩, ⟨2, 237, 2, 4781328, 6352548, 0, 0, 0⟩, ⟨2, 239, 2, 6352549, 6560000, 0, 0, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465520, 77922620, 25363020, 15598286740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_6 : checkProfileCanon true 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_6_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_7_2 : statsWU 293 84 39 = (463680, 77381660, 25260520, 15439244500) := groupStats_293_84_39
private def ivs_g9_4_7 : List AQInterval := [⟨2, 253, 4, 897556, 2274142, 75950377556, 75296844493, 0⟩, ⟨2, 253, 4, 2274143, 2483692, 0, 0, 0⟩, ⟨2, 240, 2, 2483693, 5025738, 343999268460, 343666169580, 0⟩, ⟨2, 240, 2, 5025739, 6536192, 0, 0, 0⟩, ⟨2, 241, 2, 6536193, 6560000, 0, 0, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463680, 77381660, 25260520, 15439244500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_7 : checkProfileCanon true 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_7_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_8_2 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) := groupStats_292_84_39
private def ivs_g9_4_8 : List AQInterval := [⟨2, 256, 4, 1028627, 2416825, 45271986238, 44625705968, 0⟩, ⟨2, 257, 4, 2416826, 2582025, 0, 0, 0⟩, ⟨2, 244, 2, 2582026, 5339719, 332981659497, 332646369177, 0⟩, ⟨2, 241, 2, 5339720, 6508123, 0, 0, 0⟩, ⟨2, 242, 2, 6508124, 6560000, 0, 0, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461840, 76842540, 25158020, 15281282340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_8 : checkProfileCanon true 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_8_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_9_2 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) := groupStats_291_84_39
private def ivs_g9_4_9 : List AQInterval := [⟨2, 259, 4, 1159698, 2554315, 14615994947, 13976975410, 0⟩, ⟨2, 260, 4, 2554316, 2628644, 0, 0, 0⟩, ⟨2, 245, 2, 2628645, 5328376, 336322455021, 335984973261, 0⟩, ⟨2, 242, 2, 5328377, 6481873, 0, 0, 0⟩, ⟨2, 243, 2, 6481874, 6560000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460000, 76305260, 25055520, 15124396580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_9 : checkProfileCanon true 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_9_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_10_2 : statsWU 290 84 39 = (458160, 75769820, 24953020, 14968583540) := groupStats_290_84_39
private def ivs_g9_4_10 : List AQInterval := [⟨2, 263, 4, 1290769, 2647365, 0, 0, 0⟩, ⟨2, 264, 4, 2647366, 2670765, 0, 0, 0⟩, ⟨2, 243, 2, 2670766, 5098484, 329653663977, 329320565097, 0⟩, ⟨2, 242, 2, 5098485, 6349608, 0, 0, 0⟩, ⟨2, 244, 2, 6349609, 6560000, 0, 0, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458160, 75769820, 24953020, 14968583540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_10 : checkProfileCanon true 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_10_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_11_2 : statsWU 289 84 39 = (456320, 75236220, 24850520, 14813839540) := groupStats_289_84_39
private def ivs_g9_4_11 : List AQInterval := [⟨2, 264, 4, 1421840, 2544412, 0, 0, 0⟩, ⟨2, 264, 3, 2544413, 4261969, 86488445748, 86019477588, 0⟩, ⟨2, 264, 3, 4261970, 4461808, 0, 0, 0⟩, ⟨2, 246, 2, 4461809, 6560000, 0, 0, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456320, 75236220, 24850520, 14813839540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_11 : checkProfileCanon true 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_11_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_12_2 : statsWU 288 84 39 = (454480, 74704460, 24748020, 14660160900) := groupStats_288_84_39
private def ivs_g9_4_12 : List AQInterval := [⟨2, 259, 4, 1552911, 2182984, 0, 0, 0⟩, ⟨2, 253, 3, 2182985, 3458467, 152738059091, 152266169011, 0⟩, ⟨2, 253, 3, 3458468, 3785310, 0, 0, 0⟩, ⟨2, 247, 2, 3785311, 6560000, 0, 0, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454480, 74704460, 24748020, 14660160900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_12 : checkProfileCanon true 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_12_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_13_0 : statsWU 292 91 43 = (533610, 89657260, 31460990, 17884197870) := groupStats_292_91_43
private def ivs_g9_4_13 : List AQInterval := [⟨0, 269, 4, 1683982, 2078585, 72087722834, 71333544316, 0⟩, ⟨0, 272, 4, 2078586, 2962798, 0, 0, 0⟩, ⟨0, 274, 3, 2962799, 4755369, 74033886416, 73503208576, 0⟩, ⟨0, 272, 3, 4755370, 4783780, 0, 0, 0⟩, ⟨0, 253, 2, 4783781, 6560000, 0, 0, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533610, 89657260, 31460990, 17884197870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_13 : checkProfileCanon true 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_13_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_14_0 : statsWU 291 91 43 = (531454, 89027708, 31330728, 17700368686) := groupStats_291_91_43
private def ivs_g9_4_14 : List AQInterval := [⟨0, 276, 4, 1815053, 2989550, 0, 0, 0⟩, ⟨0, 275, 3, 2989551, 4767079, 77118678760, 76584578780, 0⟩, ⟨0, 274, 3, 4767080, 4862400, 0, 0, 0⟩, ⟨0, 254, 2, 4862401, 6560000, 0, 0, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531454, 89027708, 31330728, 17700368686)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_14 : checkProfileCanon true 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_15_0 : statsWU 290 91 43 = (529298, 88400312, 31200466, 17517796450) := groupStats_290_91_43
private def ivs_g9_4_15 : List AQInterval := [⟨0, 273, 4, 1946124, 2504723, 0, 0, 0⟩, ⟨0, 254, 3, 2504724, 3223399, 197173124901, 196642448649, 0⟩, ⟨0, 248, 2, 3223400, 5162170, 344943173169, 344572126647, 0⟩, ⟨0, 263, 2, 5162171, 6560000, 0, 0, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529298, 88400312, 31200466, 17517796450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_15 : checkProfileCanon true 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_16_0 : statsWU 289 91 43 = (527142, 87775072, 31070204, 17336476850) := groupStats_289_91_43
private theorem hst_g9_4_16_11 : statsWU 268 79 39 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_39
private def ivs_g9_4_16 : List AQInterval := [⟨0, 276, 4, 2077195, 2336741, 222132716, 0, 0⟩, ⟨11, 249, 3, 2336742, 3715613, 43678998575, 43272762370, 0⟩, ⟨11, 249, 3, 3715614, 3972737, 0, 0, 0⟩, ⟨11, 241, 2, 3972738, 6560000, 0, 0, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527142, 87775072, 31070204, 17336476850)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_16 : checkProfileCanon true 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_16_0.symm | inr hi => subst hi; exact hst_g9_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_17_0 : statsWU 288 91 43 = (524986, 87151988, 30939942, 17156405574) := groupStats_288_91_43
private theorem hst_g9_4_17_11 : statsWU 267 79 39 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_39
private def ivs_g9_4_17 : List AQInterval := [⟨0, 278, 4, 2208266, 2334605, 0, 0, 0⟩, ⟨11, 250, 3, 2334606, 3684679, 44670992608, 44262190592, 0⟩, ⟨11, 247, 2, 3684680, 6354385, 99393358437, 99118928217, 0⟩, ⟨11, 266, 2, 6354386, 6560000, 0, 0, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 0) || (((i == 11)))
private def pSt_g9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524986, 87151988, 30939942, 17156405574)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_17 : checkProfileCanon true 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_17_0.symm | inr hi => subst hi; exact hst_g9_4_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_18_11 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_39
private def ivs_g9_4_18 : List AQInterval := [⟨11, 253, 3, 2339337, 3693751, 47702974801, 47286501554, 0⟩, ⟨11, 252, 3, 3693752, 4027892, 0, 0, 0⟩, ⟨11, 246, 2, 4027893, 6560000, 0, 0, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_18 : checkProfileCanon true 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_19_11 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_39
private def ivs_g9_4_19 : List AQInterval := [⟨11, 253, 3, 2470408, 3521958, 47440974801, 47024553561, 0⟩, ⟨11, 255, 3, 3521959, 4121449, 0, 0, 0⟩, ⟨11, 244, 2, 4121450, 6560000, 0, 0, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_19 : checkProfileCanon true 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_20_11 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_39
private def ivs_g9_4_20 : List AQInterval := [⟨11, 256, 3, 2601479, 3718876, 34320974801, 33907157881, 0⟩, ⟨11, 258, 3, 3718877, 4196783, 0, 0, 0⟩, ⟨11, 244, 2, 4196784, 6560000, 0, 0, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_20 : checkProfileCanon true 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_21_2 : statsWU 279 84 39 = (437920, 70001420, 23825520, 13324387140) := groupStats_279_84_39
private def ivs_g9_4_21 : List AQInterval := [⟨2, 269, 3, 2732550, 3960614, 96475612618, 95992252811, 0⟩, ⟨2, 269, 3, 3960615, 4339957, 0, 0, 0⟩, ⟨2, 257, 2, 4339958, 6560000, 0, 0, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437920, 70001420, 23825520, 13324387140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_21 : checkProfileCanon true 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_21_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_22_2 : statsWU 278 84 39 = (436080, 69488060, 23723020, 13181159700) := groupStats_278_84_39
private def ivs_g9_4_22 : List AQInterval := [⟨2, 271, 3, 2863621, 3868128, 100085199478, 99596175275, 0⟩, ⟨2, 273, 3, 3868129, 4494564, 0, 0, 0⟩, ⟨2, 257, 2, 4494565, 6560000, 0, 0, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436080, 69488060, 23723020, 13181159700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_22 : checkProfileCanon true 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_22_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_23_2 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) := groupStats_277_84_39
private def ivs_g9_4_23 : List AQInterval := [⟨2, 274, 3, 2994692, 4070355, 76533199478, 76047097195, 0⟩, ⟨2, 276, 3, 4070356, 4584884, 0, 0, 0⟩, ⟨2, 256, 2, 4584885, 6559863, 0, 0, 0⟩, ⟨2, 257, 2, 6559864, 6560000, 0, 0, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434240, 68976540, 23620520, 13038957140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_23 : checkProfileCanon true 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_23_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_24_2 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) := groupStats_276_84_39
private def ivs_g9_4_24 : List AQInterval := [⟨2, 276, 3, 3125763, 4521293, 0, 0, 0⟩, ⟨2, 279, 3, 4521294, 4659350, 0, 0, 0⟩, ⟨2, 257, 2, 4659351, 6560000, 0, 0, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432400, 68466860, 23518020, 12897775780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_24 : checkProfileCanon true 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_24_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_25_2 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) := groupStats_275_84_39
private def ivs_g9_4_25 : List AQInterval := [⟨2, 282, 3, 3256834, 4682786, 4347606039, 3873063999, 0⟩, ⟨2, 257, 2, 4682787, 6560000, 0, 0, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430560, 67959020, 23415520, 12757611940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_25 : checkProfileCanon true 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_26_2 : statsWU 274 84 39 = (428720, 67453020, 23313020, 12618461940) := groupStats_274_84_39
private def ivs_g9_4_26 : List AQInterval := [⟨2, 285, 3, 3387905, 4670205, 0, 0, 0⟩, ⟨2, 258, 2, 4670206, 6560000, 0, 0, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428720, 67453020, 23313020, 12618461940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_26 : checkProfileCanon true 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_27_2 : statsWU 273 84 39 = (426880, 66948860, 23210520, 12480322100) := groupStats_273_84_39
private theorem hst_g9_4_27_11 : statsWU 257 79 39 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_39
private def ivs_g9_4_27 : List AQInterval := [⟨2, 280, 3, 3518976, 4149716, 0, 0, 0⟩, ⟨11, 246, 2, 4149717, 6008283, 70905378633, 70644621093, 0⟩, ⟨2, 268, 2, 6008284, 6560000, 0, 0, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426880, 66948860, 23210520, 12480322100)
  | 11 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_27 : checkProfileCanon true 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_27_2.symm | inr hi => subst hi; exact hst_g9_4_27_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_28_0 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) := groupStats_277_91_43
private def ivs_g9_4_28 : List AQInterval := [⟨0, 292, 3, 3650047, 5156743, 0, 0, 0⟩, ⟨0, 293, 3, 5156744, 5197370, 0, 0, 0⟩, ⟨0, 261, 2, 5197371, 6560000, 0, 0, 0⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501270, 80440360, 29507060, 15256777690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_28 : checkProfileCanon true 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_28_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_29_0 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) := groupStats_276_91_43
private def ivs_g9_4_29 : List AQInterval := [⟨0, 296, 3, 3781118, 5217269, 0, 0, 0⟩, ⟨0, 297, 3, 5217270, 5247918, 0, 0, 0⟩, ⟨0, 261, 2, 5247919, 6560000, 0, 0, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499114, 79843148, 29376798, 15091349966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_29 : checkProfileCanon true 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_29_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_30_0 : statsWU 275 91 43 = (496958, 79248092, 29246536, 14927114510) := groupStats_275_91_43
private def ivs_g9_4_30 : List AQInterval := [⟨0, 296, 3, 3912189, 5028180, 0, 0, 0⟩, ⟨0, 262, 2, 5028181, 6560000, 0, 0, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496958, 79248092, 29246536, 14927114510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_30 : checkProfileCanon true 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_30_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_31_0 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) := groupStats_274_91_43
private theorem hst_g9_4_31_11 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_39
private def ivs_g9_4_31 : List AQInterval := [⟨0, 293, 3, 4043260, 4474106, 0, 0, 0⟩, ⟨11, 250, 2, 4474107, 6031634, 77917362469, 77648795939, 0⟩, ⟨11, 252, 2, 6031635, 6560000, 0, 0, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | 11 => (351780, 51223760, 18020320, 8855528500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_31 : checkProfileCanon true 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_31_0.symm | inr hi => subst hi; exact hst_g9_4_31_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_32_8 : statsWU 185 71 32 = (198660, 21754480, 9034828, 2779338100) := groupStats_185_71_32
private def ivs_g9_4_32 : List AQInterval := [⟨8, 209, 2, 4174331, 6560000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198660, 21754480, 9034828, 2779338100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_32 : checkProfileCanon true 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_32_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_33_8 : statsWU 184 71 32 = (197340, 21510280, 8972832, 2734161100) := groupStats_184_71_32
private def ivs_g9_4_33 : List AQInterval := [⟨8, 209, 2, 4305402, 5865647, 0, 0, 0⟩, ⟨8, 171, 1, 5865648, 6560000, 72870235166, 72795755584, 0⟩]
private def mask_g9_4_33 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197340, 21510280, 8972832, 2734161100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_33 : checkProfileCanon true 33 9 4 ivs_g9_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_33) (mask := mask_g9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_33_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_34_7 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) := groupStats_189_74_34
private def ivs_g9_4_34 : List AQInterval := [⟨7, 211, 2, 4436473, 6556900, 0, 0, 0⟩, ⟨7, 212, 2, 6556901, 6560000, 0, 0, 0⟩]
private def mask_g9_4_34 (i : Nat) : Bool := (i == 7)
private def pSt_g9_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219555, 24636080, 10416280, 3219101060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_34 : checkProfileCanon true 34 9 4 ivs_g9_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_34) (mask := mask_g9_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_7.symm)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_34_7.symm)
    (by decide +kernel)

private theorem hst_g9_4_35_7 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) := groupStats_188_74_34
private def ivs_g9_4_35 : List AQInterval := [⟨7, 215, 2, 4567544, 6559258, 0, 0, 0⟩, ⟨7, 216, 2, 6559259, 6560000, 0, 0, 0⟩]
private def mask_g9_4_35 (i : Nat) : Bool := (i == 7)
private def pSt_g9_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218120, 24364865, 10345930, 3167841425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_35 : checkProfileCanon true 35 9 4 ivs_g9_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_35) (mask := mask_g9_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_7.symm)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_35_7.symm)
    (by decide +kernel)

private theorem hst_g9_4_36_16 : statsWU 231 75 34 = (285915, 38201135, 13827730, 6040854505) := groupStats_231_75_34
private def ivs_g9_4_36 : List AQInterval := [⟨16, 245, 2, 4698615, 6560000, 47545048393, 47320161788, 0⟩]
private def mask_g9_4_36 (i : Nat) : Bool := (i == 16)
private def pSt_g9_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285915, 38201135, 13827730, 6040854505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_36 : checkProfileCanon true 36 9 4 ivs_g9_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_36) (mask := mask_g9_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_16.symm)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_36_16.symm)
    (by decide +kernel)

private theorem hst_g9_4_37_21 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) := groupStats_237_82_38
private def ivs_g9_4_37 : List AQInterval := [⟨21, 253, 2, 4829686, 5864650, 66227334199, 65949864944, 0⟩, ⟨21, 254, 2, 5864651, 6460375, 0, 0, 0⟩, ⟨21, 256, 2, 6460376, 6560000, 0, 0, 0⟩]
private def mask_g9_4_37 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345735, 47798010, 18279430, 7777061370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_37 : checkProfileCanon true 37 9 4 ivs_g9_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_37) (mask := mask_g9_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_37_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_38_21 : statsWU 236 82 38 = (343980, 47382075, 18184010, 7678484775) := groupStats_236_82_38
private def ivs_g9_4_38 : List AQInterval := [⟨21, 258, 2, 4960757, 6223563, 60899321699, 60617947552, 0⟩, ⟨21, 258, 2, 6223564, 6560000, 0, 0, 0⟩]
private def mask_g9_4_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343980, 47382075, 18184010, 7678484775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_38 : checkProfileCanon true 38 9 4 ivs_g9_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_38) (mask := mask_g9_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_39_21 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) := groupStats_235_82_38
private def ivs_g9_4_39 : List AQInterval := [⟨21, 258, 2, 5091828, 6560000, 19279346810, 19016203300, 0⟩]
private def mask_g9_4_39 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (342225, 46967895, 18088590, 7580738295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_39 : checkProfileCanon true 39 9 4 ivs_g9_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_39) (mask := mask_g9_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_39_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_40_11 : statsWU 244 79 39 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_39
private def ivs_g9_4_40 : List AQInterval := [⟨11, 259, 2, 5222899, 6560000, 26857366505, 26600537677, 0⟩]
private def mask_g9_4_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_40 : checkProfileCanon true 40 9 4 ivs_g9_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_40) (mask := mask_g9_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_41_11 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_39
private def ivs_g9_4_41 : List AQInterval := [⟨11, 260, 2, 5353970, 6560000, 28497362469, 28238605809, 0⟩]
private def mask_g9_4_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_41 : checkProfileCanon true 41 9 4 ivs_g9_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_41) (mask := mask_g9_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_41_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_42_0 : statsWU 263 91 43 = (471086, 72275588, 27683392, 13047716374) := groupStats_263_91_43
private def ivs_g9_4_42 : List AQInterval := [⟨0, 278, 2, 5485041, 6560000, 148773531950, 148410458776, 0⟩]
private def mask_g9_4_42 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (471086, 72275588, 27683392, 13047716374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_42 : checkProfileCanon true 42 9 4 ivs_g9_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_42) (mask := mask_g9_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_42_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_43_2 : statsWU 257 84 39 = (397440, 59132540, 21570520, 10404463540) := groupStats_257_84_39
private def ivs_g9_4_43 : List AQInterval := [⟨2, 273, 2, 5616112, 6560000, 64514463977, 64214258929, 0⟩]
private def mask_g9_4_43 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397440, 59132540, 21570520, 10404463540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_43 : checkProfileCanon true 43 9 4 ivs_g9_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_43) (mask := mask_g9_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_43_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_44_2 : statsWU 256 84 39 = (395600, 58659660, 21468020, 10282933380) := groupStats_256_84_39
private def ivs_g9_4_44 : List AQInterval := [⟨2, 273, 2, 5747183, 6560000, 40335272945, 40041627925, 0⟩]
private def mask_g9_4_44 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395600, 58659660, 21468020, 10282933380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_44 : checkProfileCanon true 44 9 4 ivs_g9_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_44) (mask := mask_g9_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_44_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_45_2 : statsWU 255 84 39 = (393760, 58188620, 21365520, 10162347140) := groupStats_255_84_39
private def ivs_g9_4_45 : List AQInterval := [⟨2, 273, 2, 5878254, 6560000, 40287272945, 39993633880, 0⟩]
private def mask_g9_4_45 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393760, 58188620, 21365520, 10162347140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_45 : checkProfileCanon true 45 9 4 ivs_g9_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_45) (mask := mask_g9_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_45_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_46_2 : statsWU 254 84 39 = (391920, 57719420, 21263020, 10042701140) := groupStats_254_84_39
private def ivs_g9_4_46 : List AQInterval := [⟨2, 274, 2, 6009325, 6560000, 19365677432, 19076415292, 0⟩]
private def mask_g9_4_46 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391920, 57719420, 21263020, 10042701140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_46 : checkProfileCanon true 46 9 4 ivs_g9_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_46) (mask := mask_g9_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_46_2.symm)
    (by decide +kernel)

theorem groupHi_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g9_4_5, hpr_g9_4_5⟩
  | 6 => exact ⟨ivs_g9_4_6, hpr_g9_4_6⟩
  | 7 => exact ⟨ivs_g9_4_7, hpr_g9_4_7⟩
  | 8 => exact ⟨ivs_g9_4_8, hpr_g9_4_8⟩
  | 9 => exact ⟨ivs_g9_4_9, hpr_g9_4_9⟩
  | 10 => exact ⟨ivs_g9_4_10, hpr_g9_4_10⟩
  | 11 => exact ⟨ivs_g9_4_11, hpr_g9_4_11⟩
  | 12 => exact ⟨ivs_g9_4_12, hpr_g9_4_12⟩
  | 13 => exact ⟨ivs_g9_4_13, hpr_g9_4_13⟩
  | 14 => exact ⟨ivs_g9_4_14, hpr_g9_4_14⟩
  | 15 => exact ⟨ivs_g9_4_15, hpr_g9_4_15⟩
  | 16 => exact ⟨ivs_g9_4_16, hpr_g9_4_16⟩
  | 17 => exact ⟨ivs_g9_4_17, hpr_g9_4_17⟩
  | 18 => exact ⟨ivs_g9_4_18, hpr_g9_4_18⟩
  | 19 => exact ⟨ivs_g9_4_19, hpr_g9_4_19⟩
  | 20 => exact ⟨ivs_g9_4_20, hpr_g9_4_20⟩
  | 21 => exact ⟨ivs_g9_4_21, hpr_g9_4_21⟩
  | 22 => exact ⟨ivs_g9_4_22, hpr_g9_4_22⟩
  | 23 => exact ⟨ivs_g9_4_23, hpr_g9_4_23⟩
  | 24 => exact ⟨ivs_g9_4_24, hpr_g9_4_24⟩
  | 25 => exact ⟨ivs_g9_4_25, hpr_g9_4_25⟩
  | 26 => exact ⟨ivs_g9_4_26, hpr_g9_4_26⟩
  | 27 => exact ⟨ivs_g9_4_27, hpr_g9_4_27⟩
  | 28 => exact ⟨ivs_g9_4_28, hpr_g9_4_28⟩
  | 29 => exact ⟨ivs_g9_4_29, hpr_g9_4_29⟩
  | 30 => exact ⟨ivs_g9_4_30, hpr_g9_4_30⟩
  | 31 => exact ⟨ivs_g9_4_31, hpr_g9_4_31⟩
  | 32 => exact ⟨ivs_g9_4_32, hpr_g9_4_32⟩
  | 33 => exact ⟨ivs_g9_4_33, hpr_g9_4_33⟩
  | 34 => exact ⟨ivs_g9_4_34, hpr_g9_4_34⟩
  | 35 => exact ⟨ivs_g9_4_35, hpr_g9_4_35⟩
  | 36 => exact ⟨ivs_g9_4_36, hpr_g9_4_36⟩
  | 37 => exact ⟨ivs_g9_4_37, hpr_g9_4_37⟩
  | 38 => exact ⟨ivs_g9_4_38, hpr_g9_4_38⟩
  | 39 => exact ⟨ivs_g9_4_39, hpr_g9_4_39⟩
  | 40 => exact ⟨ivs_g9_4_40, hpr_g9_4_40⟩
  | 41 => exact ⟨ivs_g9_4_41, hpr_g9_4_41⟩
  | 42 => exact ⟨ivs_g9_4_42, hpr_g9_4_42⟩
  | 43 => exact ⟨ivs_g9_4_43, hpr_g9_4_43⟩
  | 44 => exact ⟨ivs_g9_4_44, hpr_g9_4_44⟩
  | 45 => exact ⟨ivs_g9_4_45, hpr_g9_4_45⟩
  | 46 => exact ⟨ivs_g9_4_46, hpr_g9_4_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
