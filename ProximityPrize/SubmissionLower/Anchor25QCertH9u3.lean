import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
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

private abbrev pB_g9_3_0 := baseRank_91_44
private abbrev pT_g9_3_0 := tailRank_91_44
private theorem hpT_g9_3_0 : buildWUTables 91 44 = (pB_g9_3_0, pT_g9_3_0) := rank_eq_91_44
private abbrev pB_g9_3_2 := baseRank_84_40
private abbrev pT_g9_3_2 := tailRank_84_40
private theorem hpT_g9_3_2 : buildWUTables 84 40 = (pB_g9_3_2, pT_g9_3_2) := rank_eq_84_40
private abbrev pB_g9_3_7 := baseRank_74_35
private abbrev pT_g9_3_7 := tailRank_74_35
private theorem hpT_g9_3_7 : buildWUTables 74 35 = (pB_g9_3_7, pT_g9_3_7) := rank_eq_74_35
private abbrev pB_g9_3_8 := baseRank_71_33
private abbrev pT_g9_3_8 := tailRank_71_33
private theorem hpT_g9_3_8 : buildWUTables 71 33 = (pB_g9_3_8, pT_g9_3_8) := rank_eq_71_33
private abbrev pB_g9_3_11 := baseRank_79_40
private abbrev pT_g9_3_11 := tailRank_79_40
private theorem hpT_g9_3_11 : buildWUTables 79 40 = (pB_g9_3_11, pT_g9_3_11) := rank_eq_79_40
private abbrev pB_g9_3_16 := baseRank_75_35
private abbrev pT_g9_3_16 := tailRank_75_35
private theorem hpT_g9_3_16 : buildWUTables 75 35 = (pB_g9_3_16, pT_g9_3_16) := rank_eq_75_35
private abbrev pB_g9_3_21 := baseRank_82_39
private abbrev pT_g9_3_21 := tailRank_82_39
private theorem hpT_g9_3_21 : buildWUTables 82 39 = (pB_g9_3_21, pT_g9_3_21) := rank_eq_82_39
private def pTbl_g9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_3_0, pT_g9_3_0)
  | 2 => (pB_g9_3_2, pT_g9_3_2)
  | 7 => (pB_g9_3_7, pT_g9_3_7)
  | 8 => (pB_g9_3_8, pT_g9_3_8)
  | 11 => (pB_g9_3_11, pT_g9_3_11)
  | 16 => (pB_g9_3_16, pT_g9_3_16)
  | 21 => (pB_g9_3_21, pT_g9_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_3_6_2 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) := groupStats_294_84_40
private def ivs_g9_3_6 : List AQInterval := [⟨2, 246, 4, 766485, 2019760, 115905603682, 115257485699, 0⟩, ⟨2, 247, 4, 2019761, 2318282, 0, 0, 0⟩, ⟨2, 233, 2, 2318283, 4464510, 352242490896, 351917276436, 0⟩, ⟨2, 233, 2, 4464511, 5951273, 0, 0, 0⟩, ⟨2, 303, 3, 5951274, 6560000, 0, 0, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (466785, 78135135, 25466740, 15640737195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_6 : checkProfileCanon true 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_7_2 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) := groupStats_293_84_40
private def ivs_g9_3_7 : List AQInterval := [⟨2, 251, 4, 897556, 2230773, 87655994947, 87007913885, 0⟩, ⟨2, 252, 4, 2230774, 2483284, 0, 0, 0⟩, ⟨2, 238, 2, 2483285, 4884979, 344581677432, 344252068182, 0⟩, ⟨2, 238, 2, 4884980, 6367573, 0, 0, 0⟩, ⟨2, 240, 2, 6367574, 6560000, 0, 0, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464940, 77592705, 25363830, 15481262775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_7 : checkProfileCanon true 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_8_2 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) := groupStats_292_84_40
private def ivs_g9_3_8 : List AQInterval := [⟨2, 255, 4, 1028627, 2404373, 58135994947, 57491576210, 0⟩, ⟨2, 255, 4, 2404374, 2556583, 0, 0, 0⟩, ⟨2, 243, 2, 2556584, 5174840, 361426455021, 361085858796, 0⟩, ⟨2, 240, 2, 5174841, 6446616, 0, 0, 0⟩, ⟨2, 242, 2, 6446617, 6560000, 0, 0, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463095, 77052120, 25260920, 15322871370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_8 : checkProfileCanon true 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_8_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_9_2 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) := groupStats_291_84_40
private def ivs_g9_3_9 : List AQInterval := [⟨2, 258, 4, 1159698, 2544531, 27345603682, 26708472674, 0⟩, ⟨2, 259, 4, 2544532, 2653757, 0, 0, 0⟩, ⟨2, 245, 2, 2653758, 5342293, 343714455021, 343376056191, 0⟩, ⟨2, 242, 2, 5342294, 6526961, 0, 0, 0⟩, ⟨2, 243, 2, 6526962, 6560000, 0, 0, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461250, 76513380, 25158010, 15165559290)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_9 : checkProfileCanon true 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_9_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_10_2 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) := groupStats_290_84_40
private def ivs_g9_3_10 : List AQInterval := [⟨2, 261, 4, 1290769, 2666112, 0, 0, 0⟩, ⟨2, 262, 4, 2666113, 2697652, 0, 0, 0⟩, ⟨2, 244, 2, 2697653, 5185777, 340325659497, 339989458062, 0⟩, ⟨2, 243, 2, 5185778, 6502157, 0, 0, 0⟩, ⟨2, 244, 2, 6502158, 6560000, 0, 0, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459405, 75976485, 25055100, 15009322845)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_10 : checkProfileCanon true 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_10_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_11_2 : statsWU 289 84 40 = (457560, 75441435, 24952190, 14854158345) := groupStats_289_84_40
private def ivs_g9_3_11 : List AQInterval := [⟨2, 266, 4, 1421840, 2727809, 0, 0, 0⟩, ⟨2, 241, 2, 2727810, 4866253, 330223272945, 329893663695, 0⟩, ⟨2, 242, 2, 4866254, 6259848, 0, 0, 0⟩, ⟨2, 245, 2, 6259849, 6560000, 0, 0, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457560, 75441435, 24952190, 14854158345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_11 : checkProfileCanon true 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_11_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_12_2 : statsWU 288 84 40 = (455715, 74908230, 24849280, 14700062100) := groupStats_288_84_40
private def ivs_g9_3_12 : List AQInterval := [⟨2, 264, 4, 1552911, 2545236, 0, 0, 0⟩, ⟨2, 263, 3, 2545237, 4191382, 94475652414, 94008339744, 0⟩, ⟨2, 263, 3, 4191383, 4404025, 0, 0, 0⟩, ⟨2, 246, 2, 4404026, 6560000, 0, 0, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455715, 74908230, 24849280, 14700062100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_12 : checkProfileCanon true 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_12_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_13_2 : statsWU 287 84 40 = (453870, 74376870, 24746370, 14547030420) := groupStats_287_84_40
private theorem hst_g9_3_13_11 : statsWU 271 79 40 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_40
private def ivs_g9_3_13 : List AQInterval := [⟨2, 263, 4, 1683982, 2174556, 0, 0, 0⟩, ⟨11, 244, 3, 2174557, 3661254, 38319028600, 37925776280, 0⟩, ⟨2, 248, 2, 3661255, 6560000, 0, 0, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (453870, 74376870, 24746370, 14547030420)
  | 11 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_13 : checkProfileCanon true 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_13_2.symm | inr hi => subst hi; exact hst_g9_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_14_0 : statsWU 291 91 44 = (532440, 89193600, 31418970, 17733272760) := groupStats_291_91_44
private def ivs_g9_3_14 : List AQInterval := [⟨0, 275, 4, 1815053, 2986914, 11876542633, 11137694270, 0⟩, ⟨0, 275, 4, 2986915, 3030349, 0, 0, 0⟩, ⟨0, 276, 3, 3030350, 4816358, 88286671120, 87748152530, 0⟩, ⟨0, 275, 3, 4816359, 4934980, 0, 0, 0⟩, ⟨0, 312, 3, 4934981, 6558835, 0, 0, 0⟩, ⟨0, 313, 3, 6558836, 6560000, 0, 0, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532440, 89193600, 31418970, 17733272760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_14 : checkProfileCanon true 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_15_0 : statsWU 290 91 44 = (530280, 88565040, 31288350, 17550361800) := groupStats_290_91_44
private def ivs_g9_3_15 : List AQInterval := [⟨0, 275, 4, 1946124, 2890128, 0, 0, 0⟩, ⟨0, 271, 3, 2890129, 4478939, 109585886416, 109050797906, 0⟩, ⟨0, 272, 3, 4478940, 4739727, 0, 0, 0⟩, ⟨0, 252, 2, 4739728, 6560000, 0, 0, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530280, 88565040, 31288350, 17550361800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_15 : checkProfileCanon true 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_16_0 : statsWU 289 91 44 = (528120, 87938640, 31157730, 17368705800) := groupStats_289_91_44
private theorem hst_g9_3_16_11 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_40
private def ivs_g9_3_16 : List AQInterval := [⟨0, 275, 4, 2077195, 2408100, 0, 0, 0⟩, ⟨11, 251, 3, 2408101, 3792012, 45886986656, 45475580320, 0⟩, ⟨11, 251, 3, 3792013, 4078336, 0, 0, 0⟩, ⟨11, 241, 2, 4078337, 6560000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528120, 87938640, 31157730, 17368705800)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_16 : checkProfileCanon true 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_16_0.symm | inr hi => subst hi; exact hst_g9_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_17_0 : statsWU 288 91 44 = (525960, 87314400, 31027110, 17188300440) := groupStats_288_91_44
private theorem hst_g9_3_17_11 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_40
private def ivs_g9_3_17 : List AQInterval := [⟨0, 279, 4, 2208266, 2370943, 0, 0, 0⟩, ⟨11, 248, 3, 2370944, 3724088, 26245022573, 25851774223, 0⟩, ⟨11, 248, 2, 3724089, 6414226, 101179354410, 100902970950, 0⟩, ⟨11, 250, 2, 6414227, 6560000, 0, 0, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 0) || (((i == 11)))
private def pSt_g9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525960, 87314400, 31027110, 17188300440)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_17 : checkProfileCanon true 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_17_0.symm | inr hi => subst hi; exact hst_g9_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_18_11 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_40
private def ivs_g9_3_18 : List AQInterval := [⟨11, 253, 3, 2339337, 3693751, 47702974801, 47286501554, 0⟩, ⟨11, 252, 3, 3693752, 4027892, 0, 0, 0⟩, ⟨11, 246, 2, 4027893, 6560000, 0, 0, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_18 : checkProfileCanon true 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_19_11 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_40
private def ivs_g9_3_19 : List AQInterval := [⟨11, 253, 3, 2470408, 3521958, 47440974801, 47024553561, 0⟩, ⟨11, 255, 3, 3521959, 4121449, 0, 0, 0⟩, ⟨11, 244, 2, 4121450, 6560000, 0, 0, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_19 : checkProfileCanon true 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_20_11 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_40
private def ivs_g9_3_20 : List AQInterval := [⟨11, 256, 3, 2601479, 3718876, 34320974801, 33907157881, 0⟩, ⟨11, 258, 3, 3718877, 4196783, 0, 0, 0⟩, ⟨11, 244, 2, 4196784, 6560000, 0, 0, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_20 : checkProfileCanon true 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_21_11 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_40
private def ivs_g9_3_21 : List AQInterval := [⟨11, 260, 3, 2732550, 4206806, 0, 0, 0⟩, ⟨11, 261, 3, 4206807, 4247947, 0, 0, 0⟩, ⟨11, 245, 2, 4247948, 6560000, 0, 0, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_21 : checkProfileCanon true 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_22_2 : statsWU 278 84 40 = (437265, 69677655, 23820180, 13217041875) := groupStats_278_84_40
private def ivs_g9_3_22 : List AQInterval := [⟨2, 271, 3, 2863621, 3894124, 110805199478, 110314845325, 0⟩, ⟨2, 272, 3, 3894125, 4489007, 0, 0, 0⟩, ⟨2, 258, 2, 4489008, 6560000, 0, 0, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437265, 69677655, 23820180, 13217041875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_22 : checkProfileCanon true 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_22_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_23_2 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) := groupStats_277_84_40
private def ivs_g9_3_23 : List AQInterval := [⟨2, 275, 3, 2994692, 4108247, 89253192936, 88762915404, 0⟩, ⟨2, 275, 3, 4108248, 4589738, 0, 0, 0⟩, ⟨2, 256, 2, 4589739, 6560000, 0, 0, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435420, 69164745, 23717270, 13074452895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_23 : checkProfileCanon true 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_23_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_24_2 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) := groupStats_276_84_40
private def ivs_g9_3_24 : List AQInterval := [⟨2, 278, 3, 3125763, 4291216, 65637192936, 65149845264, 0⟩, ⟨2, 278, 3, 4291217, 4673443, 0, 0, 0⟩, ⟨2, 257, 2, 4673444, 6560000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433575, 68653680, 23614360, 12932887890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_24 : checkProfileCanon true 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_24_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_25_2 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) := groupStats_275_84_40
private def ivs_g9_3_25 : List AQInterval := [⟨2, 281, 3, 3256834, 4679522, 12603612618, 12130658181, 0⟩, ⟨2, 281, 3, 4679523, 4737856, 0, 0, 0⟩, ⟨2, 257, 2, 4737857, 6560000, 0, 0, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431730, 68144460, 23511450, 12792343170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_25 : checkProfileCanon true 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_26_2 : statsWU 274 84 40 = (429885, 67637085, 23408540, 12652815045) := groupStats_274_84_40
private def ivs_g9_3_26 : List AQInterval := [⟨2, 284, 3, 3387905, 4768328, 0, 0, 0⟩, ⟨2, 258, 2, 4768329, 6560000, 0, 0, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429885, 67637085, 23408540, 12652815045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_26 : checkProfileCanon true 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_27_2 : statsWU 273 84 40 = (428040, 67131555, 23305630, 12514299825) := groupStats_273_84_40
private def ivs_g9_3_27 : List AQInterval := [⟨2, 285, 3, 3518976, 4630906, 0, 0, 0⟩, ⟨2, 261, 2, 4630907, 6499290, 128687281920, 128386238805, 0⟩, ⟨2, 258, 2, 6499291, 6560000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428040, 67131555, 23305630, 12514299825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_27 : checkProfileCanon true 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_28_0 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) := groupStats_277_91_44
private def ivs_g9_3_28 : List AQInterval := [⟨0, 290, 3, 3650047, 5115683, 0, 0, 0⟩, ⟨0, 292, 3, 5115684, 5204428, 0, 0, 0⟩, ⟨0, 261, 2, 5204429, 6560000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502200, 80590320, 29590290, 15285148200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_28 : checkProfileCanon true 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_29_0 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) := groupStats_276_91_44
private def ivs_g9_3_29 : List AQInterval := [⟨0, 295, 3, 3781118, 5250400, 0, 0, 0⟩, ⟨0, 261, 2, 5250401, 6560000, 0, 0, 0⟩]
private def mask_g9_3_29 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500040, 79992000, 29459670, 15119413560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_29 : checkProfileCanon true 29 9 3 ivs_g9_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_29) (mask := mask_g9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_29_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_30_0 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) := groupStats_275_91_44
private def ivs_g9_3_30 : List AQInterval := [⟨0, 299, 3, 3912189, 5237006, 0, 0, 0⟩, ⟨0, 262, 2, 5237007, 6560000, 0, 0, 0⟩]
private def mask_g9_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497880, 79395840, 29329050, 14954873400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_30 : checkProfileCanon true 30 9 3 ivs_g9_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_30) (mask := mask_g9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_30_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_31_0 : statsWU 274 91 44 = (495720, 78801840, 29198430, 14791523400) := groupStats_274_91_44
private def ivs_g9_3_31 : List AQInterval := [⟨0, 293, 3, 4043260, 4716458, 0, 0, 0⟩, ⟨0, 265, 2, 4716459, 6498973, 159695178345, 159349169025, 0⟩, ⟨0, 264, 2, 6498974, 6560000, 0, 0, 0⟩]
private def mask_g9_3_31 (i : Nat) : Bool := (i == 0)
private def pSt_g9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495720, 78801840, 29198430, 14791523400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_31 : checkProfileCanon true 31 9 3 ivs_g9_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_31) (mask := mask_g9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_0.symm)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_31_0.symm)
    (by decide +kernel)

private theorem hst_g9_3_32_8 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) := groupStats_185_71_33
private def ivs_g9_3_32 : List AQInterval := [⟨8, 206, 2, 4174331, 6556938, 0, 0, 0⟩, ⟨8, 207, 2, 6556939, 6560000, 0, 0, 0⟩]
private def mask_g9_3_32 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199563, 21854027, 9096666, 2792017865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_32 : checkProfileCanon true 32 9 3 ivs_g9_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_32) (mask := mask_g9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_32_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_33_8 : statsWU 184 71 33 = (198237, 21608717, 9034259, 2746635515) := groupStats_184_71_33
private def ivs_g9_3_33 : List AQInterval := [⟨8, 209, 2, 4305402, 6559209, 0, 0, 0⟩, ⟨8, 210, 2, 6559210, 6560000, 0, 0, 0⟩]
private def mask_g9_3_33 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198237, 21608717, 9034259, 2746635515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_33 : checkProfileCanon true 33 9 3 ivs_g9_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_33) (mask := mask_g9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_33_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_34_7 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) := groupStats_189_74_35
private def ivs_g9_3_34 : List AQInterval := [⟨7, 210, 2, 4436473, 6560000, 2162770700, 1992070228, 0⟩]
private def mask_g9_3_34 (i : Nat) : Bool := (i == 7)
private def pSt_g9_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (220320, 24722520, 10471350, 3230361240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_34 : checkProfileCanon true 34 9 3 ivs_g9_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_34) (mask := mask_g9_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_7.symm)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_34_7.symm)
    (by decide +kernel)

private theorem hst_g9_3_35_7 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) := groupStats_188_74_35
private def ivs_g9_3_35 : List AQInterval := [⟨7, 213, 2, 4567544, 6560000, 0, 0, 0⟩]
private def mask_g9_3_35 (i : Nat) : Bool := (i == 7)
private def pSt_g9_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218880, 24450360, 10400640, 3178923000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_35 : checkProfileCanon true 35 9 3 ivs_g9_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_35) (mask := mask_g9_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_7.symm)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_35_7.symm)
    (by decide +kernel)

private theorem hst_g9_3_36_7 : statsWU 187 74 35 = (217440, 24179640, 10329930, 3128027640) := groupStats_187_74_35
private def ivs_g9_3_36 : List AQInterval := [⟨7, 219, 2, 4698615, 5811942, 0, 0, 0⟩, ⟨7, 173, 1, 5811943, 6560000, 88547021497, 88465170419, 0⟩]
private def mask_g9_3_36 (i : Nat) : Bool := (i == 7)
private def pSt_g9_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (217440, 24179640, 10329930, 3128027640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_36 : checkProfileCanon true 36 9 3 ivs_g9_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_36) (mask := mask_g9_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_7.symm)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_36_7.symm)
    (by decide +kernel)

private theorem hst_g9_3_37_16 : statsWU 230 75 35 = (285606, 38016840, 13838910, 5986804830) := groupStats_230_75_35
private def ivs_g9_3_37 : List AQInterval := [⟨16, 245, 2, 4829686, 6560000, 54735448393, 54509669729, 0⟩]
private def mask_g9_3_37 (i : Nat) : Bool := (i == 16)
private def pSt_g9_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285606, 38016840, 13838910, 5986804830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_37 : checkProfileCanon true 37 9 3 ivs_g9_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_37) (mask := mask_g9_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_16.symm)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_37_16.symm)
    (by decide +kernel)

private theorem hst_g9_3_38_21 : statsWU 236 82 39 = (344960, 47517800, 18262400, 7700420200) := groupStats_236_82_39
private def ivs_g9_3_38 : List AQInterval := [⟨21, 257, 2, 4960757, 6183919, 63201325852, 62921143499, 0⟩, ⟨21, 257, 2, 6183920, 6560000, 0, 0, 0⟩]
private def mask_g9_3_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (344960, 47517800, 18262400, 7700420200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_38 : checkProfileCanon true 38 9 3 ivs_g9_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_38) (mask := mask_g9_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_21.symm)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_3_39_21 : statsWU 235 82 39 = (343200, 47102440, 18166580, 7602395240) := groupStats_235_82_39
private def ivs_g9_3_39 : List AQInterval := [⟨21, 261, 2, 5091828, 6471774, 56119317560, 55837249060, 0⟩, ⟨21, 258, 2, 6471775, 6560000, 0, 0, 0⟩]
private def mask_g9_3_39 (i : Nat) : Bool := (i == 21)
private def pSt_g9_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343200, 47102440, 18166580, 7602395240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_39 : checkProfileCanon true 39 9 3 ivs_g9_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_39) (mask := mask_g9_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_21.symm)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_39_21.symm)
    (by decide +kernel)

private theorem hst_g9_3_40_11 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_40
private def ivs_g9_3_40 : List AQInterval := [⟨11, 259, 2, 5222899, 6560000, 26857366505, 26600537677, 0⟩]
private def mask_g9_3_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_40 : checkProfileCanon true 40 9 3 ivs_g9_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_40) (mask := mask_g9_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_41_11 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_40
private def ivs_g9_3_41 : List AQInterval := [⟨11, 260, 2, 5353970, 6560000, 28497362469, 28238605809, 0⟩]
private def mask_g9_3_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_41 : checkProfileCanon true 41 9 3 ivs_g9_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_41) (mask := mask_g9_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_41_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_42_11 : statsWU 242 79 40 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_40
private def ivs_g9_3_42 : List AQInterval := [⟨11, 259, 2, 5485041, 6560000, 13545374588, 13294397143, 0⟩]
private def mask_g9_3_42 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_42 : checkProfileCanon true 42 9 3 ivs_g9_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_42) (mask := mask_g9_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_42_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_43_2 : statsWU 257 84 40 = (398520, 59293995, 21659070, 10432800345) := groupStats_257_84_40
private def ivs_g9_3_43 : List AQInterval := [⟨2, 275, 2, 5616112, 6560000, 77650455021, 77345064756, 0⟩]
private def mask_g9_3_43 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (398520, 59293995, 21659070, 10432800345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_43 : checkProfileCanon true 43 9 3 ivs_g9_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_43) (mask := mask_g9_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_43_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_44_2 : statsWU 256 84 40 = (396675, 58819830, 21556160, 10310939940) := groupStats_256_84_40
private def ivs_g9_3_44 : List AQInterval := [⟨2, 273, 2, 5747183, 6560000, 46767272945, 46472829955, 0⟩]
private def mask_g9_3_44 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396675, 58819830, 21556160, 10310939940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_44 : checkProfileCanon true 44 9 3 ivs_g9_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_44) (mask := mask_g9_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_44_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_45_2 : statsWU 255 84 40 = (394830, 58347510, 21453250, 10190026020) := groupStats_255_84_40
private def ivs_g9_3_45 : List AQInterval := [⟨2, 273, 2, 5878254, 6560000, 46719272945, 46424835910, 0⟩]
private def mask_g9_3_45 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394830, 58347510, 21453250, 10190026020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_45 : checkProfileCanon true 45 9 3 ivs_g9_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_45) (mask := mask_g9_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_45_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_46_2 : statsWU 254 84 40 = (392985, 57877035, 21350340, 10070054895) := groupStats_254_84_40
private def ivs_g9_3_46 : List AQInterval := [⟨2, 274, 2, 6009325, 6560000, 25701677432, 25411629232, 0⟩]
private def mask_g9_3_46 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392985, 57877035, 21350340, 10070054895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_46 : checkProfileCanon true 46 9 3 ivs_g9_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_46) (mask := mask_g9_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_46_2.symm)
    (by decide +kernel)

theorem groupHi_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g9_3_6, hpr_g9_3_6⟩
  | 7 => exact ⟨ivs_g9_3_7, hpr_g9_3_7⟩
  | 8 => exact ⟨ivs_g9_3_8, hpr_g9_3_8⟩
  | 9 => exact ⟨ivs_g9_3_9, hpr_g9_3_9⟩
  | 10 => exact ⟨ivs_g9_3_10, hpr_g9_3_10⟩
  | 11 => exact ⟨ivs_g9_3_11, hpr_g9_3_11⟩
  | 12 => exact ⟨ivs_g9_3_12, hpr_g9_3_12⟩
  | 13 => exact ⟨ivs_g9_3_13, hpr_g9_3_13⟩
  | 14 => exact ⟨ivs_g9_3_14, hpr_g9_3_14⟩
  | 15 => exact ⟨ivs_g9_3_15, hpr_g9_3_15⟩
  | 16 => exact ⟨ivs_g9_3_16, hpr_g9_3_16⟩
  | 17 => exact ⟨ivs_g9_3_17, hpr_g9_3_17⟩
  | 18 => exact ⟨ivs_g9_3_18, hpr_g9_3_18⟩
  | 19 => exact ⟨ivs_g9_3_19, hpr_g9_3_19⟩
  | 20 => exact ⟨ivs_g9_3_20, hpr_g9_3_20⟩
  | 21 => exact ⟨ivs_g9_3_21, hpr_g9_3_21⟩
  | 22 => exact ⟨ivs_g9_3_22, hpr_g9_3_22⟩
  | 23 => exact ⟨ivs_g9_3_23, hpr_g9_3_23⟩
  | 24 => exact ⟨ivs_g9_3_24, hpr_g9_3_24⟩
  | 25 => exact ⟨ivs_g9_3_25, hpr_g9_3_25⟩
  | 26 => exact ⟨ivs_g9_3_26, hpr_g9_3_26⟩
  | 27 => exact ⟨ivs_g9_3_27, hpr_g9_3_27⟩
  | 28 => exact ⟨ivs_g9_3_28, hpr_g9_3_28⟩
  | 29 => exact ⟨ivs_g9_3_29, hpr_g9_3_29⟩
  | 30 => exact ⟨ivs_g9_3_30, hpr_g9_3_30⟩
  | 31 => exact ⟨ivs_g9_3_31, hpr_g9_3_31⟩
  | 32 => exact ⟨ivs_g9_3_32, hpr_g9_3_32⟩
  | 33 => exact ⟨ivs_g9_3_33, hpr_g9_3_33⟩
  | 34 => exact ⟨ivs_g9_3_34, hpr_g9_3_34⟩
  | 35 => exact ⟨ivs_g9_3_35, hpr_g9_3_35⟩
  | 36 => exact ⟨ivs_g9_3_36, hpr_g9_3_36⟩
  | 37 => exact ⟨ivs_g9_3_37, hpr_g9_3_37⟩
  | 38 => exact ⟨ivs_g9_3_38, hpr_g9_3_38⟩
  | 39 => exact ⟨ivs_g9_3_39, hpr_g9_3_39⟩
  | 40 => exact ⟨ivs_g9_3_40, hpr_g9_3_40⟩
  | 41 => exact ⟨ivs_g9_3_41, hpr_g9_3_41⟩
  | 42 => exact ⟨ivs_g9_3_42, hpr_g9_3_42⟩
  | 43 => exact ⟨ivs_g9_3_43, hpr_g9_3_43⟩
  | 44 => exact ⟨ivs_g9_3_44, hpr_g9_3_44⟩
  | 45 => exact ⟨ivs_g9_3_45, hpr_g9_3_45⟩
  | 46 => exact ⟨ivs_g9_3_46, hpr_g9_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
