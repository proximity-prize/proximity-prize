import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g11_4_0 := baseRank_89_43
private abbrev pT_g11_4_0 := tailRank_89_43
private theorem hpT_g11_4_0 : buildWUTables 89 43 = (pB_g11_4_0, pT_g11_4_0) := rank_eq_89_43
private abbrev pB_g11_4_2 := baseRank_82_39
private abbrev pT_g11_4_2 := tailRank_82_39
private theorem hpT_g11_4_2 : buildWUTables 82 39 = (pB_g11_4_2, pT_g11_4_2) := rank_eq_82_39
private abbrev pB_g11_4_11 := baseRank_77_39
private abbrev pT_g11_4_11 := tailRank_77_39
private theorem hpT_g11_4_11 : buildWUTables 77 39 = (pB_g11_4_11, pT_g11_4_11) := rank_eq_77_39
private abbrev pB_g11_4_12 := baseRank_66_34
private abbrev pT_g11_4_12 := tailRank_66_34
private theorem hpT_g11_4_12 : buildWUTables 66 34 = (pB_g11_4_12, pT_g11_4_12) := rank_eq_66_34
private abbrev pB_g11_4_14 := baseRank_68_32
private abbrev pT_g11_4_14 := tailRank_68_32
private theorem hpT_g11_4_14 : buildWUTables 68 32 = (pB_g11_4_14, pT_g11_4_14) := rank_eq_68_32
private abbrev pB_g11_4_16 := baseRank_73_34
private abbrev pT_g11_4_16 := tailRank_73_34
private theorem hpT_g11_4_16 : buildWUTables 73 34 = (pB_g11_4_16, pT_g11_4_16) := rank_eq_73_34
private abbrev pB_g11_4_20 := baseRank_63_30
private abbrev pT_g11_4_20 := tailRank_63_30
private theorem hpT_g11_4_20 : buildWUTables 63 30 = (pB_g11_4_20, pT_g11_4_20) := rank_eq_63_30
private abbrev pB_g11_4_22 := baseRank_63_32
private abbrev pT_g11_4_22 := tailRank_63_32
private theorem hpT_g11_4_22 : buildWUTables 63 32 = (pB_g11_4_22, pT_g11_4_22) := rank_eq_63_32
private def pTbl_g11_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_4_0, pT_g11_4_0)
  | 2 => (pB_g11_4_2, pT_g11_4_2)
  | 11 => (pB_g11_4_11, pT_g11_4_11)
  | 12 => (pB_g11_4_12, pT_g11_4_12)
  | 14 => (pB_g11_4_14, pT_g11_4_14)
  | 16 => (pB_g11_4_16, pT_g11_4_16)
  | 20 => (pB_g11_4_20, pT_g11_4_20)
  | 22 => (pB_g11_4_22, pT_g11_4_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_4_7_11 : statsWU 277 77 39 = (373620, 58735820, 18711420, 11068029440) := groupStats_277_77_39
private def ivs_g11_4_7 : List AQInterval := [⟨11, 236, 3, 896686, 1998937, 34336888832, 33590593384, 0⟩, ⟨11, 248, 3, 1998938, 2580484, 0, 0, 0⟩, ⟨11, 237, 2, 2580485, 3379533, 121429549380, 120367594970, 0⟩, ⟨11, 212, 1, 3379534, 6000000, 0, 0, 0⟩]
private def mask_g11_4_7 (i : Nat) : Bool := (i == 11)
private def pSt_g11_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373620, 58735820, 18711420, 11068029440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_7 : checkProfileCanon false 7 11 4 ivs_g11_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_7) (mask := mask_g11_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_7_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_8_2 : statsWU 292 82 39 = (443520, 73586920, 23628320, 14621451240) := groupStats_292_82_39
private def ivs_g11_4_8 : List AQInterval := [⟨2, 244, 3, 1027757, 1736690, 156039385690, 154324771110, 0⟩, ⟨2, 255, 3, 1736691, 2542750, 43453414774, 42412968011, 0⟩, ⟨2, 269, 3, 2542751, 3178744, 0, 0, 0⟩, ⟨2, 234, 1, 3178745, 6000000, 532607934151, 532299053168, 0⟩]
private def mask_g11_4_8 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443520, 73586920, 23628320, 14621451240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_8 : checkProfileCanon false 8 11 4 ivs_g11_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_8) (mask := mask_g11_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_8_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_9_2 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) := groupStats_291_82_39
private theorem hst_g11_4_9_11 : statsWU 275 77 39 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_39
private def ivs_g11_4_9 : List AQInterval := [⟨11, 242, 3, 1158828, 2281091, 16506951098, 15848357273, 0⟩, ⟨2, 264, 3, 2281092, 3002276, 0, 0, 0⟩, ⟨11, 243, 2, 3002277, 4084039, 77540600373, 77075851526, 0⟩, ⟨11, 260, 2, 4084040, 6000000, 0, 0, 0⟩]
private def mask_g11_4_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441760, 73073000, 23532500, 14471386600)
  | 11 => (370500, 57873140, 18551780, 10829497640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_9 : checkProfileCanon false 9 11 4 ivs_g11_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_9) (mask := mask_g11_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_9_2.symm | inr hi => subst hi; exact hst_g11_4_9_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_10_0 : statsWU 295 89 43 = (520102, 87930326, 30043970, 17696781784) := groupStats_295_89_43
private theorem hst_g11_4_10_11 : statsWU 274 77 39 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_39
private def ivs_g11_4_10 : List AQInterval := [⟨11, 244, 3, 1289899, 2402948, 3909202291, 3325569524, 0⟩, ⟨0, 268, 3, 2402949, 3109807, 23850319125, 22869987056, 0⟩, ⟨11, 244, 2, 3109808, 4144806, 72273945141, 71821569125, 0⟩, ⟨11, 261, 2, 4144807, 6000000, 0, 0, 0⟩]
private def mask_g11_4_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520102, 87930326, 30043970, 17696781784)
  | 11 => (368940, 57444140, 18471960, 10711522640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_10 : checkProfileCanon false 10 11 4 ivs_g11_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_10) (mask := mask_g11_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_10_0.symm | inr hi => subst hi; exact hst_g11_4_10_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_11_0 : statsWU 294 89 43 = (518034, 87320266, 29921672, 17516814084) := groupStats_294_89_43
private theorem hst_g11_4_11_11 : statsWU 273 77 39 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_39
private def ivs_g11_4_11 : List AQInterval := [⟨11, 247, 3, 1420970, 2492584, 0, 0, 0⟩, ⟨0, 270, 3, 2492585, 3197461, 22892782951, 21821707842, 0⟩, ⟨11, 245, 2, 3197462, 4177476, 72233478589, 71712032846, 0⟩, ⟨11, 262, 2, 4177477, 6000000, 0, 0, 0⟩]
private def mask_g11_4_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518034, 87320266, 29921672, 17516814084)
  | 11 => (367380, 57016700, 18392140, 10594404080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_11 : checkProfileCanon false 11 11 4 ivs_g11_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_11) (mask := mask_g11_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_11_0.symm | inr hi => subst hi; exact hst_g11_4_11_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_12_0 : statsWU 293 89 43 = (515966, 86712274, 29799374, 17338064436) := groupStats_293_89_43
private theorem hst_g11_4_12_2 : statsWU 288 82 39 = (436480, 71541800, 23245040, 14027335080) := groupStats_288_82_39
private theorem hst_g11_4_12_11 : statsWU 272 77 39 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_39
private def ivs_g11_4_12 : List AQInterval := [⟨2, 259, 3, 1552041, 2597638, 66374403569, 65492806327, 0⟩, ⟨0, 272, 3, 2597639, 3298791, 10367665273, 9541937493, 0⟩, ⟨11, 246, 2, 3298792, 4253355, 65984764149, 65344193725, 0⟩, ⟨11, 218, 1, 4253356, 6000000, 0, 0, 0⟩]
private def mask_g11_4_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515966, 86712274, 29799374, 17338064436)
  | 2 => (436480, 71541800, 23245040, 14027335080)
  | 11 => (365820, 56590820, 18312320, 10478138840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_12 : checkProfileCanon false 12 11 4 ivs_g11_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_12) (mask := mask_g11_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_12_2.symm | inr hi => subst hi; exact hst_g11_4_12_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_13_0 : statsWU 292 89 43 = (513898, 86106350, 29677076, 17160528704) := groupStats_292_89_43
private theorem hst_g11_4_13_2 : statsWU 287 82 39 = (434720, 71034920, 23149220, 13881353640) := groupStats_287_82_39
private theorem hst_g11_4_13_11 : statsWU 271 77 39 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_39
private def ivs_g11_4_13 : List AQInterval := [⟨2, 262, 3, 1683112, 2746119, 48407133584, 47470612459, 0⟩, ⟨0, 275, 3, 2746120, 3428217, 4567417926, 3705934906, 0⟩, ⟨11, 248, 2, 3428218, 4406938, 61228324674, 60624601324, 0⟩, ⟨11, 265, 2, 4406939, 6000000, 0, 0, 0⟩]
private def mask_g11_4_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513898, 86106350, 29677076, 17160528704)
  | 2 => (434720, 71034920, 23149220, 13881353640)
  | 11 => (364260, 56166500, 18232500, 10362723800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_13 : checkProfileCanon false 13 11 4 ivs_g11_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_13) (mask := mask_g11_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_13_2.symm | inr hi => subst hi; exact hst_g11_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_14_0 : statsWU 291 89 43 = (511830, 85502494, 29554778, 16984202752) := groupStats_291_89_43
private theorem hst_g11_4_14_2 : statsWU 286 82 39 = (432960, 70529800, 23053400, 13736384200) := groupStats_286_82_39
private theorem hst_g11_4_14_11 : statsWU 270 77 39 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_39
private def ivs_g11_4_14 : List AQInterval := [⟨2, 264, 3, 1814183, 2881872, 23186859952, 22497171626, 0⟩, ⟨0, 277, 3, 2881873, 3506374, 0, 0, 0⟩, ⟨11, 249, 2, 3506375, 4471477, 58708336305, 57956982434, 0⟩, ⟨11, 223, 1, 4471478, 6000000, 0, 0, 0⟩]
private def mask_g11_4_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511830, 85502494, 29554778, 16984202752)
  | 2 => (432960, 70529800, 23053400, 13736384200)
  | 11 => (362700, 55743740, 18152680, 10248155840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_14 : checkProfileCanon false 14 11 4 ivs_g11_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_14) (mask := mask_g11_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_14_2.symm | inr hi => subst hi; exact hst_g11_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_15_0 : statsWU 290 89 43 = (509762, 84900706, 29432480, 16809082444) := groupStats_290_89_43
private theorem hst_g11_4_15_2 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) := groupStats_285_82_39
private theorem hst_g11_4_15_11 : statsWU 269 77 39 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_39
private def ivs_g11_4_15 : List AQInterval := [⟨2, 266, 3, 1945254, 3002832, 480370076, 0, 0⟩, ⟨0, 279, 3, 3002833, 3566309, 0, 0, 0⟩, ⟨11, 249, 2, 3566310, 4513279, 47828187363, 47196824621, 0⟩, ⟨11, 225, 1, 4513280, 6000000, 185629738157, 185429912691, 0⟩]
private def mask_g11_4_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509762, 84900706, 29432480, 16809082444)
  | 2 => (431200, 70026440, 22957580, 13592423240)
  | 11 => (361140, 55322540, 18072860, 10134431840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_15 : checkProfileCanon false 15 11 4 ivs_g11_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_15) (mask := mask_g11_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_15_2.symm | inr hi => subst hi; exact hst_g11_4_15_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_16_0 : statsWU 289 89 43 = (507694, 84300986, 29310182, 16635163644) := groupStats_289_89_43
private theorem hst_g11_4_16_2 : statsWU 284 82 39 = (429440, 69524840, 22861760, 13449467240) := groupStats_284_82_39
private theorem hst_g11_4_16_11 : statsWU 268 77 39 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_39
private def ivs_g11_4_16 : List AQInterval := [⟨2, 270, 3, 2076325, 3070229, 1866078739, 1188225384, 0⟩, ⟨0, 280, 3, 3070230, 3583260, 0, 0, 0⟩, ⟨11, 249, 2, 3583261, 4500731, 47315076842, 46672650444, 0⟩, ⟨11, 229, 1, 4500732, 6000000, 223537437669, 223220278065, 0⟩]
private def mask_g11_4_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507694, 84300986, 29310182, 16635163644)
  | 2 => (429440, 69524840, 22861760, 13449467240)
  | 11 => (359580, 54902900, 17993040, 10021548680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_16 : checkProfileCanon false 16 11 4 ivs_g11_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_16) (mask := mask_g11_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_16_2.symm | inr hi => subst hi; exact hst_g11_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_17_0 : statsWU 288 89 43 = (505626, 83703334, 29187884, 16462442216) := groupStats_288_89_43
private theorem hst_g11_4_17_2 : statsWU 283 82 39 = (427680, 69025000, 22765940, 13307512680) := groupStats_283_82_39
private theorem hst_g11_4_17_11 : statsWU 267 77 39 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_39
private def ivs_g11_4_17 : List AQInterval := [⟨2, 270, 3, 2207396, 3051689, 0, 0, 0⟩, ⟨0, 280, 3, 3051690, 3567810, 0, 0, 0⟩, ⟨11, 249, 2, 3567811, 4437185, 55721262702, 55087388606, 0⟩, ⟨0, 276, 2, 4437186, 5709487, 131484019862, 130846211344, 0⟩, ⟨0, 276, 2, 5709488, 6000000, 0, 0, 0⟩]
private def mask_g11_4_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505626, 83703334, 29187884, 16462442216)
  | 2 => (427680, 69025000, 22765940, 13307512680)
  | 11 => (358020, 54484820, 17913220, 9909503240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_17 : checkProfileCanon false 17 11 4 ivs_g11_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_17) (mask := mask_g11_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_17_2.symm | inr hi => subst hi; exact hst_g11_4_17_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_18_0 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) := groupStats_287_89_43
private theorem hst_g11_4_18_11 : statsWU 266 77 39 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_39
private def ivs_g11_4_18 : List AQInterval := [⟨0, 274, 3, 2338467, 3222161, 44257545755, 43311586313, 0⟩, ⟨0, 282, 3, 3222162, 3597795, 0, 0, 0⟩, ⟨11, 249, 2, 3597796, 4438330, 52371291068, 51717406176, 0⟩, ⟨11, 262, 2, 4438331, 5652390, 0, 0, 0⟩, ⟨11, 269, 2, 5652391, 6000000, 0, 0, 0⟩]
private def mask_g11_4_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503558, 83107750, 29065586, 16290914024)
  | 11 => (356460, 54068300, 17833400, 9798292400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_18 : checkProfileCanon false 18 11 4 ivs_g11_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_18) (mask := mask_g11_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_18_0.symm | inr hi => subst hi; exact hst_g11_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_19_0 : statsWU 286 89 43 = (501490, 82514234, 28943288, 16120574932) := groupStats_286_89_43
private theorem hst_g11_4_19_11 : statsWU 265 77 39 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_39
private def ivs_g11_4_19 : List AQInterval := [⟨0, 277, 3, 2469538, 3374799, 21904415389, 21094722183, 0⟩, ⟨0, 283, 3, 3374800, 3582276, 0, 0, 0⟩, ⟨11, 248, 2, 3582277, 4338816, 51884652970, 51245642321, 0⟩, ⟨11, 261, 2, 4338817, 5516935, 10986291456, 10588156486, 0⟩, ⟨11, 269, 2, 5516936, 6000000, 0, 0, 0⟩]
private def mask_g11_4_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501490, 82514234, 28943288, 16120574932)
  | 11 => (354900, 53653340, 17753580, 9687913040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_19 : checkProfileCanon false 19 11 4 ivs_g11_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_19) (mask := mask_g11_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_19_0.symm | inr hi => subst hi; exact hst_g11_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_20_0 : statsWU 285 89 43 = (499422, 81922786, 28820990, 15951420804) := groupStats_285_89_43
private theorem hst_g11_4_20_11 : statsWU 264 77 39 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_39
private def ivs_g11_4_20 : List AQInterval := [⟨0, 280, 3, 2600609, 3503810, 3066277430, 2092940624, 0⟩, ⟨11, 246, 2, 3503811, 4047570, 65846734677, 63775483654, 0⟩, ⟨11, 256, 2, 4047571, 5105523, 22253175243, 21752364179, 0⟩, ⟨11, 269, 2, 5105524, 6000000, 0, 0, 0⟩]
private def mask_g11_4_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499422, 81922786, 28820990, 15951420804)
  | 11 => (353340, 53239940, 17673760, 9578362040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_20 : checkProfileCanon false 20 11 4 ivs_g11_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_20) (mask := mask_g11_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_20_0.symm | inr hi => subst hi; exact hst_g11_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_21_0 : statsWU 284 89 43 = (497354, 81333406, 28698692, 15783447504) := groupStats_284_89_43
private theorem hst_g11_4_21_2 : statsWU 279 82 39 = (420640, 67043240, 22382660, 12749638440) := groupStats_279_82_39
private theorem hst_g11_4_21_11 : statsWU 263 77 39 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_39
private def ivs_g11_4_21 : List AQInterval := [⟨0, 282, 3, 2731680, 3509438, 0, 0, 0⟩, ⟨11, 245, 2, 3509439, 3841023, 74480087722, 72295006779, 0⟩, ⟨11, 253, 2, 3841024, 4740621, 45083693267, 44364880011, 0⟩, ⟨2, 276, 2, 4740622, 5938674, 27335740596, 26831969295, 0⟩, ⟨2, 276, 2, 5938675, 6000000, 0, 0, 0⟩]
private def mask_g11_4_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497354, 81333406, 28698692, 15783447504)
  | 2 => (420640, 67043240, 22382660, 12749638440)
  | 11 => (351780, 52828100, 17593940, 9469636280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_21 : checkProfileCanon false 21 11 4 ivs_g11_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_21) (mask := mask_g11_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_21_2.symm | inr hi => subst hi; exact hst_g11_4_21_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_22_11 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_39
private theorem hst_g11_4_22_14 : statsWU 252 68 32 = (267399, 38113108, 11809556, 6528375238) := groupStats_252_68_32
private theorem hst_g11_4_22_22 : statsWU 237 63 32 = (218064, 29182208, 8936576, 4699299088) := groupStats_237_63_32
private def ivs_g11_4_22 : List AQInterval := [⟨22, 228, 2, 2862751, 3965337, 11369358401, 11074719718, 0⟩, ⟨14, 248, 2, 3965338, 4993680, 0, 0, 0⟩, ⟨11, 270, 2, 4993681, 6000000, 0, 0, 0⟩]
private def mask_g11_4_22 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 22)))
private def pSt_g11_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (350220, 52417820, 17514120, 9361732640)
  | 14 => (267399, 38113108, 11809556, 6528375238)
  | 22 => (218064, 29182208, 8936576, 4699299088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_22 : checkProfileCanon false 22 11 4 ivs_g11_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_22) (mask := mask_g11_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_14.symm | inr hi => subst hi; exact hpT_g11_4_22.symm)
    (by intro i hi; unfold mask_g11_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_22_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_22_14.symm | inr hi => subst hi; exact hst_g11_4_22_22.symm)
    (by decide +kernel)

private theorem hst_g11_4_23_11 : statsWU 261 77 39 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_39
private theorem hst_g11_4_23_14 : statsWU 251 68 32 = (266178, 37805416, 11754490, 6450836854) := groupStats_251_68_32
private theorem hst_g11_4_23_22 : statsWU 236 63 32 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_32
private def ivs_g11_4_23 : List AQInterval := [⟨22, 230, 2, 2993822, 4070228, 6104048983, 5850514004, 0⟩, ⟨14, 250, 2, 4070229, 5073014, 640872608, 335811010, 0⟩, ⟨11, 270, 2, 5073015, 6000000, 0, 0, 0⟩]
private def mask_g11_4_23 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 22)))
private def pSt_g11_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348660, 52009100, 17434300, 9254648000)
  | 14 => (266178, 37805416, 11754490, 6450836854)
  | 22 => (217008, 28931936, 8892400, 4639984624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_23 : checkProfileCanon false 23 11 4 ivs_g11_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_23) (mask := mask_g11_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_4_14.symm | inr hi => subst hi; exact hpT_g11_4_22.symm)
    (by intro i hi; unfold mask_g11_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_23_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_4_23_14.symm | inr hi => subst hi; exact hst_g11_4_23_22.symm)
    (by decide +kernel)

private theorem hst_g11_4_24_11 : statsWU 260 77 39 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_39
private theorem hst_g11_4_24_20 : statsWU 231 63 30 = (211327, 27643785, 8646458, 4342611223) := groupStats_231_63_30
private def ivs_g11_4_24 : List AQInterval := [⟨20, 228, 2, 3124893, 4163066, 0, 0, 0⟩, ⟨11, 257, 2, 4163067, 5135803, 19338817761, 18796429940, 0⟩, ⟨11, 270, 2, 5135804, 6000000, 0, 0, 0⟩]
private def mask_g11_4_24 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g11_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (347100, 51601940, 17354480, 9148379240)
  | 20 => (211327, 27643785, 8646458, 4342611223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_24 : checkProfileCanon false 24 11 4 ivs_g11_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_24) (mask := mask_g11_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_11.symm | inr hi => subst hi; exact hpT_g11_4_20.symm)
    (by intro i hi; unfold mask_g11_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_24_11.symm | inr hi => subst hi; exact hst_g11_4_24_20.symm)
    (by decide +kernel)

private theorem hst_g11_4_25_11 : statsWU 259 77 39 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_39
private theorem hst_g11_4_25_12 : statsWU 244 66 34 = (245072, 33831207, 10520994, 5611656055) := groupStats_244_66_34
private def ivs_g11_4_25 : List AQInterval := [⟨12, 239, 2, 3255964, 4286185, 18228958322, 17891321274, 0⟩, ⟨11, 258, 2, 4286186, 5262878, 5348861105, 4955739388, 0⟩, ⟨11, 271, 2, 5262879, 6000000, 0, 0, 0⟩]
private def mask_g11_4_25 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345540, 51196340, 17274660, 9042923240)
  | 12 => (245072, 33831207, 10520994, 5611656055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_25 : checkProfileCanon false 25 11 4 ivs_g11_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_25) (mask := mask_g11_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_11.symm | inr hi => subst hi; exact hpT_g11_4_12.symm)
    (by intro i hi; unfold mask_g11_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_25_11.symm | inr hi => subst hi; exact hst_g11_4_25_12.symm)
    (by decide +kernel)

private theorem hst_g11_4_26_11 : statsWU 258 77 39 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_39
private theorem hst_g11_4_26_12 : statsWU 243 66 34 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_34
private def ivs_g11_4_26 : List AQInterval := [⟨12, 241, 2, 3387035, 4400575, 11742140022, 11411561602, 0⟩, ⟨11, 260, 2, 4400576, 5388377, 5193179510, 4795779774, 0⟩, ⟨11, 271, 2, 5388378, 6000000, 0, 0, 0⟩]
private def mask_g11_4_26 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (343980, 50792300, 17194840, 8938276880)
  | 12 => (243916, 33549143, 10470317, 5542832439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_26 : checkProfileCanon false 26 11 4 ivs_g11_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_26) (mask := mask_g11_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_11.symm | inr hi => subst hi; exact hpT_g11_4_12.symm)
    (by intro i hi; unfold mask_g11_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_26_11.symm | inr hi => subst hi; exact hst_g11_4_26_12.symm)
    (by decide +kernel)

private theorem hst_g11_4_27_11 : statsWU 257 77 39 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_39
private theorem hst_g11_4_27_12 : statsWU 242 66 34 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_34
private def ivs_g11_4_27 : List AQInterval := [⟨12, 242, 2, 3518106, 4503946, 0, 0, 0⟩, ⟨11, 261, 2, 4503947, 5468656, 0, 0, 0⟩, ⟨11, 271, 2, 5468657, 6000000, 0, 0, 0⟩]
private def mask_g11_4_27 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (342420, 50389820, 17115020, 8834437040)
  | 12 => (242760, 33268235, 10419640, 5474571795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_27 : checkProfileCanon false 27 11 4 ivs_g11_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_27) (mask := mask_g11_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_11.symm | inr hi => subst hi; exact hpT_g11_4_12.symm)
    (by intro i hi; unfold mask_g11_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_27_11.symm | inr hi => subst hi; exact hst_g11_4_27_12.symm)
    (by decide +kernel)

private theorem hst_g11_4_28_11 : statsWU 256 77 39 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_39
private theorem hst_g11_4_28_14 : statsWU 246 68 32 = (260073, 36285271, 11479160, 6072308539) := groupStats_246_68_32
private def ivs_g11_4_28 : List AQInterval := [⟨14, 246, 2, 3649177, 4603164, 18239343187, 17872268786, 0⟩, ⟨11, 263, 2, 4603165, 5572803, 1728394227, 1330311472, 0⟩, ⟨11, 272, 2, 5572804, 6000000, 0, 0, 0⟩]
private def mask_g11_4_28 (i : Nat) : Bool := (i == 11) || ((i == 14))
private def pSt_g11_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340860, 49988900, 17035200, 8731400600)
  | 14 => (260073, 36285271, 11479160, 6072308539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_28 : checkProfileCanon false 28 11 4 ivs_g11_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_28) (mask := mask_g11_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_11.symm | inr hi => subst hi; exact hpT_g11_4_14.symm)
    (by intro i hi; unfold mask_g11_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_28_11.symm | inr hi => subst hi; exact hst_g11_4_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_4_29_2 : statsWU 271 82 39 = (406560, 63164200, 21616100, 11680889000) := groupStats_271_82_39
private theorem hst_g11_4_29_16 : statsWU 238 73 34 = (283500, 38745700, 13392050, 6297341400) := groupStats_238_73_34
private def ivs_g11_4_29 : List AQInterval := [⟨16, 242, 2, 3780248, 4736762, 38941916378, 38241024199, 0⟩, ⟨2, 275, 2, 4736763, 5684729, 53643855672, 52888518464, 0⟩, ⟨2, 278, 2, 5684730, 6000000, 0, 0, 0⟩]
private def mask_g11_4_29 (i : Nat) : Bool := (i == 2) || ((i == 16))
private def pSt_g11_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (406560, 63164200, 21616100, 11680889000)
  | 16 => (283500, 38745700, 13392050, 6297341400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_29 : checkProfileCanon false 29 11 4 ivs_g11_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_29) (mask := mask_g11_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_16.symm)
    (by intro i hi; unfold mask_g11_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_29_2.symm | inr hi => subst hi; exact hst_g11_4_29_16.symm)
    (by decide +kernel)

private theorem hst_g11_4_30_0 : statsWU 275 89 43 = (478742, 76122046, 27598010, 14324142624) := groupStats_275_89_43
private theorem hst_g11_4_30_16 : statsWU 237 73 34 = (282100, 38412500, 13324290, 6218039800) := groupStats_237_73_34
private def ivs_g11_4_30 : List AQInterval := [⟨16, 244, 2, 3911319, 4922375, 24131566524, 23743489318, 0⟩, ⟨0, 280, 2, 4922376, 5930832, 78823527581, 78081472032, 0⟩, ⟨0, 280, 2, 5930833, 6000000, 0, 0, 0⟩]
private def mask_g11_4_30 (i : Nat) : Bool := (i == 0) || ((i == 16))
private def pSt_g11_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (478742, 76122046, 27598010, 14324142624)
  | 16 => (282100, 38412500, 13324290, 6218039800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_30 : checkProfileCanon false 30 11 4 ivs_g11_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_30) (mask := mask_g11_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_16.symm)
    (by intro i hi; unfold mask_g11_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_30_0.symm | inr hi => subst hi; exact hst_g11_4_30_16.symm)
    (by decide +kernel)

private theorem hst_g11_4_31_2 : statsWU 269 82 39 = (403040, 62212040, 21424460, 11423328840) := groupStats_269_82_39
private theorem hst_g11_4_31_11 : statsWU 253 77 39 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_39
private def ivs_g11_4_31 : List AQInterval := [⟨11, 256, 2, 4042390, 4789444, 40924278801, 40257913104, 0⟩, ⟨2, 275, 2, 4789445, 5695145, 41453239445, 40857232578, 0⟩, ⟨2, 278, 2, 5695146, 6000000, 0, 0, 0⟩]
private def mask_g11_4_31 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403040, 62212040, 21424460, 11423328840)
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_31 : checkProfileCanon false 31 11 4 ivs_g11_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_31) (mask := mask_g11_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_2.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_31_2.symm | inr hi => subst hi; exact hst_g11_4_31_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_32_0 : statsWU 273 89 43 = (474606, 74986714, 27353414, 14012492956) := groupStats_273_89_43
private theorem hst_g11_4_32_11 : statsWU 252 77 39 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_39
private def ivs_g11_4_32 : List AQInterval := [⟨11, 259, 2, 4173461, 5025458, 33188784102, 32444206263, 0⟩, ⟨0, 281, 2, 5025459, 6000000, 59361412773, 58708513664, 0⟩]
private def mask_g11_4_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (474606, 74986714, 27353414, 14012492956)
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_32 : checkProfileCanon false 32 11 4 ivs_g11_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_32) (mask := mask_g11_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_32_0.symm | inr hi => subst hi; exact hst_g11_4_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_33_0 : statsWU 272 89 43 = (472538, 74422150, 27231116, 13858366984) := groupStats_272_89_43
private theorem hst_g11_4_33_11 : statsWU 251 77 39 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_39
private def ivs_g11_4_33 : List AQInterval := [⟨11, 261, 2, 4304532, 5217751, 22389340627, 21922628892, 0⟩, ⟨0, 280, 2, 5217752, 6000000, 0, 0, 0⟩]
private def mask_g11_4_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (472538, 74422150, 27231116, 13858366984)
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_33 : checkProfileCanon false 33 11 4 ivs_g11_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_33) (mask := mask_g11_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_33_0.symm | inr hi => subst hi; exact hst_g11_4_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_34_0 : statsWU 271 89 43 = (470470, 73859654, 27108818, 13705368072) := groupStats_271_89_43
private theorem hst_g11_4_34_11 : statsWU 250 77 39 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_39
private def ivs_g11_4_34 : List AQInterval := [⟨11, 263, 2, 4435603, 5382818, 13702834152, 13246864143, 0⟩, ⟨0, 280, 2, 5382819, 6000000, 0, 0, 0⟩]
private def mask_g11_4_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (470470, 73859654, 27108818, 13705368072)
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_34 : checkProfileCanon false 34 11 4 ivs_g11_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_34) (mask := mask_g11_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_4_0.symm | inr hi => subst hi; exact hpT_g11_4_11.symm)
    (by intro i hi; unfold mask_g11_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_4_34_0.symm | inr hi => subst hi; exact hst_g11_4_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_4_35_2 : statsWU 265 82 39 = (396000, 60328840, 21041180, 10919564040) := groupStats_265_82_39
private def ivs_g11_4_35 : List AQInterval := [⟨2, 271, 2, 4566674, 5099591, 97339362440, 95677644005, 0⟩, ⟨2, 279, 2, 5099592, 6000000, 9235007470, 8768472324, 0⟩]
private def mask_g11_4_35 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396000, 60328840, 21041180, 10919564040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_35 : checkProfileCanon false 35 11 4 ivs_g11_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_35) (mask := mask_g11_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_35_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_36_2 : statsWU 264 82 39 = (394240, 59862440, 20945360, 10795968040) := groupStats_264_82_39
private def ivs_g11_4_36 : List AQInterval := [⟨2, 275, 2, 4697745, 5455212, 79829065802, 78580629558, 0⟩, ⟨2, 279, 2, 5455213, 6000000, 0, 0, 0⟩]
private def mask_g11_4_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394240, 59862440, 20945360, 10795968040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_36 : checkProfileCanon false 36 11 4 ivs_g11_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_36) (mask := mask_g11_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_37_2 : statsWU 263 82 39 = (392480, 59397800, 20849540, 10673303080) := groupStats_263_82_39
private def ivs_g11_4_37 : List AQInterval := [⟨2, 277, 2, 4828816, 5696249, 52564071527, 51932810548, 0⟩, ⟨2, 279, 2, 5696250, 6000000, 0, 0, 0⟩]
private def mask_g11_4_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392480, 59397800, 20849540, 10673303080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_37 : checkProfileCanon false 37 11 4 ivs_g11_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_37) (mask := mask_g11_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_38_2 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) := groupStats_262_82_39
private def ivs_g11_4_38 : List AQInterval := [⟨2, 280, 2, 4959887, 5891515, 45601423968, 44895999365, 0⟩, ⟨2, 280, 2, 5891516, 6000000, 0, 0, 0⟩]
private def mask_g11_4_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390720, 58934920, 20753720, 10551565640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_38 : checkProfileCanon false 38 11 4 ivs_g11_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_38) (mask := mask_g11_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_39_2 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) := groupStats_261_82_39
private def ivs_g11_4_39 : List AQInterval := [⟨2, 280, 2, 5090958, 6000000, 10572904535, 10105221934, 0⟩]
private def mask_g11_4_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388960, 58473800, 20657900, 10430752200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_39 : checkProfileCanon false 39 11 4 ivs_g11_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_39) (mask := mask_g11_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_40_2 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) := groupStats_260_82_39
private def ivs_g11_4_40 : List AQInterval := [⟨2, 280, 2, 5222029, 6000000, 0, 0, 0⟩]
private def mask_g11_4_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387200, 58014440, 20562080, 10310859240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_40 : checkProfileCanon false 40 11 4 ivs_g11_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_40) (mask := mask_g11_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_4_41_2 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) := groupStats_259_82_39
private def ivs_g11_4_41 : List AQInterval := [⟨2, 280, 2, 5353100, 6000000, 0, 0, 0⟩]
private def mask_g11_4_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385440, 57556840, 20466260, 10191883240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_4_41 : checkProfileCanon false 41 11 4 ivs_g11_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_4) (ySt := yStLit) (pSt := pSt_g11_4_41) (mask := mask_g11_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_4_2.symm)
    (by intro i hi; unfold mask_g11_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_4_41_2.symm)
    (by decide +kernel)

theorem groupLo_11_4_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g11_4_7, hpr_g11_4_7⟩
  | 8 => exact ⟨ivs_g11_4_8, hpr_g11_4_8⟩
  | 9 => exact ⟨ivs_g11_4_9, hpr_g11_4_9⟩
  | 10 => exact ⟨ivs_g11_4_10, hpr_g11_4_10⟩
  | 11 => exact ⟨ivs_g11_4_11, hpr_g11_4_11⟩
  | 12 => exact ⟨ivs_g11_4_12, hpr_g11_4_12⟩
  | 13 => exact ⟨ivs_g11_4_13, hpr_g11_4_13⟩
  | 14 => exact ⟨ivs_g11_4_14, hpr_g11_4_14⟩
  | 15 => exact ⟨ivs_g11_4_15, hpr_g11_4_15⟩
  | 16 => exact ⟨ivs_g11_4_16, hpr_g11_4_16⟩
  | 17 => exact ⟨ivs_g11_4_17, hpr_g11_4_17⟩
  | 18 => exact ⟨ivs_g11_4_18, hpr_g11_4_18⟩
  | 19 => exact ⟨ivs_g11_4_19, hpr_g11_4_19⟩
  | 20 => exact ⟨ivs_g11_4_20, hpr_g11_4_20⟩
  | 21 => exact ⟨ivs_g11_4_21, hpr_g11_4_21⟩
  | 22 => exact ⟨ivs_g11_4_22, hpr_g11_4_22⟩
  | 23 => exact ⟨ivs_g11_4_23, hpr_g11_4_23⟩
  | 24 => exact ⟨ivs_g11_4_24, hpr_g11_4_24⟩
  | 25 => exact ⟨ivs_g11_4_25, hpr_g11_4_25⟩
  | 26 => exact ⟨ivs_g11_4_26, hpr_g11_4_26⟩
  | 27 => exact ⟨ivs_g11_4_27, hpr_g11_4_27⟩
  | 28 => exact ⟨ivs_g11_4_28, hpr_g11_4_28⟩
  | 29 => exact ⟨ivs_g11_4_29, hpr_g11_4_29⟩
  | 30 => exact ⟨ivs_g11_4_30, hpr_g11_4_30⟩
  | 31 => exact ⟨ivs_g11_4_31, hpr_g11_4_31⟩
  | 32 => exact ⟨ivs_g11_4_32, hpr_g11_4_32⟩
  | 33 => exact ⟨ivs_g11_4_33, hpr_g11_4_33⟩
  | 34 => exact ⟨ivs_g11_4_34, hpr_g11_4_34⟩
  | 35 => exact ⟨ivs_g11_4_35, hpr_g11_4_35⟩
  | 36 => exact ⟨ivs_g11_4_36, hpr_g11_4_36⟩
  | 37 => exact ⟨ivs_g11_4_37, hpr_g11_4_37⟩
  | 38 => exact ⟨ivs_g11_4_38, hpr_g11_4_38⟩
  | 39 => exact ⟨ivs_g11_4_39, hpr_g11_4_39⟩
  | 40 => exact ⟨ivs_g11_4_40, hpr_g11_4_40⟩
  | 41 => exact ⟨ivs_g11_4_41, hpr_g11_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
