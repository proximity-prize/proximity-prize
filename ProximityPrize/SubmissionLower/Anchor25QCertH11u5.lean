import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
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

private abbrev pB_g11_5_0 := baseRank_89_42
private abbrev pT_g11_5_0 := tailRank_89_42
private theorem hpT_g11_5_0 : buildWUTables 89 42 = (pB_g11_5_0, pT_g11_5_0) := rank_eq_89_42
private abbrev pB_g11_5_2 := baseRank_82_38
private abbrev pT_g11_5_2 := tailRank_82_38
private theorem hpT_g11_5_2 : buildWUTables 82 38 = (pB_g11_5_2, pT_g11_5_2) := rank_eq_82_38
private abbrev pB_g11_5_11 := baseRank_77_38
private abbrev pT_g11_5_11 := tailRank_77_38
private theorem hpT_g11_5_11 : buildWUTables 77 38 = (pB_g11_5_11, pT_g11_5_11) := rank_eq_77_38
private abbrev pB_g11_5_14 := baseRank_68_31
private abbrev pT_g11_5_14 := tailRank_68_31
private theorem hpT_g11_5_14 : buildWUTables 68 31 = (pB_g11_5_14, pT_g11_5_14) := rank_eq_68_31
private def pTbl_g11_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_5_0, pT_g11_5_0)
  | 2 => (pB_g11_5_2, pT_g11_5_2)
  | 11 => (pB_g11_5_11, pT_g11_5_11)
  | 14 => (pB_g11_5_14, pT_g11_5_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_5_6_11 : statsWU 278 77 38 = (375180, 59169500, 18791240, 11188592480) := groupStats_278_77_38
private def ivs_g11_5_6 : List AQInterval := [⟨11, 232, 3, 759623, 2622276, 46301699750, 45438988808, 0⟩, ⟨11, 200, 1, 2622277, 6560000, 181751014255, 181668428516, 0⟩]
private def mask_g11_5_6 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375180, 59169500, 18791240, 11188592480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_6 : checkProfileCanon true 6 11 5 ivs_g11_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_6) (mask := mask_g11_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_6_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_7_11 : statsWU 277 77 38 = (373620, 58735820, 18711420, 11068029440) := groupStats_277_77_38
private def ivs_g11_5_7 : List AQInterval := [⟨11, 235, 3, 890694, 2789149, 34377888100, 33512689863, 0⟩, ⟨11, 201, 1, 2789150, 6560000, 168731390920, 168647258869, 0⟩]
private def mask_g11_5_7 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373620, 58735820, 18711420, 11068029440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_7 : checkProfileCanon true 7 11 5 ivs_g11_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_7) (mask := mask_g11_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_7_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_8_2 : statsWU 292 82 38 = (442260, 73377135, 23527530, 14579853795) := groupStats_292_82_38
private def ivs_g11_5_8 : List AQInterval := [⟨2, 245, 3, 1021765, 2569063, 141298621140, 139764760613, 0⟩, ⟨2, 245, 2, 2569064, 5218771, 198483206680, 197979789678, 0⟩, ⟨2, 255, 2, 5218772, 6560000, 0, 0, 0⟩]
private def mask_g11_5_8 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442260, 73377135, 23527530, 14579853795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_8 : checkProfileCanon true 8 11 5 ivs_g11_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_8) (mask := mask_g11_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_8_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_9_2 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) := groupStats_291_82_38
private def ivs_g11_5_9 : List AQInterval := [⟨2, 249, 3, 1152836, 2828244, 113346160643, 112090496824, 0⟩, ⟨2, 220, 1, 2828245, 6560000, 506485894595, 506160512749, 0⟩]
private def mask_g11_5_9 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440505, 72864675, 23432110, 14430215475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_9 : checkProfileCanon true 9 11 5 ivs_g11_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_9) (mask := mask_g11_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_9_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_10_2 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) := groupStats_290_82_38
private def ivs_g11_5_10 : List AQInterval := [⟨2, 252, 3, 1283907, 3032214, 85850187836, 84794357148, 0⟩, ⟨2, 218, 1, 3032215, 6560000, 482148487712, 481892259107, 0⟩]
private def mask_g11_5_10 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438750, 72353970, 23336690, 14281600320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_10 : checkProfileCanon true 10 11 5 ivs_g11_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_10) (mask := mask_g11_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_10_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_11_2 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) := groupStats_289_82_38
private def ivs_g11_5_11 : List AQInterval := [⟨2, 255, 3, 1414978, 3203040, 63735539452, 62729086006, 0⟩, ⟨2, 218, 1, 3203041, 6560000, 473829204645, 473597729017, 0⟩]
private def mask_g11_5_11 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436995, 71845020, 23241270, 14134004820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_11 : checkProfileCanon true 11 11 5 ivs_g11_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_11) (mask := mask_g11_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_11_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_12_2 : statsWU 288 82 38 = (435240, 71337825, 23145850, 13987425465) := groupStats_288_82_38
private def ivs_g11_5_12 : List AQInterval := [⟨2, 258, 3, 1546049, 3351712, 45144914939, 44266711220, 0⟩, ⟨2, 219, 1, 3351713, 6560000, 453674066572, 453437938666, 0⟩]
private def mask_g11_5_12 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435240, 71337825, 23145850, 13987425465)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_12 : checkProfileCanon true 12 11 5 ivs_g11_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_12) (mask := mask_g11_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_12_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_13_2 : statsWU 287 82 38 = (433485, 70832385, 23050430, 13841858745) := groupStats_287_82_38
private def ivs_g11_5_13 : List AQInterval := [⟨2, 260, 3, 1677120, 3485096, 20689462688, 19914233512, 0⟩, ⟨2, 220, 1, 3485097, 6560000, 453543685031, 453205000454, 0⟩]
private def mask_g11_5_13 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433485, 70832385, 23050430, 13841858745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_13 : checkProfileCanon true 13 11 5 ivs_g11_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_13) (mask := mask_g11_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_13_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_14_2 : statsWU 286 82 38 = (431730, 70328700, 22955010, 13697301150) := groupStats_286_82_38
private def ivs_g11_5_14 : List AQInterval := [⟨2, 263, 3, 1808191, 3608561, 5760633678, 5071176411, 0⟩, ⟨2, 222, 1, 3608562, 6560000, 438207341717, 437943749909, 0⟩]
private def mask_g11_5_14 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431730, 70328700, 22955010, 13697301150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_14 : checkProfileCanon true 14 11 5 ivs_g11_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_14) (mask := mask_g11_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_14_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_15_2 : statsWU 285 82 38 = (429975, 69826770, 22859590, 13553749170) := groupStats_285_82_38
private def ivs_g11_5_15 : List AQInterval := [⟨2, 267, 3, 1939262, 3665293, 4147050204, 3469205439, 0⟩, ⟨2, 260, 2, 3665294, 6490432, 82422071465, 81934809188, 0⟩, ⟨2, 269, 2, 6490433, 6560000, 0, 0, 0⟩]
private def mask_g11_5_15 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429975, 69826770, 22859590, 13553749170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_15 : checkProfileCanon true 15 11 5 ivs_g11_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_15) (mask := mask_g11_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_15_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_16_2 : statsWU 284 82 38 = (428220, 69326595, 22764170, 13411199295) := groupStats_284_82_38
private def ivs_g11_5_16 : List AQInterval := [⟨2, 268, 3, 2070333, 3589733, 0, 0, 0⟩, ⟨2, 258, 2, 3589734, 6221085, 101340891774, 100780898188, 0⟩, ⟨2, 266, 2, 6221086, 6560000, 0, 0, 0⟩]
private def mask_g11_5_16 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428220, 69326595, 22764170, 13411199295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_16 : checkProfileCanon true 16 11 5 ivs_g11_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_16) (mask := mask_g11_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_16_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_17_2 : statsWU 283 82 38 = (426465, 68828175, 22668750, 13269648015) := groupStats_283_82_38
private def ivs_g11_5_17 : List AQInterval := [⟨2, 264, 3, 2201404, 3349582, 0, 0, 0⟩, ⟨2, 252, 2, 3349583, 5515031, 146725515712, 145869883103, 0⟩, ⟨2, 259, 2, 5515032, 6560000, 0, 0, 0⟩]
private def mask_g11_5_17 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426465, 68828175, 22668750, 13269648015)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_17 : checkProfileCanon true 17 11 5 ivs_g11_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_17) (mask := mask_g11_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_17_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_18_0 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) := groupStats_287_89_42
private def ivs_g11_5_18 : List AQInterval := [⟨0, 273, 3, 2332475, 3925834, 31539640340, 30595623082, 0⟩, ⟨0, 263, 2, 3925835, 6560000, 88840999365, 88269101102, 0⟩]
private def mask_g11_5_18 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502584, 82946312, 28980366, 16259343008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_18 : checkProfileCanon true 18 11 5 ivs_g11_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_18) (mask := mask_g11_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_18_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_19_0 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) := groupStats_286_89_42
private def ivs_g11_5_19 : List AQInterval := [⟨0, 275, 3, 2463546, 4065571, 2127040221, 1315603021, 0⟩, ⟨0, 261, 2, 4065572, 6560000, 9980463717, 9501925033, 0⟩]
private def mask_g11_5_19 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500520, 82353944, 28858418, 16089333392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_19 : checkProfileCanon true 19 11 5 ivs_g11_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_19) (mask := mask_g11_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_19_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_20_0 : statsWU 285 89 42 = (498456, 81763640, 28736470, 15920506448) := groupStats_285_89_42
private def ivs_g11_5_20 : List AQInterval := [⟨0, 279, 3, 2594617, 4110418, 0, 0, 0⟩, ⟨0, 262, 2, 4110419, 6560000, 18586928510, 18104195202, 0⟩]
private def mask_g11_5_20 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498456, 81763640, 28736470, 15920506448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_20 : checkProfileCanon true 20 11 5 ivs_g11_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_20) (mask := mask_g11_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_20_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_21_0 : statsWU 284 89 42 = (496392, 81175400, 28614522, 15752858048) := groupStats_284_89_42
private def ivs_g11_5_21 : List AQInterval := [⟨0, 276, 3, 2725688, 3845376, 0, 0, 0⟩, ⟨0, 261, 2, 3845377, 6020169, 170358724824, 169472144814, 0⟩, ⟨0, 268, 2, 6020170, 6560000, 0, 0, 0⟩]
private def mask_g11_5_21 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496392, 81175400, 28614522, 15752858048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_21 : checkProfileCanon true 21 11 5 ivs_g11_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_21) (mask := mask_g11_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_21_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_22_0 : statsWU 283 89 42 = (494328, 80589224, 28492574, 15586384064) := groupStats_283_89_42
private theorem hst_g11_5_22_11 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_38
private def ivs_g11_5_22 : List AQInterval := [⟨0, 276, 3, 2856759, 3371845, 0, 0, 0⟩, ⟨11, 237, 2, 3371846, 4811233, 73147154580, 68936336460, 0⟩, ⟨11, 252, 2, 4811234, 6560000, 0, 0, 0⟩]
private def mask_g11_5_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494328, 80589224, 28492574, 15586384064)
  | 11 => (350220, 52417820, 17514120, 9361732640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_22 : checkProfileCanon true 22 11 5 ivs_g11_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_22) (mask := mask_g11_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_22_0.symm | inr hi => subst hi; exact hst_g11_5_22_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_23_14 : statsWU 251 68 31 = (265088, 37650096, 11682560, 6424386704) := groupStats_251_68_31
private def ivs_g11_5_23 : List AQInterval := [⟨14, 234, 2, 2987830, 5315435, 74451185331, 72637780569, 0⟩, ⟨14, 240, 2, 5315436, 6560000, 0, 0, 0⟩]
private def mask_g11_5_23 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265088, 37650096, 11682560, 6424386704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_23 : checkProfileCanon true 23 11 5 ivs_g11_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_23) (mask := mask_g11_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_23_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_24_14 : statsWU 250 68 31 = (263872, 37344880, 11627824, 6347777488) := groupStats_250_68_31
private def ivs_g11_5_24 : List AQInterval := [⟨14, 237, 2, 3118901, 5779593, 49064219992, 48573576736, 0⟩, ⟨14, 242, 2, 5779594, 6560000, 0, 0, 0⟩]
private def mask_g11_5_24 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263872, 37344880, 11627824, 6347777488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_24 : checkProfileCanon true 24 11 5 ivs_g11_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_24) (mask := mask_g11_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_24_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_25_14 : statsWU 249 68 31 = (262656, 37040880, 11573088, 6271777488) := groupStats_249_68_31
private def ivs_g11_5_25 : List AQInterval := [⟨14, 240, 2, 3249972, 5987541, 39342501934, 38928587403, 0⟩, ⟨14, 244, 2, 5987542, 6560000, 0, 0, 0⟩]
private def mask_g11_5_25 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262656, 37040880, 11573088, 6271777488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_25 : checkProfileCanon true 25 11 5 ivs_g11_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_25) (mask := mask_g11_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_25_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_26_14 : statsWU 248 68 31 = (261440, 36738096, 11518352, 6196384272) := groupStats_248_68_31
private def ivs_g11_5_26 : List AQInterval := [⟨14, 242, 2, 3381043, 6151049, 27970040760, 27615524172, 0⟩, ⟨14, 246, 2, 6151050, 6560000, 0, 0, 0⟩]
private def mask_g11_5_26 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261440, 36738096, 11518352, 6196384272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_26 : checkProfileCanon true 26 11 5 ivs_g11_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_26) (mask := mask_g11_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_26_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_27_14 : statsWU 247 68 31 = (260224, 36436528, 11463616, 6121595408) := groupStats_247_68_31
private def ivs_g11_5_27 : List AQInterval := [⟨14, 243, 2, 3512114, 6283125, 14165613060, 13818444990, 0⟩, ⟨14, 248, 2, 6283126, 6560000, 0, 0, 0⟩]
private def mask_g11_5_27 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260224, 36436528, 11463616, 6121595408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_27 : checkProfileCanon true 27 11 5 ivs_g11_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_27) (mask := mask_g11_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_27_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_28_14 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) := groupStats_246_68_31
private def ivs_g11_5_28 : List AQInterval := [⟨14, 244, 2, 3643185, 6390162, 1947252003, 1642161733, 0⟩, ⟨14, 249, 2, 6390163, 6560000, 0, 0, 0⟩]
private def mask_g11_5_28 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259008, 36136176, 11408880, 6047408464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_28 : checkProfileCanon true 28 11 5 ivs_g11_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_28) (mask := mask_g11_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_29_14 : statsWU 245 68 31 = (257792, 35837040, 11354144, 5973821008) := groupStats_245_68_31
private def ivs_g11_5_29 : List AQInterval := [⟨14, 247, 2, 3774256, 6460427, 410281042, 104674599, 0⟩, ⟨14, 250, 2, 6460428, 6560000, 0, 0, 0⟩]
private def mask_g11_5_29 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257792, 35837040, 11354144, 5973821008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_29 : checkProfileCanon true 29 11 5 ivs_g11_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_29) (mask := mask_g11_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_30_14 : statsWU 244 68 31 = (256576, 35539120, 11299408, 5900830608) := groupStats_244_68_31
private def ivs_g11_5_30 : List AQInterval := [⟨14, 249, 2, 3905327, 6400568, 0, 0, 0⟩, ⟨14, 254, 2, 6400569, 6560000, 0, 0, 0⟩]
private def mask_g11_5_30 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256576, 35539120, 11299408, 5900830608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_30 : checkProfileCanon true 30 11 5 ivs_g11_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_30) (mask := mask_g11_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_30_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_31_11 : statsWU 253 77 38 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_38
private def ivs_g11_5_31 : List AQInterval := [⟨11, 254, 2, 4036398, 5772578, 45526133901, 44030522136, 0⟩, ⟨11, 258, 2, 5772579, 6560000, 0, 0, 0⟩]
private def mask_g11_5_31 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_31 : checkProfileCanon true 31 11 5 ivs_g11_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_31) (mask := mask_g11_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_31_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_32_11 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_38
private def ivs_g11_5_32 : List AQInterval := [⟨11, 257, 2, 4167469, 6113974, 30183626961, 29636983999, 0⟩, ⟨11, 259, 2, 6113975, 6560000, 0, 0, 0⟩]
private def mask_g11_5_32 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_32 : checkProfileCanon true 32 11 5 ivs_g11_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_32) (mask := mask_g11_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_33_11 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_38
private def ivs_g11_5_33 : List AQInterval := [⟨11, 260, 2, 4298540, 6313077, 23404761855, 22743167132, 0⟩, ⟨11, 260, 2, 6313078, 6560000, 0, 0, 0⟩]
private def mask_g11_5_33 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_33 : checkProfileCanon true 33 11 5 ivs_g11_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_33) (mask := mask_g11_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_34_11 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_38
private def ivs_g11_5_34 : List AQInterval := [⟨11, 262, 2, 4429611, 6486225, 13843627592, 13241204031, 0⟩, ⟨11, 261, 2, 6486226, 6560000, 0, 0, 0⟩]
private def mask_g11_5_34 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_34 : checkProfileCanon true 34 11 5 ivs_g11_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_34) (mask := mask_g11_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_35_2 : statsWU 265 82 38 = (394875, 60156720, 20951190, 10888483320) := groupStats_265_82_38
private def ivs_g11_5_35 : List AQInterval := [⟨2, 271, 2, 4560682, 6211877, 93739259885, 92153623902, 0⟩, ⟨2, 269, 2, 6211878, 6560000, 0, 0, 0⟩]
private def mask_g11_5_35 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394875, 60156720, 20951190, 10888483320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_35 : checkProfileCanon true 35 11 5 ivs_g11_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_35) (mask := mask_g11_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_35_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_36_2 : statsWU 264 82 38 = (393120, 59691645, 20855770, 10765238445) := groupStats_264_82_38
private def ivs_g11_5_36 : List AQInterval := [⟨2, 273, 2, 4691753, 6560000, 55244128562, 54611712426, 0⟩]
private def mask_g11_5_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393120, 59691645, 20855770, 10765238445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_36 : checkProfileCanon true 36 11 5 ivs_g11_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_36) (mask := mask_g11_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_37_2 : statsWU 263 82 38 = (391365, 59228325, 20760350, 10642921965) := groupStats_263_82_38
private def ivs_g11_5_37 : List AQInterval := [⟨2, 272, 2, 4822824, 6560000, 23328062484, 22798616829, 0⟩]
private def mask_g11_5_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391365, 59228325, 20760350, 10642921965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_37 : checkProfileCanon true 37 11 5 ivs_g11_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_37) (mask := mask_g11_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_38_2 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) := groupStats_262_82_38
private def ivs_g11_5_38 : List AQInterval := [⟨2, 271, 2, 4953895, 6560000, 1771965232, 1325058887, 0⟩]
private def mask_g11_5_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389610, 58766760, 20664930, 10521530370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_38 : checkProfileCanon true 38 11 5 ivs_g11_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_38) (mask := mask_g11_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_39_2 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) := groupStats_261_82_38
private def ivs_g11_5_39 : List AQInterval := [⟨2, 272, 2, 5084966, 6560000, 0, 0, 0⟩]
private def mask_g11_5_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387855, 58306950, 20569510, 10401060150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_39 : checkProfileCanon true 39 11 5 ivs_g11_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_39) (mask := mask_g11_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_40_2 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) := groupStats_260_82_38
private def ivs_g11_5_40 : List AQInterval := [⟨2, 273, 2, 5216037, 6560000, 0, 0, 0⟩]
private def mask_g11_5_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386100, 57848895, 20474090, 10281507795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_40 : checkProfileCanon true 40 11 5 ivs_g11_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_40) (mask := mask_g11_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_41_2 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) := groupStats_259_82_38
private def ivs_g11_5_41 : List AQInterval := [⟨2, 274, 2, 5347108, 6560000, 0, 0, 0⟩]
private def mask_g11_5_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384345, 57392595, 20378670, 10162869795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_41 : checkProfileCanon true 41 11 5 ivs_g11_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_41) (mask := mask_g11_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_41_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_42_2 : statsWU 258 82 38 = (382590, 56938050, 20283250, 10045142640) := groupStats_258_82_38
private def ivs_g11_5_42 : List AQInterval := [⟨2, 276, 2, 5478179, 6560000, 0, 0, 0⟩]
private def mask_g11_5_42 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382590, 56938050, 20283250, 10045142640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_42 : checkProfileCanon true 42 11 5 ivs_g11_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_42) (mask := mask_g11_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_42_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_43_2 : statsWU 257 82 38 = (380835, 56485260, 20187830, 9928322820) := groupStats_257_82_38
private def ivs_g11_5_43 : List AQInterval := [⟨2, 277, 2, 5609250, 6560000, 0, 0, 0⟩]
private def mask_g11_5_43 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380835, 56485260, 20187830, 9928322820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_43 : checkProfileCanon true 43 11 5 ivs_g11_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_43) (mask := mask_g11_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_43_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_44_2 : statsWU 256 82 38 = (379080, 56034225, 20092410, 9812406825) := groupStats_256_82_38
private def ivs_g11_5_44 : List AQInterval := [⟨2, 281, 2, 5740321, 6560000, 0, 0, 0⟩]
private def mask_g11_5_44 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (379080, 56034225, 20092410, 9812406825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_44 : checkProfileCanon true 44 11 5 ivs_g11_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_44) (mask := mask_g11_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_44_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_45_0 : statsWU 260 89 42 = (446856, 67676840, 25687770, 12072126848) := groupStats_260_89_42
private def ivs_g11_5_45 : List AQInterval := [⟨0, 277, 2, 5871392, 6560000, 0, 0, 0⟩]
private def mask_g11_5_45 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446856, 67676840, 25687770, 12072126848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_45 : checkProfileCanon true 45 11 5 ivs_g11_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_45) (mask := mask_g11_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_45_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_46_0 : statsWU 259 89 42 = (444792, 67140200, 25565822, 11932600448) := groupStats_259_89_42
private def ivs_g11_5_46 : List AQInterval := [⟨0, 279, 2, 6002463, 6560000, 0, 0, 0⟩]
private def mask_g11_5_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444792, 67140200, 25565822, 11932600448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_46 : checkProfileCanon true 46 11 5 ivs_g11_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_46) (mask := mask_g11_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_46_0.symm)
    (by decide +kernel)

theorem groupHi_11_5_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 11 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g11_5_6, hpr_g11_5_6⟩
  | 7 => exact ⟨ivs_g11_5_7, hpr_g11_5_7⟩
  | 8 => exact ⟨ivs_g11_5_8, hpr_g11_5_8⟩
  | 9 => exact ⟨ivs_g11_5_9, hpr_g11_5_9⟩
  | 10 => exact ⟨ivs_g11_5_10, hpr_g11_5_10⟩
  | 11 => exact ⟨ivs_g11_5_11, hpr_g11_5_11⟩
  | 12 => exact ⟨ivs_g11_5_12, hpr_g11_5_12⟩
  | 13 => exact ⟨ivs_g11_5_13, hpr_g11_5_13⟩
  | 14 => exact ⟨ivs_g11_5_14, hpr_g11_5_14⟩
  | 15 => exact ⟨ivs_g11_5_15, hpr_g11_5_15⟩
  | 16 => exact ⟨ivs_g11_5_16, hpr_g11_5_16⟩
  | 17 => exact ⟨ivs_g11_5_17, hpr_g11_5_17⟩
  | 18 => exact ⟨ivs_g11_5_18, hpr_g11_5_18⟩
  | 19 => exact ⟨ivs_g11_5_19, hpr_g11_5_19⟩
  | 20 => exact ⟨ivs_g11_5_20, hpr_g11_5_20⟩
  | 21 => exact ⟨ivs_g11_5_21, hpr_g11_5_21⟩
  | 22 => exact ⟨ivs_g11_5_22, hpr_g11_5_22⟩
  | 23 => exact ⟨ivs_g11_5_23, hpr_g11_5_23⟩
  | 24 => exact ⟨ivs_g11_5_24, hpr_g11_5_24⟩
  | 25 => exact ⟨ivs_g11_5_25, hpr_g11_5_25⟩
  | 26 => exact ⟨ivs_g11_5_26, hpr_g11_5_26⟩
  | 27 => exact ⟨ivs_g11_5_27, hpr_g11_5_27⟩
  | 28 => exact ⟨ivs_g11_5_28, hpr_g11_5_28⟩
  | 29 => exact ⟨ivs_g11_5_29, hpr_g11_5_29⟩
  | 30 => exact ⟨ivs_g11_5_30, hpr_g11_5_30⟩
  | 31 => exact ⟨ivs_g11_5_31, hpr_g11_5_31⟩
  | 32 => exact ⟨ivs_g11_5_32, hpr_g11_5_32⟩
  | 33 => exact ⟨ivs_g11_5_33, hpr_g11_5_33⟩
  | 34 => exact ⟨ivs_g11_5_34, hpr_g11_5_34⟩
  | 35 => exact ⟨ivs_g11_5_35, hpr_g11_5_35⟩
  | 36 => exact ⟨ivs_g11_5_36, hpr_g11_5_36⟩
  | 37 => exact ⟨ivs_g11_5_37, hpr_g11_5_37⟩
  | 38 => exact ⟨ivs_g11_5_38, hpr_g11_5_38⟩
  | 39 => exact ⟨ivs_g11_5_39, hpr_g11_5_39⟩
  | 40 => exact ⟨ivs_g11_5_40, hpr_g11_5_40⟩
  | 41 => exact ⟨ivs_g11_5_41, hpr_g11_5_41⟩
  | 42 => exact ⟨ivs_g11_5_42, hpr_g11_5_42⟩
  | 43 => exact ⟨ivs_g11_5_43, hpr_g11_5_43⟩
  | 44 => exact ⟨ivs_g11_5_44, hpr_g11_5_44⟩
  | 45 => exact ⟨ivs_g11_5_45, hpr_g11_5_45⟩
  | 46 => exact ⟨ivs_g11_5_46, hpr_g11_5_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
