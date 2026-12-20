import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup41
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

private abbrev pB_g2_1_0 := baseRank_69_31
private abbrev pT_g2_1_0 := tailRank_69_31
private theorem hpT_g2_1_0 : buildWUTables 69 31 = (pB_g2_1_0, pT_g2_1_0) := rank_eq_69_31
private abbrev pB_g2_1_14 := baseRank_77_35
private abbrev pT_g2_1_14 := tailRank_77_35
private theorem hpT_g2_1_14 : buildWUTables 77 35 = (pB_g2_1_14, pT_g2_1_14) := rank_eq_77_35
private def pTbl_g2_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g2_1_0, pT_g2_1_0)
  | 14 => (pB_g2_1_14, pT_g2_1_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_12_0 : statsWU 179 69 31 = (181584, 19251856, 8020880, 2380592864) := groupStats_179_69_31
private def ivs_g2_1_12 : List AQInterval := [⟨0, 189, 6, 1576279, 2504927, 33919613250, 32623599633, 0⟩, ⟨0, 154, 2, 2504928, 6950000, 0, 0, 0⟩]
private def mask_g2_1_12 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (181584, 19251856, 8020880, 2380592864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_12 : checkProfileCanon true 12 2 1 ivs_g2_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_12) (mask := mask_g2_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_12_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_13_0 : statsWU 178 69 31 = (180336, 19028464, 7963936, 2340605696) := groupStats_178_69_31
private def ivs_g2_1_13 : List AQInterval := [⟨0, 200, 6, 1707350, 2807148, 19055243979, 18487183983, 0⟩, ⟨0, 155, 2, 2807149, 6950000, 0, 0, 0⟩]
private def mask_g2_1_13 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (180336, 19028464, 7963936, 2340605696)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_13 : checkProfileCanon true 13 2 1 ivs_g2_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_13) (mask := mask_g2_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_13_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_14_0 : statsWU 177 69 31 = (179088, 18806320, 7906992, 2301064064) := groupStats_177_69_31
private def ivs_g2_1_14 : List AQInterval := [⟨0, 189, 5, 1838421, 3080267, 41126601333, 40481588464, 0⟩, ⟨0, 156, 2, 3080268, 6950000, 0, 0, 0⟩]
private def mask_g2_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (179088, 18806320, 7906992, 2301064064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_14 : checkProfileCanon true 14 2 1 ivs_g2_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_14) (mask := mask_g2_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_15_0 : statsWU 176 69 31 = (177840, 18585424, 7850048, 2261965472) := groupStats_176_69_31
private def ivs_g2_1_15 : List AQInterval := [⟨0, 197, 5, 1969492, 3340217, 29001189053, 28370885839, 0⟩, ⟨0, 208, 3, 3340218, 6950000, 0, 0, 0⟩]
private def mask_g2_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (177840, 18585424, 7850048, 2261965472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_15 : checkProfileCanon true 15 2 1 ivs_g2_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_15) (mask := mask_g2_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_16_0 : statsWU 175 69 31 = (176592, 18365776, 7793104, 2223307424) := groupStats_175_69_31
private def ivs_g2_1_16 : List AQInterval := [⟨0, 203, 5, 2100563, 3540591, 13961616619, 13473800756, 0⟩, ⟨0, 209, 3, 3540592, 6950000, 0, 0, 0⟩]
private def mask_g2_1_16 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (176592, 18365776, 7793104, 2223307424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_16 : checkProfileCanon true 16 2 1 ivs_g2_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_16) (mask := mask_g2_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_16_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_17_0 : statsWU 174 69 31 = (175344, 18147376, 7736160, 2185087424) := groupStats_174_69_31
private def ivs_g2_1_17 : List AQInterval := [⟨0, 186, 4, 2231634, 3856227, 36813023849, 36065683208, 0⟩, ⟨0, 211, 3, 3856228, 6950000, 0, 0, 0⟩]
private def mask_g2_1_17 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (175344, 18147376, 7736160, 2185087424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_17 : checkProfileCanon true 17 2 1 ivs_g2_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_17) (mask := mask_g2_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_17_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_18_0 : statsWU 173 69 31 = (174096, 17930224, 7679216, 2147302976) := groupStats_173_69_31
private def ivs_g2_1_18 : List AQInterval := [⟨0, 192, 4, 2362705, 4109368, 25209369438, 24554094473, 0⟩, ⟨0, 212, 3, 4109369, 6950000, 0, 0, 0⟩]
private def mask_g2_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (174096, 17930224, 7679216, 2147302976)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_18 : checkProfileCanon true 18 2 1 ivs_g2_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_18) (mask := mask_g2_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_19_0 : statsWU 172 69 31 = (172848, 17714320, 7622272, 2109951584) := groupStats_172_69_31
private def ivs_g2_1_19 : List AQInterval := [⟨0, 198, 4, 2493776, 4312113, 21568179170, 21070499853, 0⟩, ⟨0, 214, 3, 4312114, 6950000, 0, 0, 0⟩]
private def mask_g2_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (172848, 17714320, 7622272, 2109951584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_19 : checkProfileCanon true 19 2 1 ivs_g2_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_19) (mask := mask_g2_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_20_0 : statsWU 171 69 31 = (171600, 17499664, 7565328, 2073030752) := groupStats_171_69_31
private def ivs_g2_1_20 : List AQInterval := [⟨0, 176, 3, 2624847, 4668683, 58910651954, 58047036259, 0⟩, ⟨0, 215, 3, 4668684, 6950000, 0, 0, 0⟩]
private def mask_g2_1_20 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (171600, 17499664, 7565328, 2073030752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_20 : checkProfileCanon true 20 2 1 ivs_g2_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_20) (mask := mask_g2_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_20_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_21_0 : statsWU 170 69 31 = (170352, 17286256, 7508384, 2036537984) := groupStats_170_69_31
private def ivs_g2_1_21 : List AQInterval := [⟨0, 181, 3, 2755918, 4955394, 48886646896, 48524127472, 0⟩, ⟨0, 216, 3, 4955395, 6950000, 0, 0, 0⟩]
private def mask_g2_1_21 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170352, 17286256, 7508384, 2036537984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_21 : checkProfileCanon true 21 2 1 ivs_g2_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_21) (mask := mask_g2_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_21_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_22_0 : statsWU 169 69 31 = (169104, 17074096, 7451440, 2000470784) := groupStats_169_69_31
private def ivs_g2_1_22 : List AQInterval := [⟨0, 186, 3, 2886989, 5209523, 42644088433, 42276965523, 0⟩, ⟨0, 217, 3, 5209524, 6950000, 0, 0, 0⟩]
private def mask_g2_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169104, 17074096, 7451440, 2000470784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_22 : checkProfileCanon true 22 2 1 ivs_g2_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_22) (mask := mask_g2_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_23_0 : statsWU 168 69 31 = (167856, 16863184, 7394496, 1964826656) := groupStats_168_69_31
private def ivs_g2_1_23 : List AQInterval := [⟨0, 191, 3, 3018060, 5437494, 39011916918, 38513876743, 0⟩, ⟨0, 218, 3, 5437495, 6950000, 0, 0, 0⟩]
private def mask_g2_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167856, 16863184, 7394496, 1964826656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_23 : checkProfileCanon true 23 2 1 ivs_g2_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_23) (mask := mask_g2_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_24_0 : statsWU 167 69 31 = (166608, 16653520, 7337552, 1929603104) := groupStats_167_69_31
private def ivs_g2_1_24 : List AQInterval := [⟨0, 194, 3, 3149131, 5643699, 23777982320, 23453801938, 0⟩, ⟨0, 219, 3, 5643700, 6950000, 0, 0, 0⟩]
private def mask_g2_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166608, 16653520, 7337552, 1929603104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_24 : checkProfileCanon true 24 2 1 ivs_g2_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_24) (mask := mask_g2_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_25_0 : statsWU 166 69 31 = (165360, 16445104, 7280608, 1894797632) := groupStats_166_69_31
private def ivs_g2_1_25 : List AQInterval := [⟨0, 162, 2, 3280202, 6099062, 66614949255, 66210075949, 0⟩, ⟨0, 220, 3, 6099063, 6950000, 0, 0, 0⟩]
private def mask_g2_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165360, 16445104, 7280608, 1894797632)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_25 : checkProfileCanon true 25 2 1 ivs_g2_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_25) (mask := mask_g2_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_26_0 : statsWU 165 69 31 = (164112, 16237936, 7223664, 1860407744) := groupStats_165_69_31
private def ivs_g2_1_26 : List AQInterval := [⟨0, 167, 2, 3411273, 6454721, 65587599044, 65175918269, 0⟩, ⟨0, 226, 3, 6454722, 6950000, 0, 0, 0⟩]
private def mask_g2_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164112, 16237936, 7223664, 1860407744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_26 : checkProfileCanon true 26 2 1 ivs_g2_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_26) (mask := mask_g2_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_27_0 : statsWU 164 69 31 = (162864, 16032016, 7166720, 1826430944) := groupStats_164_69_31
private def ivs_g2_1_27 : List AQInterval := [⟨0, 171, 2, 3542344, 6760876, 60512632357, 60185349628, 0⟩, ⟨0, 231, 3, 6760877, 6950000, 0, 0, 0⟩]
private def mask_g2_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162864, 16032016, 7166720, 1826430944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_27 : checkProfileCanon true 27 2 1 ivs_g2_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_27) (mask := mask_g2_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_28_0 : statsWU 163 69 31 = (161616, 15827344, 7109776, 1792864736) := groupStats_163_69_31
private def ivs_g2_1_28 : List AQInterval := [⟨0, 171, 2, 3673415, 6950000, 33372963177, 33188435350, 0⟩]
private def mask_g2_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161616, 15827344, 7109776, 1792864736)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_28 : checkProfileCanon true 28 2 1 ivs_g2_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_28) (mask := mask_g2_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_29_0 : statsWU 162 69 31 = (160368, 15623920, 7052832, 1759706624) := groupStats_162_69_31
private def ivs_g2_1_29 : List AQInterval := [⟨0, 168, 2, 3804486, 6950000, 1835172812, 1703579296, 0⟩]
private def mask_g2_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160368, 15623920, 7052832, 1759706624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_29 : checkProfileCanon true 29 2 1 ivs_g2_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_29) (mask := mask_g2_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_30_0 : statsWU 161 69 31 = (159120, 15421744, 6995888, 1726954112) := groupStats_161_69_31
private def ivs_g2_1_30 : List AQInterval := [⟨0, 169, 2, 3935557, 6950000, 0, 0, 0⟩]
private def mask_g2_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159120, 15421744, 6995888, 1726954112)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_30 : checkProfileCanon true 30 2 1 ivs_g2_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_30) (mask := mask_g2_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_31_0 : statsWU 160 69 31 = (157872, 15220816, 6938944, 1694604704) := groupStats_160_69_31
private def ivs_g2_1_31 : List AQInterval := [⟨0, 170, 2, 4066628, 6950000, 0, 0, 0⟩]
private def mask_g2_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157872, 15220816, 6938944, 1694604704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_31 : checkProfileCanon true 31 2 1 ivs_g2_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_31) (mask := mask_g2_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_32_14 : statsWU 242 77 35 = (316566, 44195658, 15733284, 7314678744) := groupStats_242_77_35
private def ivs_g2_1_32 : List AQInterval := [⟨14, 275, 4, 4197699, 5131282, 0, 0, 0⟩, ⟨14, 266, 3, 5131283, 6950000, 0, 0, 0⟩]
private def mask_g2_1_32 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (316566, 44195658, 15733284, 7314678744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_32 : checkProfileCanon true 32 2 1 ivs_g2_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_32) (mask := mask_g2_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_32_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_33_14 : statsWU 241 77 35 = (315018, 43821042, 15654366, 7224021672) := groupStats_241_77_35
private def ivs_g2_1_33 : List AQInterval := [⟨14, 277, 4, 4328770, 5150510, 0, 0, 0⟩, ⟨14, 266, 3, 5150511, 6950000, 0, 0, 0⟩]
private def mask_g2_1_33 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (315018, 43821042, 15654366, 7224021672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_33 : checkProfileCanon true 33 2 1 ivs_g2_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_33) (mask := mask_g2_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_33_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_34_0 : statsWU 157 69 31 = (154128, 14625520, 6768112, 1599950144) := groupStats_157_69_31
private def ivs_g2_1_34 : List AQInterval := [⟨0, 172, 2, 4459841, 6950000, 0, 0, 0⟩]
private def mask_g2_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154128, 14625520, 6768112, 1599950144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_34 : checkProfileCanon true 34 2 1 ivs_g2_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_34) (mask := mask_g2_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_35_0 : statsWU 156 69 31 = (152880, 14429584, 6711168, 1569188192) := groupStats_156_69_31
private def ivs_g2_1_35 : List AQInterval := [⟨0, 173, 2, 4590912, 6950000, 0, 0, 0⟩]
private def mask_g2_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152880, 14429584, 6711168, 1569188192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_35 : checkProfileCanon true 35 2 1 ivs_g2_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_35) (mask := mask_g2_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_36_0 : statsWU 155 69 31 = (151632, 14234896, 6654224, 1538816864) := groupStats_155_69_31
private def ivs_g2_1_36 : List AQInterval := [⟨0, 173, 2, 4721983, 6950000, 0, 0, 0⟩]
private def mask_g2_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151632, 14234896, 6654224, 1538816864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_36 : checkProfileCanon true 36 2 1 ivs_g2_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_36) (mask := mask_g2_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_37_14 : statsWU 237 77 35 = (308826, 42338058, 15338694, 6868839264) := groupStats_237_77_35
private def ivs_g2_1_37 : List AQInterval := [⟨14, 262, 3, 4853054, 6311816, 45048336412, 44624648352, 0⟩, ⟨14, 283, 3, 6311817, 6950000, 0, 0, 0⟩]
private def mask_g2_1_37 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (308826, 42338058, 15338694, 6868839264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_37 : checkProfileCanon true 37 2 1 ivs_g2_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_37) (mask := mask_g2_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_37_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_38_14 : statsWU 236 77 35 = (307278, 41971182, 15259776, 6781889652) := groupStats_236_77_35
private def ivs_g2_1_38 : List AQInterval := [⟨14, 266, 3, 4984125, 6556170, 32369548937, 31891802746, 0⟩, ⟨14, 287, 3, 6556171, 6950000, 0, 0, 0⟩]
private def mask_g2_1_38 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (307278, 41971182, 15259776, 6781889652)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_38 : checkProfileCanon true 38 2 1 ivs_g2_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_38) (mask := mask_g2_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_38_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_39_14 : statsWU 235 77 35 = (305730, 41605854, 15180858, 6695672244) := groupStats_235_77_35
private def ivs_g2_1_39 : List AQInterval := [⟨14, 270, 3, 5115196, 6789012, 21200897177, 20799461760, 0⟩, ⟨14, 291, 3, 6789013, 6950000, 0, 0, 0⟩]
private def mask_g2_1_39 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (305730, 41605854, 15180858, 6695672244)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_39 : checkProfileCanon true 39 2 1 ivs_g2_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_39) (mask := mask_g2_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_39_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_40_14 : statsWU 234 77 35 = (304182, 41242074, 15101940, 6610183944) := groupStats_234_77_35
private def ivs_g2_1_40 : List AQInterval := [⟨14, 273, 3, 5246267, 6950000, 6262126930, 5837638278, 0⟩]
private def mask_g2_1_40 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (304182, 41242074, 15101940, 6610183944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_40 : checkProfileCanon true 40 2 1 ivs_g2_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_40) (mask := mask_g2_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_40_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_41_14 : statsWU 233 77 35 = (302634, 40879842, 15023022, 6525421656) := groupStats_233_77_35
private def ivs_g2_1_41 : List AQInterval := [⟨14, 274, 3, 5377338, 6950000, 0, 0, 0⟩]
private def mask_g2_1_41 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (302634, 40879842, 15023022, 6525421656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_41 : checkProfileCanon true 41 2 1 ivs_g2_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_41) (mask := mask_g2_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_41_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_42_14 : statsWU 232 77 35 = (301086, 40519158, 14944104, 6441382284) := groupStats_232_77_35
private def ivs_g2_1_42 : List AQInterval := [⟨14, 275, 3, 5508409, 6950000, 0, 0, 0⟩]
private def mask_g2_1_42 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (301086, 40519158, 14944104, 6441382284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_42 : checkProfileCanon true 42 2 1 ivs_g2_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_42) (mask := mask_g2_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_42_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_43_14 : statsWU 231 77 35 = (299538, 40160022, 14865186, 6358062732) := groupStats_231_77_35
private def ivs_g2_1_43 : List AQInterval := [⟨14, 276, 3, 5639480, 6950000, 0, 0, 0⟩]
private def mask_g2_1_43 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (299538, 40160022, 14865186, 6358062732)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_43 : checkProfileCanon true 43 2 1 ivs_g2_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_43) (mask := mask_g2_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_43_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_44_14 : statsWU 230 77 35 = (297990, 39802434, 14786268, 6275459904) := groupStats_230_77_35
private def ivs_g2_1_44 : List AQInterval := [⟨14, 277, 3, 5770551, 6950000, 0, 0, 0⟩]
private def mask_g2_1_44 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (297990, 39802434, 14786268, 6275459904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_44 : checkProfileCanon true 44 2 1 ivs_g2_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_44) (mask := mask_g2_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_44_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_45_14 : statsWU 229 77 35 = (296442, 39446394, 14707350, 6193570704) := groupStats_229_77_35
private def ivs_g2_1_45 : List AQInterval := [⟨14, 279, 3, 5901622, 6950000, 0, 0, 0⟩]
private def mask_g2_1_45 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (296442, 39446394, 14707350, 6193570704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_45 : checkProfileCanon true 45 2 1 ivs_g2_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_45) (mask := mask_g2_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_45_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_46_14 : statsWU 228 77 35 = (294894, 39091902, 14628432, 6112392036) := groupStats_228_77_35
private def ivs_g2_1_46 : List AQInterval := [⟨14, 280, 3, 6032693, 6950000, 0, 0, 0⟩]
private def mask_g2_1_46 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (294894, 39091902, 14628432, 6112392036)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_46 : checkProfileCanon true 46 2 1 ivs_g2_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_46) (mask := mask_g2_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_46_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_47_14 : statsWU 227 77 35 = (293346, 38738958, 14549514, 6031920804) := groupStats_227_77_35
private def ivs_g2_1_47 : List AQInterval := [⟨14, 246, 2, 6163764, 6950000, 54636827914, 54315941871, 0⟩]
private def mask_g2_1_47 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (293346, 38738958, 14549514, 6031920804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_47 : checkProfileCanon true 47 2 1 ivs_g2_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_47) (mask := mask_g2_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_47_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_48_14 : statsWU 226 77 35 = (291798, 38387562, 14470596, 5952153912) := groupStats_226_77_35
private def ivs_g2_1_48 : List AQInterval := [⟨14, 248, 2, 6294835, 6950000, 37805201642, 37515553672, 0⟩]
private def mask_g2_1_48 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291798, 38387562, 14470596, 5952153912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_48 : checkProfileCanon true 48 2 1 ivs_g2_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_48) (mask := mask_g2_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_48_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_49_14 : statsWU 225 77 35 = (290250, 38037714, 14391678, 5873088264) := groupStats_225_77_35
private def ivs_g2_1_49 : List AQInterval := [⟨14, 249, 2, 6425906, 6950000, 17483787420, 17232179447, 0⟩]
private def mask_g2_1_49 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290250, 38037714, 14391678, 5873088264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_49 : checkProfileCanon true 49 2 1 ivs_g2_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_49) (mask := mask_g2_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_49_14.symm)
    (by decide +kernel)

private theorem hst_g2_1_50_14 : statsWU 224 77 35 = (288702, 37689414, 14312760, 5794720764) := groupStats_224_77_35
private def ivs_g2_1_50 : List AQInterval := [⟨14, 251, 2, 6556977, 6950000, 5386968505, 5156524562, 0⟩]
private def mask_g2_1_50 (i : Nat) : Bool := (i == 14)
private def pSt_g2_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (288702, 37689414, 14312760, 5794720764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_50 : checkProfileCanon true 50 2 1 ivs_g2_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_50) (mask := mask_g2_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_14.symm)
    (by intro i hi; unfold mask_g2_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_50_14.symm)
    (by decide +kernel)

theorem groupHi_2_1_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 50) (hok : 12 ≤ d) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g2_1_12, hpr_g2_1_12⟩
  | 13 => exact ⟨ivs_g2_1_13, hpr_g2_1_13⟩
  | 14 => exact ⟨ivs_g2_1_14, hpr_g2_1_14⟩
  | 15 => exact ⟨ivs_g2_1_15, hpr_g2_1_15⟩
  | 16 => exact ⟨ivs_g2_1_16, hpr_g2_1_16⟩
  | 17 => exact ⟨ivs_g2_1_17, hpr_g2_1_17⟩
  | 18 => exact ⟨ivs_g2_1_18, hpr_g2_1_18⟩
  | 19 => exact ⟨ivs_g2_1_19, hpr_g2_1_19⟩
  | 20 => exact ⟨ivs_g2_1_20, hpr_g2_1_20⟩
  | 21 => exact ⟨ivs_g2_1_21, hpr_g2_1_21⟩
  | 22 => exact ⟨ivs_g2_1_22, hpr_g2_1_22⟩
  | 23 => exact ⟨ivs_g2_1_23, hpr_g2_1_23⟩
  | 24 => exact ⟨ivs_g2_1_24, hpr_g2_1_24⟩
  | 25 => exact ⟨ivs_g2_1_25, hpr_g2_1_25⟩
  | 26 => exact ⟨ivs_g2_1_26, hpr_g2_1_26⟩
  | 27 => exact ⟨ivs_g2_1_27, hpr_g2_1_27⟩
  | 28 => exact ⟨ivs_g2_1_28, hpr_g2_1_28⟩
  | 29 => exact ⟨ivs_g2_1_29, hpr_g2_1_29⟩
  | 30 => exact ⟨ivs_g2_1_30, hpr_g2_1_30⟩
  | 31 => exact ⟨ivs_g2_1_31, hpr_g2_1_31⟩
  | 32 => exact ⟨ivs_g2_1_32, hpr_g2_1_32⟩
  | 33 => exact ⟨ivs_g2_1_33, hpr_g2_1_33⟩
  | 34 => exact ⟨ivs_g2_1_34, hpr_g2_1_34⟩
  | 35 => exact ⟨ivs_g2_1_35, hpr_g2_1_35⟩
  | 36 => exact ⟨ivs_g2_1_36, hpr_g2_1_36⟩
  | 37 => exact ⟨ivs_g2_1_37, hpr_g2_1_37⟩
  | 38 => exact ⟨ivs_g2_1_38, hpr_g2_1_38⟩
  | 39 => exact ⟨ivs_g2_1_39, hpr_g2_1_39⟩
  | 40 => exact ⟨ivs_g2_1_40, hpr_g2_1_40⟩
  | 41 => exact ⟨ivs_g2_1_41, hpr_g2_1_41⟩
  | 42 => exact ⟨ivs_g2_1_42, hpr_g2_1_42⟩
  | 43 => exact ⟨ivs_g2_1_43, hpr_g2_1_43⟩
  | 44 => exact ⟨ivs_g2_1_44, hpr_g2_1_44⟩
  | 45 => exact ⟨ivs_g2_1_45, hpr_g2_1_45⟩
  | 46 => exact ⟨ivs_g2_1_46, hpr_g2_1_46⟩
  | 47 => exact ⟨ivs_g2_1_47, hpr_g2_1_47⟩
  | 48 => exact ⟨ivs_g2_1_48, hpr_g2_1_48⟩
  | 49 => exact ⟨ivs_g2_1_49, hpr_g2_1_49⟩
  | 50 => exact ⟨ivs_g2_1_50, hpr_g2_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
