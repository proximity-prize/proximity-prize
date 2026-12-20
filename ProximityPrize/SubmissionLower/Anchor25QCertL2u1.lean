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
private def pTbl_g2_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g2_1_0, pT_g2_1_0)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_12_0 : statsWU 179 69 31 = (181584, 19251856, 8020880, 2380592864) := groupStats_179_69_31
private def ivs_g2_1_12 : List AQInterval := [⟨0, 207, 7, 1575450, 1796844, 1037993564, 420183743, 0⟩, ⟨0, 204, 6, 1796845, 2090582, 6893581820, 6312549693, 0⟩, ⟨0, 201, 5, 2090583, 2472053, 7984182687, 7504082891, 0⟩, ⟨0, 147, 1, 2472054, 6000000, 32513269134, 32702625771, 0⟩]
private def mask_g2_1_12 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (181584, 19251856, 8020880, 2380592864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_12 : checkProfileCanon false 12 2 1 ivs_g2_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_12) (mask := mask_g2_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_12_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_13_0 : statsWU 178 69 31 = (180336, 19028464, 7963936, 2340605696) := groupStats_178_69_31
private def ivs_g2_1_13 : List AQInterval := [⟨0, 202, 6, 1706521, 1991929, 24411830581, 23437586550, 0⟩, ⟨0, 198, 5, 1991930, 2331337, 28284980077, 27630978284, 0⟩, ⟨0, 194, 4, 2331338, 2814883, 40709545530, 40199397383, 0⟩, ⟨0, 177, 2, 2814884, 6000000, 0, 0, 0⟩]
private def mask_g2_1_13 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (180336, 19028464, 7963936, 2340605696)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_13 : checkProfileCanon false 13 2 1 ivs_g2_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_13) (mask := mask_g2_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_13_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_14_0 : statsWU 177 69 31 = (179088, 18806320, 7906992, 2301064064) := groupStats_177_69_31
private def ivs_g2_1_14 : List AQInterval := [⟨0, 209, 6, 1837592, 2186360, 10474843262, 9889575158, 0⟩, ⟨0, 205, 5, 2186361, 2589184, 8912496354, 8430233764, 0⟩, ⟨0, 168, 2, 2589185, 3561474, 150514645959, 150215124125, 0⟩, ⟨0, 179, 2, 3561475, 6000000, 0, 0, 0⟩]
private def mask_g2_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (179088, 18806320, 7906992, 2301064064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_14 : checkProfileCanon false 14 2 1 ivs_g2_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_14) (mask := mask_g2_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_15_0 : statsWU 176 69 31 = (177840, 18585424, 7850048, 2261965472) := groupStats_176_69_31
private def ivs_g2_1_15 : List AQInterval := [⟨0, 198, 5, 1968663, 2311926, 29566296718, 28930576192, 0⟩, ⟨0, 193, 4, 2311927, 2737151, 46984765957, 46382192970, 0⟩, ⟨0, 170, 2, 2737152, 3766013, 139022401040, 138741445056, 0⟩, ⟨0, 225, 3, 3766014, 6000000, 0, 0, 0⟩]
private def mask_g2_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (177840, 18585424, 7850048, 2261965472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_15 : checkProfileCanon false 15 2 1 ivs_g2_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_15) (mask := mask_g2_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_16_0 : statsWU 175 69 31 = (176592, 18365776, 7793104, 2223307424) := groupStats_175_69_31
private def ivs_g2_1_16 : List AQInterval := [⟨0, 204, 5, 2099734, 2530503, 15004599528, 14513723106, 0⟩, ⟨0, 200, 4, 2530504, 3061340, 31691770132, 31161064162, 0⟩, ⟨0, 152, 1, 3061341, 6000000, 127348514362, 127275048064, 0⟩]
private def mask_g2_1_16 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (176592, 18365776, 7793104, 2223307424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_16 : checkProfileCanon false 16 2 1 ivs_g2_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_16) (mask := mask_g2_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_16_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_17_0 : statsWU 174 69 31 = (175344, 18147376, 7736160, 2185087424) := groupStats_174_69_31
private def ivs_g2_1_17 : List AQInterval := [⟨0, 210, 5, 2230805, 2718685, 7569442936, 6807914219, 0⟩, ⟨0, 205, 4, 2718686, 3315396, 7047038724, 6658009876, 0⟩, ⟨0, 150, 1, 3315397, 6000000, 80041459429, 80081217370, 0⟩]
private def mask_g2_1_17 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (175344, 18147376, 7736160, 2185087424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_17 : checkProfileCanon false 17 2 1 ivs_g2_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_17) (mask := mask_g2_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_17_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_18_0 : statsWU 173 69 31 = (174096, 17930224, 7679216, 2147302976) := groupStats_173_69_31
private def ivs_g2_1_18 : List AQInterval := [⟨0, 216, 5, 2361876, 2866830, 6927060802, 6448183588, 0⟩, ⟨0, 189, 3, 2866831, 3486878, 63615235508, 63055534756, 0⟩, ⟨0, 150, 1, 3486879, 6000000, 103823553375, 103866408883, 0⟩]
private def mask_g2_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (174096, 17930224, 7679216, 2147302976)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_18 : checkProfileCanon false 18 2 1 ivs_g2_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_18) (mask := mask_g2_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_19_0 : statsWU 172 69 31 = (172848, 17714320, 7622272, 2109951584) := groupStats_172_69_31
private def ivs_g2_1_19 : List AQInterval := [⟨0, 201, 4, 2492947, 3051729, 39511873944, 39000344410, 0⟩, ⟨0, 193, 3, 3051730, 3795939, 39322877367, 38939527425, 0⟩, ⟨0, 185, 2, 3795940, 6000000, 0, 0, 0⟩]
private def mask_g2_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (172848, 17714320, 7622272, 2109951584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_19 : checkProfileCanon false 19 2 1 ivs_g2_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_19) (mask := mask_g2_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_20_0 : statsWU 171 69 31 = (171600, 17499664, 7565328, 2073030752) := groupStats_171_69_31
private def ivs_g2_1_20 : List AQInterval := [⟨0, 205, 4, 2624018, 3249598, 21782449614, 21294420763, 0⟩, ⟨0, 198, 3, 3249599, 4086159, 31045118953, 30700127774, 0⟩, ⟨0, 186, 2, 4086160, 6000000, 0, 0, 0⟩]
private def mask_g2_1_20 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (171600, 17499664, 7565328, 2073030752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_20 : checkProfileCanon false 20 2 1 ivs_g2_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_20) (mask := mask_g2_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_20_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_21_0 : statsWU 170 69 31 = (170352, 17286256, 7508384, 2036537984) := groupStats_170_69_31
private def ivs_g2_1_21 : List AQInterval := [⟨0, 210, 4, 2755089, 3437941, 16215750573, 15631794343, 0⟩, ⟨0, 202, 3, 3437942, 4334995, 16208463411, 15863100464, 0⟩, ⟨0, 188, 2, 4334996, 6000000, 0, 0, 0⟩]
private def mask_g2_1_21 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170352, 17286256, 7508384, 2036537984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_21 : checkProfileCanon false 21 2 1 ivs_g2_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_21) (mask := mask_g2_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_21_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_22_0 : statsWU 169 69 31 = (169104, 17074096, 7451440, 2000470784) := groupStats_169_69_31
private def ivs_g2_1_22 : List AQInterval := [⟨0, 214, 4, 2886160, 3606744, 3959125199, 3579649671, 0⟩, ⟨0, 180, 2, 3606745, 4676470, 79990085882, 79726437159, 0⟩, ⟨0, 189, 2, 4676471, 6000000, 0, 0, 0⟩]
private def mask_g2_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169104, 17074096, 7451440, 2000470784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_22 : checkProfileCanon false 22 2 1 ivs_g2_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_22) (mask := mask_g2_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_23_0 : statsWU 168 69 31 = (167856, 16863184, 7394496, 1964826656) := groupStats_168_69_31
private def ivs_g2_1_23 : List AQInterval := [⟨0, 218, 4, 3017231, 3734726, 0, 0, 0⟩, ⟨0, 182, 2, 3734727, 4866797, 71963343680, 71707365189, 0⟩, ⟨0, 190, 2, 4866798, 6000000, 0, 0, 0⟩]
private def mask_g2_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167856, 16863184, 7394496, 1964826656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_23 : checkProfileCanon false 23 2 1 ivs_g2_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_23) (mask := mask_g2_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_24_0 : statsWU 167 69 31 = (166608, 16653520, 7337552, 1929603104) := groupStats_167_69_31
private def ivs_g2_1_24 : List AQInterval := [⟨0, 197, 3, 3148302, 3944407, 44609218004, 44181132388, 0⟩, ⟨0, 186, 2, 3944408, 5227022, 62638863431, 62375313456, 0⟩, ⟨0, 191, 2, 5227023, 6000000, 0, 0, 0⟩]
private def mask_g2_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166608, 16653520, 7337552, 1929603104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_24 : checkProfileCanon false 24 2 1 ivs_g2_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_24) (mask := mask_g2_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_25_0 : statsWU 166 69 31 = (165360, 16445104, 7280608, 1894797632) := groupStats_166_69_31
private def ivs_g2_1_25 : List AQInterval := [⟨0, 201, 3, 3279373, 4168377, 36982817424, 36572723003, 0⟩, ⟨0, 189, 2, 4168378, 5576242, 40996501217, 40774708902, 0⟩, ⟨0, 191, 2, 5576243, 6000000, 0, 0, 0⟩]
private def mask_g2_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165360, 16445104, 7280608, 1894797632)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_25 : checkProfileCanon false 25 2 1 ivs_g2_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_25) (mask := mask_g2_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_26_0 : statsWU 165 69 31 = (164112, 16237936, 7223664, 1860407744) := groupStats_165_69_31
private def ivs_g2_1_26 : List AQInterval := [⟨0, 204, 3, 3410444, 4363824, 23362858675, 23015988722, 0⟩, ⟨0, 159, 1, 4363825, 6000000, 126992266269, 126863927088, 0⟩]
private def mask_g2_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164112, 16237936, 7223664, 1860407744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_26 : checkProfileCanon false 26 2 1 ivs_g2_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_26) (mask := mask_g2_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_27_0 : statsWU 164 69 31 = (162864, 16032016, 7166720, 1826430944) := groupStats_164_69_31
private def ivs_g2_1_27 : List AQInterval := [⟨0, 208, 3, 3541515, 4558402, 18992693918, 18580104219, 0⟩, ⟨0, 193, 2, 4558403, 6000000, 0, 0, 0⟩]
private def mask_g2_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162864, 16032016, 7166720, 1826430944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_27 : checkProfileCanon false 27 2 1 ivs_g2_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_27) (mask := mask_g2_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_28_0 : statsWU 163 69 31 = (161616, 15827344, 7109776, 1792864736) := groupStats_163_69_31
private def ivs_g2_1_28 : List AQInterval := [⟨0, 211, 3, 3672586, 4727705, 8843561045, 8486564833, 0⟩, ⟨0, 193, 2, 4727706, 6000000, 0, 0, 0⟩]
private def mask_g2_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161616, 15827344, 7109776, 1792864736)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_28 : checkProfileCanon false 28 2 1 ivs_g2_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_28) (mask := mask_g2_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_29_0 : statsWU 162 69 31 = (160368, 15623920, 7052832, 1759706624) := groupStats_162_69_31
private def ivs_g2_1_29 : List AQInterval := [⟨0, 214, 3, 3803657, 4885579, 0, 0, 0⟩, ⟨0, 193, 2, 4885580, 6000000, 0, 0, 0⟩]
private def mask_g2_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160368, 15623920, 7052832, 1759706624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_29 : checkProfileCanon false 29 2 1 ivs_g2_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_29) (mask := mask_g2_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_30_0 : statsWU 161 69 31 = (159120, 15421744, 6995888, 1726954112) := groupStats_161_69_31
private def ivs_g2_1_30 : List AQInterval := [⟨0, 218, 3, 3934728, 5032356, 0, 0, 0⟩, ⟨0, 193, 2, 5032357, 6000000, 0, 0, 0⟩]
private def mask_g2_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159120, 15421744, 6995888, 1726954112)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_30 : checkProfileCanon false 30 2 1 ivs_g2_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_30) (mask := mask_g2_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_31_0 : statsWU 160 69 31 = (157872, 15220816, 6938944, 1694604704) := groupStats_160_69_31
private def ivs_g2_1_31 : List AQInterval := [⟨0, 187, 2, 4065799, 5224807, 59653628048, 59226202357, 0⟩, ⟨0, 193, 2, 5224808, 6000000, 0, 0, 0⟩]
private def mask_g2_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157872, 15220816, 6938944, 1694604704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_31 : checkProfileCanon false 31 2 1 ivs_g2_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_31) (mask := mask_g2_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_32_0 : statsWU 159 69 31 = (156624, 15021136, 6882000, 1662655904) := groupStats_159_69_31
private def ivs_g2_1_32 : List AQInterval := [⟨0, 190, 2, 4196870, 5478846, 53879425791, 53523313468, 0⟩, ⟨0, 193, 2, 5478847, 6000000, 0, 0, 0⟩]
private def mask_g2_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156624, 15021136, 6882000, 1662655904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_32 : checkProfileCanon false 32 2 1 ivs_g2_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_32) (mask := mask_g2_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_33_0 : statsWU 158 69 31 = (155376, 14822704, 6825056, 1631105216) := groupStats_158_69_31
private def ivs_g2_1_33 : List AQInterval := [⟨0, 192, 2, 4327941, 5713711, 40181687528, 39916758800, 0⟩, ⟨0, 193, 2, 5713712, 6000000, 0, 0, 0⟩]
private def mask_g2_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155376, 14822704, 6825056, 1631105216)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_33 : checkProfileCanon false 33 2 1 ivs_g2_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_33) (mask := mask_g2_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_34_0 : statsWU 157 69 31 = (154128, 14625520, 6768112, 1599950144) := groupStats_157_69_31
private def ivs_g2_1_34 : List AQInterval := [⟨0, 195, 2, 4459012, 5936270, 36624860071, 36335360521, 0⟩, ⟨0, 193, 2, 5936271, 6000000, 0, 0, 0⟩]
private def mask_g2_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154128, 14625520, 6768112, 1599950144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_34 : checkProfileCanon false 34 2 1 ivs_g2_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_34) (mask := mask_g2_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_35_0 : statsWU 156 69 31 = (152880, 14429584, 6711168, 1569188192) := groupStats_156_69_31
private def ivs_g2_1_35 : List AQInterval := [⟨0, 193, 2, 4590083, 6000000, 1031621259, 842370541, 0⟩]
private def mask_g2_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152880, 14429584, 6711168, 1569188192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_35 : checkProfileCanon false 35 2 1 ivs_g2_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_35) (mask := mask_g2_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_36_0 : statsWU 155 69 31 = (151632, 14234896, 6654224, 1538816864) := groupStats_155_69_31
private def ivs_g2_1_36 : List AQInterval := [⟨0, 194, 2, 4721154, 6000000, 0, 0, 0⟩]
private def mask_g2_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151632, 14234896, 6654224, 1538816864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_36 : checkProfileCanon false 36 2 1 ivs_g2_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_36) (mask := mask_g2_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_37_0 : statsWU 154 69 31 = (150384, 14041456, 6597280, 1508833664) := groupStats_154_69_31
private def ivs_g2_1_37 : List AQInterval := [⟨0, 194, 2, 4852225, 6000000, 0, 0, 0⟩]
private def mask_g2_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150384, 14041456, 6597280, 1508833664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_37 : checkProfileCanon false 37 2 1 ivs_g2_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_37) (mask := mask_g2_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_38_0 : statsWU 153 69 31 = (149136, 13849264, 6540336, 1479236096) := groupStats_153_69_31
private def ivs_g2_1_38 : List AQInterval := [⟨0, 194, 2, 4983296, 6000000, 0, 0, 0⟩]
private def mask_g2_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149136, 13849264, 6540336, 1479236096)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_38 : checkProfileCanon false 38 2 1 ivs_g2_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_38) (mask := mask_g2_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_39_0 : statsWU 152 69 31 = (147888, 13658320, 6483392, 1450021664) := groupStats_152_69_31
private def ivs_g2_1_39 : List AQInterval := [⟨0, 194, 2, 5114367, 6000000, 0, 0, 0⟩]
private def mask_g2_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147888, 13658320, 6483392, 1450021664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_39 : checkProfileCanon false 39 2 1 ivs_g2_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_39) (mask := mask_g2_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_40_0 : statsWU 151 69 31 = (146640, 13468624, 6426448, 1421187872) := groupStats_151_69_31
private def ivs_g2_1_40 : List AQInterval := [⟨0, 194, 2, 5245438, 6000000, 0, 0, 0⟩]
private def mask_g2_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146640, 13468624, 6426448, 1421187872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_40 : checkProfileCanon false 40 2 1 ivs_g2_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_40) (mask := mask_g2_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_41_0 : statsWU 150 69 31 = (145392, 13280176, 6369504, 1392732224) := groupStats_150_69_31
private def ivs_g2_1_41 : List AQInterval := [⟨0, 194, 2, 5376509, 6000000, 0, 0, 0⟩]
private def mask_g2_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145392, 13280176, 6369504, 1392732224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_41 : checkProfileCanon false 41 2 1 ivs_g2_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_41) (mask := mask_g2_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_41_0.symm)
    (by decide +kernel)

theorem groupLo_2_1_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 41) (hok : 12 ≤ d) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 2 1 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
