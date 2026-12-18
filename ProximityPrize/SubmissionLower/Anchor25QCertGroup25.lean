import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB178, yT178)
  | 3 => (yB216, yT216)
  | 4 => (yB249, yT249)
  | 8 => (yB275, yT275)
  | 12 => (yB205, yT205)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_9_1_8_0 : statsWU 222 66 32 = (219450, 27868610, 9393560, 4220362300) := by decide +kernel
private theorem hst_Hi_9_1_8_3 : statsWU 208 60 32 = (172019, 20393381, 6699255, 2890715869) := by decide +kernel
private theorem hst_Hi_9_1_8_4 : statsWU 202 54 28 = (137984, 15748012, 4842936, 2162464668) := by decide +kernel
private def ivs_Hi_9_1_8 : List AQInterval := [⟨3,180,3,1028759,1412312,8774512236,8578547478,0⟩,⟨3,182,3,1412313,1569171,0,0,0⟩,⟨0,195,3,1569172,1781682,19713919535,19478257159,0⟩,⟨0,199,3,1781683,2025001,13338915285,13103252909,0⟩,⟨0,203,3,2025002,2289706,0,0,0⟩,⟨0,207,3,2289707,2456270,0,0,0⟩,⟨4,181,2,2456271,2823077,14840741766,14734294950,0⟩,⟨4,185,2,2823078,3206108,7784741766,7680162438,0⟩,⟨0,169,0,3206109,4770000,0,0,0⟩]
private def mask_Hi_9_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219450, 27868610, 9393560, 4220362300)
  | 3 => (172019, 20393381, 6699255, 2890715869)
  | 4 => (137984, 15748012, 4842936, 2162464668)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_8 : checkProfileFor 0 true 8 9 1 ivs_Hi_9_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_8) (mask := mask_Hi_9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Hi_9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_8_3.symm | inr hi => subst hi; exact hst_Hi_9_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_9_0 : statsWU 221 66 32 = (218295, 27612200, 9342949, 4163439280) := by decide +kernel
private theorem hst_Hi_9_1_9_3 : statsWU 207 60 32 = (171058, 20193493, 6660970, 2849139165) := by decide +kernel
private theorem hst_Hi_9_1_9_4 : statsWU 201 54 28 = (137200, 15589644, 4814838, 2130474332) := by decide +kernel
private theorem hst_Hi_9_1_9_8 : statsWU 186 49 24 = (105625, 11081850, 3362450, 1400800050) := by decide +kernel
private def ivs_Hi_9_1_9 : List AQInterval := [⟨3,182,3,1159830,1541510,2795515857,2602571078,0⟩,⟨0,195,3,1541511,1773775,19664419535,19428770260,0⟩,⟨0,198,3,1773776,1973856,12783919535,12550091299,0⟩,⟨0,202,3,1973857,2234931,0,0,0⟩,⟨0,206,3,2234932,2412435,0,0,0⟩,⟨8,170,2,2412436,2775998,5000797609,4919124784,0⟩,⟨4,184,2,2775999,3137209,7375243845,7271598261,0⟩,⟨0,203,2,3137210,3709835,39241117291,39078795901,0⟩,⟨0,170,0,3709836,4770000,0,0,0⟩]
private def mask_Hi_9_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218295, 27612200, 9342949, 4163439280)
  | 3 => (171058, 20193493, 6660970, 2849139165)
  | 4 => (137200, 15589644, 4814838, 2130474332)
  | 8 => (105625, 11081850, 3362450, 1400800050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_9 : checkProfileFor 0 true 9 9 1 ivs_Hi_9_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_9) (mask := mask_Hi_9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_9_4.symm | inr hi => subst hi; exact hst_Hi_9_1_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_10_0 : statsWU 220 66 32 = (217140, 27356945, 9292338, 4107027925) := by decide +kernel
private theorem hst_Hi_9_1_10_3 : statsWU 206 60 32 = (170097, 19994566, 6622685, 2807961276) := by decide +kernel
private theorem hst_Hi_9_1_10_4 : statsWU 200 54 28 = (136416, 15432060, 4786740, 2098799948) := by decide +kernel
private def ivs_Hi_9_1_10 : List AQInterval := [⟨3,185,3,1290901,1647497,0,0,0⟩,⟨0,196,3,1647498,1864680,11780428082,11550258598,0⟩,⟨0,200,3,1864681,2107763,5358923801,5128754317,0⟩,⟨0,204,3,2107764,2321045,0,0,0⟩,⟨0,208,3,2321046,2473883,0,0,0⟩,⟨4,181,2,2473884,2805565,14840741766,14734294950,0⟩,⟨4,185,2,2805566,3190285,7784741766,7680162438,0⟩,⟨3,193,2,3190286,3575123,12364188230,12237143069,0⟩,⟨0,169,0,3575124,4770000,0,0,0⟩]
private def mask_Hi_9_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217140, 27356945, 9292338, 4107027925)
  | 3 => (170097, 19994566, 6622685, 2807961276)
  | 4 => (136416, 15432060, 4786740, 2098799948)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_10 : checkProfileFor 0 true 10 9 1 ivs_Hi_9_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_10) (mask := mask_Hi_9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Hi_9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_10_3.symm | inr hi => subst hi; exact hst_Hi_9_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_11_0 : statsWU 219 66 32 = (215985, 27102845, 9241727, 4051125925) := by decide +kernel
private theorem hst_Hi_9_1_11_3 : statsWU 205 60 32 = (169136, 19796600, 6584400, 2767180280) := by decide +kernel
private theorem hst_Hi_9_1_11_4 : statsWU 199 54 28 = (135632, 15275260, 4758642, 2067439948) := by decide +kernel
private theorem hst_Hi_9_1_11_8 : statsWU 184 49 24 = (104325, 10840700, 3320200, 1356066400) := by decide +kernel
private def ivs_Hi_9_1_11 : List AQInterval := [⟨3,187,3,1421972,1657471,0,0,0⟩,⟨0,196,3,1657472,1856550,11744428082,11514268126,0⟩,⟨0,200,3,1856551,2100844,5322923801,5092763845,0⟩,⟨0,204,3,2100845,2313997,0,0,0⟩,⟨0,208,3,2313998,2465720,0,0,0⟩,⟨8,170,2,2465721,2760708,5000797609,4919124784,0⟩,⟨4,184,2,2760709,3121369,7375243845,7271598261,0⟩,⟨3,193,2,3121370,3564125,12364188230,12237143069,0⟩,⟨0,208,2,3564126,4117435,29770114442,29609168657,0⟩,⟨0,170,0,4117436,4770000,0,0,0⟩]
private def mask_Hi_9_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215985, 27102845, 9241727, 4051125925)
  | 3 => (169136, 19796600, 6584400, 2767180280)
  | 4 => (135632, 15275260, 4758642, 2067439948)
  | 8 => (104325, 10840700, 3320200, 1356066400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_11 : checkProfileFor 0 true 11 9 1 ivs_Hi_9_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_11) (mask := mask_Hi_9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_11_4.symm | inr hi => subst hi; exact hst_Hi_9_1_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_12_0 : statsWU 218 66 32 = (214830, 26849900, 9191116, 3995730970) := by decide +kernel
private theorem hst_Hi_9_1_12_3 : statsWU 204 60 32 = (168175, 19599595, 6546115, 2726794255) := by decide +kernel
private theorem hst_Hi_9_1_12_4 : statsWU 198 54 28 = (134848, 15119244, 4730544, 2036392764) := by decide +kernel
private theorem hst_Hi_9_1_12_8 : statsWU 183 49 24 = (103675, 10721100, 3299075, 1334060000) := by decide +kernel
private def ivs_Hi_9_1_12 : List AQInterval := [⟨0,199,3,1553043,1914301,21165902641,20923149051,0⟩,⟨0,201,3,1914302,2139766,5739919535,5507955611,0⟩,⟨0,205,3,2139767,2349745,0,0,0⟩,⟨0,208,3,2349746,2457549,0,0,0⟩,⟨8,170,2,2457550,2753256,5000797609,4919124784,0⟩,⟨4,184,2,2753257,3113622,7375243845,7271598261,0⟩,⟨3,193,2,3113623,3555707,12364188230,12237143069,0⟩,⟨0,208,2,3555708,4069197,29770114442,29609168657,0⟩,⟨0,169,0,4069198,4770000,0,0,0⟩]
private def mask_Hi_9_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214830, 26849900, 9191116, 3995730970)
  | 3 => (168175, 19599595, 6546115, 2726794255)
  | 4 => (134848, 15119244, 4730544, 2036392764)
  | 8 => (103675, 10721100, 3299075, 1334060000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_12 : checkProfileFor 0 true 12 9 1 ivs_Hi_9_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_12) (mask := mask_Hi_9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_12_4.symm | inr hi => subst hi; exact hst_Hi_9_1_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_13_0 : statsWU 217 66 32 = (213675, 26598110, 9140505, 3940840750) := by decide +kernel
private theorem hst_Hi_9_1_13_3 : statsWU 203 60 32 = (167214, 19403551, 6507830, 2686801279) := by decide +kernel
private theorem hst_Hi_9_1_13_4 : statsWU 197 54 28 = (134064, 14964012, 4702446, 2005656828) := by decide +kernel
private theorem hst_Hi_9_1_13_8 : statsWU 182 49 24 = (103025, 10602150, 3277950, 1312292150) := by decide +kernel
private def ivs_Hi_9_1_13 : List AQInterval := [⟨0,201,3,1684114,2066648,13796406837,13557269520,0⟩,⟨0,203,3,2066649,2253753,0,0,0⟩,⟨0,207,3,2253754,2418116,0,0,0⟩,⟨8,170,2,2418117,2745932,5000797609,4919124784,0⟩,⟨4,184,2,2745933,3105990,7375243845,7271598261,0⟩,⟨3,192,2,3105991,3480575,11741690698,11615790088,0⟩,⟨3,197,2,3480576,3924614,3715188230,3590432171,0⟩,⟨0,212,2,3924615,4454982,19375114442,19216919867,0⟩,⟨0,170,0,4454983,4770000,0,0,0⟩]
private def mask_Hi_9_1_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213675, 26598110, 9140505, 3940840750)
  | 3 => (167214, 19403551, 6507830, 2686801279)
  | 4 => (134064, 14964012, 4702446, 2005656828)
  | 8 => (103025, 10602150, 3277950, 1312292150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_13 : checkProfileFor 0 true 13 9 1 ivs_Hi_9_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_13) (mask := mask_Hi_9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_13_4.symm | inr hi => subst hi; exact hst_Hi_9_1_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_14_0 : statsWU 216 66 32 = (212520, 26347475, 9089894, 3886452955) := by decide +kernel
private theorem hst_Hi_9_1_14_3 : statsWU 202 60 32 = (166253, 19208468, 6469545, 2647199430) := by decide +kernel
private theorem hst_Hi_9_1_14_4 : statsWU 196 54 28 = (133280, 14809564, 4674348, 1975230572) := by decide +kernel
private theorem hst_Hi_9_1_14_8 : statsWU 181 49 24 = (102375, 10483850, 3256825, 1290761550) := by decide +kernel
private def ivs_Hi_9_1_14 : List AQInterval := [⟨0,203,3,1815185,2205604,6428411052,6192897154,0⟩,⟨0,206,3,2205605,2372371,0,0,0⟩,⟨8,169,2,2372372,2677258,4703799361,4622900686,0⟩,⟨4,183,2,2677259,2970371,11312741766,11207228694,0⟩,⟨4,187,2,2970372,3339385,4256741766,4153096182,0⟩,⟨3,195,2,3339386,3731371,8039688230,7913787620,0⟩,⟨3,200,2,3731372,4148251,25185770,0,0⟩,⟨0,168,0,4148252,4770000,0,0,0⟩]
private def mask_Hi_9_1_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212520, 26347475, 9089894, 3886452955)
  | 3 => (166253, 19208468, 6469545, 2647199430)
  | 4 => (133280, 14809564, 4674348, 1975230572)
  | 8 => (102375, 10483850, 3256825, 1290761550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_14 : checkProfileFor 0 true 14 9 1 ivs_Hi_9_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_14) (mask := mask_Hi_9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_14_4.symm | inr hi => subst hi; exact hst_Hi_9_1_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_15_0 : statsWU 215 66 32 = (211365, 26097995, 9039283, 3832565275) := by decide +kernel
private theorem hst_Hi_9_1_15_3 : statsWU 201 60 32 = (165292, 19014346, 6431260, 2607986786) := by decide +kernel
private theorem hst_Hi_9_1_15_4 : statsWU 195 54 28 = (132496, 14655900, 4646250, 1945112428) := by decide +kernel
private theorem hst_Hi_9_1_15_8 : statsWU 180 49 24 = (101725, 10366200, 3235700, 1269466900) := by decide +kernel
private def ivs_Hi_9_1_15 : List AQInterval := [⟨0,206,3,1946256,2284272,7490398465,7249606452,0⟩,⟨0,207,3,2284273,2398805,0,0,0⟩,⟨8,169,2,2398806,2669344,4703799361,4622900686,0⟩,⟨4,183,2,2669345,2962207,11312741766,11207228694,0⟩,⟨4,187,2,2962208,3331985,4256741766,4153096182,0⟩,⟨3,195,2,3331986,3723520,8039688230,7913787620,0⟩,⟨3,200,2,3723521,4140356,25185770,0,0⟩,⟨0,214,2,4140357,4678939,7147120150,6994427995,0⟩,⟨0,169,0,4678940,4770000,0,0,0⟩]
private def mask_Hi_9_1_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211365, 26097995, 9039283, 3832565275)
  | 3 => (165292, 19014346, 6431260, 2607986786)
  | 4 => (132496, 14655900, 4646250, 1945112428)
  | 8 => (101725, 10366200, 3235700, 1269466900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_15 : checkProfileFor 0 true 15 9 1 ivs_Hi_9_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_15) (mask := mask_Hi_9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_15_4.symm | inr hi => subst hi; exact hst_Hi_9_1_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_16_0 : statsWU 214 66 32 = (210210, 25849670, 8988672, 3779175400) := by decide +kernel
private theorem hst_Hi_9_1_16_3 : statsWU 200 60 32 = (164331, 18821185, 6392975, 2569161425) := by decide +kernel
private theorem hst_Hi_9_1_16_4 : statsWU 194 54 28 = (131712, 14503020, 4618152, 1915300828) := by decide +kernel
private theorem hst_Hi_9_1_16_8 : statsWU 179 49 24 = (101075, 10249200, 3214575, 1248406900) := by decide +kernel
private def ivs_Hi_9_1_16 : List AQInterval := [⟨0,208,3,2077327,2418200,150902641,0,0⟩,⟨8,170,2,2418201,2723271,5000797609,4919124784,0⟩,⟨4,184,2,2723272,3081818,7375243845,7271598261,0⟩,⟨4,188,2,3081819,3439357,319243845,217465749,0⟩,⟨3,196,2,3439358,3839481,3092690698,2969079190,0⟩,⟨0,211,2,3839482,4340550,18451117291,18294298321,0⟩,⟨0,216,2,4340551,4770000,1949620150,1798303600,0⟩]
private def mask_Hi_9_1_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210210, 25849670, 8988672, 3779175400)
  | 3 => (164331, 18821185, 6392975, 2569161425)
  | 4 => (131712, 14503020, 4618152, 1915300828)
  | 8 => (101075, 10249200, 3214575, 1248406900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_16 : checkProfileFor 0 true 16 9 1 ivs_Hi_9_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_16) (mask := mask_Hi_9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_16_4.symm | inr hi => subst hi; exact hst_Hi_9_1_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_17_0 : statsWU 213 66 32 = (209055, 25602500, 8938061, 3726281020) := by decide +kernel
private theorem hst_Hi_9_1_17_3 : statsWU 199 60 32 = (163370, 18628985, 6354690, 2530721425) := by decide +kernel
private theorem hst_Hi_9_1_17_4 : statsWU 193 54 28 = (130928, 14350924, 4590054, 1885794204) := by decide +kernel
private theorem hst_Hi_9_1_17_8 : statsWU 178 49 24 = (100425, 10132850, 3193450, 1227580250) := by decide +kernel
private def ivs_Hi_9_1_17 : List AQInterval := [⟨0,210,3,2208398,2426961,0,0,0⟩,⟨8,170,2,2426962,2715420,4999297609,4917625181,0⟩,⟨4,184,2,2715421,3073656,7375243845,7271598261,0⟩,⟨4,188,2,3073657,3431956,319243845,217465749,0⟩,⟨3,196,2,3431957,3831596,3092690698,2969079190,0⟩,⟨0,210,2,3831597,4265563,17542120150,17386676785,0⟩,⟨0,215,2,4265564,4723461,8056117291,7902049531,0⟩,⟨0,168,0,4723462,4770000,0,0,0⟩]
private def mask_Hi_9_1_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209055, 25602500, 8938061, 3726281020)
  | 3 => (163370, 18628985, 6354690, 2530721425)
  | 4 => (130928, 14350924, 4590054, 1885794204)
  | 8 => (100425, 10132850, 3193450, 1227580250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_17 : checkProfileFor 0 true 17 9 1 ivs_Hi_9_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_17) (mask := mask_Hi_9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_17_4.symm | inr hi => subst hi; exact hst_Hi_9_1_17_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_18_0 : statsWU 212 66 32 = (207900, 25356485, 8887450, 3673879825) := by decide +kernel
private theorem hst_Hi_9_1_18_3 : statsWU 198 60 32 = (162409, 18437746, 6316405, 2492664864) := by decide +kernel
private theorem hst_Hi_9_1_18_4 : statsWU 192 54 28 = (130144, 14199612, 4561956, 1856590988) := by decide +kernel
private theorem hst_Hi_9_1_18_8 : statsWU 177 49 24 = (99775, 10017150, 3172325, 1206985650) := by decide +kernel
private def ivs_Hi_9_1_18 : List AQInterval := [⟨0,213,3,2339469,2437664,0,0,0⟩,⟨8,170,2,2437665,2707756,4994797609,4913126372,0⟩,⟨4,184,2,2707757,3065626,7375243845,7271598261,0⟩,⟨4,188,2,3065627,3424671,319243845,217465749,0⟩,⟨3,196,2,3424672,3823816,3092690698,2969079190,0⟩,⟨0,210,2,3823817,4256335,17542120150,17386676785,0⟩,⟨0,215,2,4256336,4715938,8056117291,7902049531,0⟩,⟨0,221,2,4715939,4770000,0,0,0⟩]
private def mask_Hi_9_1_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207900, 25356485, 8887450, 3673879825)
  | 3 => (162409, 18437746, 6316405, 2492664864)
  | 4 => (130144, 14199612, 4561956, 1856590988)
  | 8 => (99775, 10017150, 3172325, 1206985650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_18 : checkProfileFor 0 true 18 9 1 ivs_Hi_9_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_18) (mask := mask_Hi_9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Hi_9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_18_4.symm | inr hi => subst hi; exact hst_Hi_9_1_18_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_19_0 : statsWU 211 66 32 = (206745, 25111625, 8836839, 3621969505) := by decide +kernel
private theorem hst_Hi_9_1_19_3 : statsWU 197 60 32 = (161448, 18247468, 6278120, 2454989820) := by decide +kernel
private theorem hst_Hi_9_1_19_4 : statsWU 191 54 28 = (129360, 14049084, 4533858, 1827689612) := by decide +kernel
private theorem hst_Hi_9_1_19_8 : statsWU 176 49 24 = (99125, 9902100, 3151200, 1186621800) := by decide +kernel
private theorem hst_Hi_9_1_19_12 : statsWU 191 62 30 = (164703, 18194737, 6603186, 2379739087) := by decide +kernel
private def ivs_Hi_9_1_19 : List AQInterval := [⟨8,172,2,2470540,2802784,5566294121,5483086891,0⟩,⟨4,185,2,2802785,3120333,7778741766,7674164026,0⟩,⟨4,188,2,3120334,3416823,319243845,217465749,0⟩,⟨3,196,2,3416824,3815482,3091190698,2967579587,0⟩,⟨12,196,2,3815483,4220778,1105190778,982137055,0⟩,⟨0,215,2,4220779,4708501,8056117291,7902049531,0⟩,⟨0,221,2,4708502,4770000,0,0,0⟩]
private def mask_Hi_9_1_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Hi_9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206745, 25111625, 8836839, 3621969505)
  | 3 => (161448, 18247468, 6278120, 2454989820)
  | 4 => (129360, 14049084, 4533858, 1827689612)
  | 8 => (99125, 9902100, 3151200, 1186621800)
  | 12 => (164703, 18194737, 6603186, 2379739087)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_19 : checkProfileFor 0 true 19 9 1 ivs_Hi_9_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_19) (mask := mask_Hi_9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_275.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Hi_9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_19_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_19_8.symm | inr hi => subst hi; exact hst_Hi_9_1_19_12.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_20_0 : statsWU 210 66 32 = (205590, 24867920, 8786228, 3570547750) := by decide +kernel
private theorem hst_Hi_9_1_20_3 : statsWU 196 60 32 = (160487, 18058151, 6239835, 2417694371) := by decide +kernel
private theorem hst_Hi_9_1_20_4 : statsWU 190 54 28 = (128576, 13899340, 4505760, 1799088508) := by decide +kernel
private def ivs_Hi_9_1_20 : List AQInterval := [⟨4,184,2,2601611,2979323,11678739693,11572306772,0⟩,⟨4,187,2,2979324,3293671,4250741766,4147097770,0⟩,⟨3,195,2,3293672,3681906,8009688230,7883795560,0⟩,⟨3,199,2,3681907,4039098,0,0,0⟩,⟨0,213,2,4039099,4507837,13247617291,13092175514,0⟩,⟨0,218,2,4507838,4770000,0,0,0⟩]
private def mask_Hi_9_1_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205590, 24867920, 8786228, 3570547750)
  | 3 => (160487, 18058151, 6239835, 2417694371)
  | 4 => (128576, 13899340, 4505760, 1799088508)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_20 : checkProfileFor 0 true 20 9 1 ivs_Hi_9_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_20) (mask := mask_Hi_9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Hi_9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_20_3.symm | inr hi => subst hi; exact hst_Hi_9_1_20_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_21_0 : statsWU 209 66 32 = (204435, 24625370, 8735617, 3519612250) := by decide +kernel
private theorem hst_Hi_9_1_21_3 : statsWU 195 60 32 = (159526, 17869795, 6201550, 2380776595) := by decide +kernel
private theorem hst_Hi_9_1_21_4 : statsWU 189 54 28 = (127792, 13750380, 4477662, 1770786108) := by decide +kernel
private def ivs_Hi_9_1_21 : List AQInterval := [⟨4,185,2,2732682,3105119,7754741766,7650170378,0⟩,⟨4,188,2,3105120,3400912,317743845,215966146,0⟩,⟨3,196,2,3400913,3732951,8590185770,8463162841,0⟩,⟨3,200,2,3732952,4093843,0,0,0⟩,⟨0,213,2,4093844,4500017,13238617291,13083177896,0⟩,⟨0,218,2,4500018,4770000,0,0,0⟩]
private def mask_Hi_9_1_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204435, 24625370, 8735617, 3519612250)
  | 3 => (159526, 17869795, 6201550, 2380776595)
  | 4 => (127792, 13750380, 4477662, 1770786108)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_21 : checkProfileFor 0 true 21 9 1 ivs_Hi_9_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_21) (mask := mask_Hi_9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Hi_9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_21_3.symm | inr hi => subst hi; exact hst_Hi_9_1_21_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_22_0 : statsWU 208 66 32 = (203280, 24383975, 8685006, 3469160695) := by decide +kernel
private theorem hst_Hi_9_1_22_3 : statsWU 194 60 32 = (158565, 17682400, 6163265, 2344234570) := by decide +kernel
private theorem hst_Hi_9_1_22_4 : statsWU 188 54 28 = (127008, 13602204, 4449564, 1742780844) := by decide +kernel
private def ivs_Hi_9_1_22 : List AQInterval := [⟨4,187,2,2863753,3201930,8504737626,8398324158,0⟩,⟨3,194,2,3201931,3529296,12818685770,12690543698,0⟩,⟨3,197,2,3529297,3853132,3662688230,3537946066,0⟩,⟨0,211,2,3853133,4288461,18398617291,18241812216,0⟩,⟨0,216,2,4288462,4741251,8950114442,8794679017,0⟩,⟨0,221,2,4741252,4770000,0,0,0⟩]
private def mask_Hi_9_1_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203280, 24383975, 8685006, 3469160695)
  | 3 => (158565, 17682400, 6163265, 2344234570)
  | 4 => (127008, 13602204, 4449564, 1742780844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_22 : checkProfileFor 0 true 22 9 1 ivs_Hi_9_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_22) (mask := mask_Hi_9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Hi_9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_22_3.symm | inr hi => subst hi; exact hst_Hi_9_1_22_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_23_0 : statsWU 207 66 32 = (202125, 24143735, 8634395, 3419190775) := by decide +kernel
private theorem hst_Hi_9_1_23_3 : statsWU 193 60 32 = (157604, 17495966, 6124980, 2308066374) := by decide +kernel
private theorem hst_Hi_9_1_23_4 : statsWU 187 54 28 = (126224, 13454812, 4421466, 1715071148) := by decide +kernel
private def ivs_Hi_9_1_23 : List AQInterval := [⟨4,188,2,2994824,3324050,4591239693,4486682597,0⟩,⟨3,195,2,3324051,3656844,7913688230,7787820968,0⟩,⟨3,199,2,3656845,4014528,0,0,0⟩,⟨0,213,2,4014529,4483653,13201117291,13045687821,0⟩,⟨0,218,2,4483654,4770000,0,0,0⟩]
private def mask_Hi_9_1_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202125, 24143735, 8634395, 3419190775)
  | 3 => (157604, 17495966, 6124980, 2308066374)
  | 4 => (126224, 13454812, 4421466, 1715071148)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_23 : checkProfileFor 0 true 23 9 1 ivs_Hi_9_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_23) (mask := mask_Hi_9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Hi_9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_23_3.symm | inr hi => subst hi; exact hst_Hi_9_1_23_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_24_0 : statsWU 206 66 32 = (200970, 23904650, 8583784, 3369700180) := by decide +kernel
private theorem hst_Hi_9_1_24_3 : statsWU 192 60 32 = (156643, 17310493, 6086695, 2272270085) := by decide +kernel
private theorem hst_Hi_9_1_24_4 : statsWU 186 54 28 = (125440, 13308204, 4393368, 1687655452) := by decide +kernel
private theorem hst_Hi_9_1_24_12 : statsWU 186 62 30 = (159588, 17228002, 6392696, 2197015942) := by decide +kernel
private def ivs_Hi_9_1_24 : List AQInterval := [⟨4,190,2,3125895,3483208,1063239693,959616341,0⟩,⟨3,197,2,3483209,3837616,3589188230,3464465519,0⟩,⟨12,196,2,3837617,4179247,940190778,817180725,0⟩,⟨0,214,2,4179248,4608282,7117120150,6964435935,0⟩,⟨0,220,2,4608283,4770000,0,0,0⟩]
private def mask_Hi_9_1_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 12))))
private def pSt_Hi_9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200970, 23904650, 8583784, 3369700180)
  | 3 => (156643, 17310493, 6086695, 2272270085)
  | 4 => (125440, 13308204, 4393368, 1687655452)
  | 12 => (159588, 17228002, 6392696, 2197015942)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_24 : checkProfileFor 0 true 24 9 1 ivs_Hi_9_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_24) (mask := mask_Hi_9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_216.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Hi_9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_24_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_1_24_4.symm | inr hi => subst hi; exact hst_Hi_9_1_24_12.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_25_0 : statsWU 205 66 32 = (199815, 23666720, 8533173, 3320686600) := by decide +kernel
private theorem hst_Hi_9_1_25_3 : statsWU 191 60 32 = (155682, 17125981, 6048410, 2236843781) := by decide +kernel
private def ivs_Hi_9_1_25 : List AQInterval := [⟨3,196,2,3256966,3699961,8344185770,8217227949,0⟩,⟨3,199,2,3699962,3998200,0,0,0⟩,⟨0,212,2,3998201,4401296,12260620150,12106574622,0⟩,⟨0,217,2,4401297,4770000,2806117291,2653439031,0⟩]
private def mask_Hi_9_1_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199815, 23666720, 8533173, 3320686600)
  | 3 => (155682, 17125981, 6048410, 2236843781)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_25 : checkProfileFor 0 true 25 9 1 ivs_Hi_9_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_25) (mask := mask_Hi_9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Hi_9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_25_0.symm | inr hi => subst hi; exact hst_Hi_9_1_25_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_26_0 : statsWU 204 66 32 = (198660, 23429945, 8482562, 3272147725) := by decide +kernel
private theorem hst_Hi_9_1_26_3 : statsWU 190 60 32 = (154721, 16942430, 6010125, 2201785540) := by decide +kernel
private def ivs_Hi_9_1_26 : List AQInterval := [⟨3,197,2,3388037,3746009,8776183319,8648138115,0⟩,⟨3,200,2,3746010,4051905,0,0,0⟩,⟨0,213,2,4051906,4459364,13073617291,12918221566,0⟩,⟨0,218,2,4459365,4770000,3656614442,3502580030,0⟩]
private def mask_Hi_9_1_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198660, 23429945, 8482562, 3272147725)
  | 3 => (154721, 16942430, 6010125, 2201785540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_26 : checkProfileFor 0 true 26 9 1 ivs_Hi_9_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_26) (mask := mask_Hi_9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Hi_9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_26_0.symm | inr hi => subst hi; exact hst_Hi_9_1_26_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_27_0 : statsWU 203 66 32 = (197505, 23194325, 8431951, 3224081245) := by decide +kernel
private theorem hst_Hi_9_1_27_3 : statsWU 189 60 32 = (153760, 16759840, 5971840, 2167093440) := by decide +kernel
private def ivs_Hi_9_1_27 : List AQInterval := [⟨3,199,2,3519108,3921974,4451683319,4324782666,0⟩,⟨0,212,2,3921975,4307943,18946114442,18788033409,0⟩,⟨0,216,2,4307944,4770000,1865620150,1714325832,0⟩]
private def mask_Hi_9_1_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197505, 23194325, 8431951, 3224081245)
  | 3 => (153760, 16759840, 5971840, 2167093440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_27 : checkProfileFor 0 true 27 9 1 ivs_Hi_9_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_27) (mask := mask_Hi_9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Hi_9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_27_0.symm | inr hi => subst hi; exact hst_Hi_9_1_27_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_28_0 : statsWU 202 66 32 = (196350, 22959860, 8381340, 3176484850) := by decide +kernel
private theorem hst_Hi_9_1_28_3 : statsWU 188 60 32 = (152799, 16578211, 5933555, 2132765559) := by decide +kernel
private def ivs_Hi_9_1_28 : List AQInterval := [⟨3,201,2,3650179,4089616,127183319,1427217,0⟩,⟨0,213,2,4089617,4443664,12923617291,12768261266,0⟩,⟨0,217,2,4443665,4770000,2678617291,2525972776,0⟩]
private def mask_Hi_9_1_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196350, 22959860, 8381340, 3176484850)
  | 3 => (152799, 16578211, 5933555, 2132765559)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_28 : checkProfileFor 0 true 28 9 1 ivs_Hi_9_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_28) (mask := mask_Hi_9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Hi_9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_28_0.symm | inr hi => subst hi; exact hst_Hi_9_1_28_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_29_0 : statsWU 201 66 32 = (195195, 22726550, 8330729, 3129356230) := by decide +kernel
private theorem hst_Hi_9_1_29_3 : statsWU 187 60 32 = (151838, 16397543, 5895270, 2098799975) := by decide +kernel
private def ivs_Hi_9_1_29 : List AQInterval := [⟨3,202,2,3781250,4128114,0,0,0⟩,⟨0,214,2,4128115,4568388,6899620150,6746993500,0⟩,⟨0,219,2,4568389,4770000,0,0,0⟩]
private def mask_Hi_9_1_29 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195195, 22726550, 8330729, 3129356230)
  | 3 => (151838, 16397543, 5895270, 2098799975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_29 : checkProfileFor 0 true 29 9 1 ivs_Hi_9_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_29) (mask := mask_Hi_9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_216.symm)
    (by intro i hi; unfold mask_Hi_9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_29_0.symm | inr hi => subst hi; exact hst_Hi_9_1_29_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_30_0 : statsWU 200 66 32 = (194040, 22494395, 8280118, 3082693075) := by decide +kernel
private theorem hst_Hi_9_1_30_12 : statsWU 180 62 30 = (153450, 16101679, 6140108, 1990317769) := by decide +kernel
private def ivs_Hi_9_1_30 : List AQInterval := [⟨12,199,2,3912321,4293944,2102683195,1976355016,0⟩,⟨0,216,2,4293945,4682152,8434114442,8278815585,0⟩,⟨0,220,2,4682153,4770000,0,0,0⟩]
private def mask_Hi_9_1_30 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Hi_9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194040, 22494395, 8280118, 3082693075)
  | 12 => (153450, 16101679, 6140108, 1990317769)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_30 : checkProfileFor 0 true 30 9 1 ivs_Hi_9_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_30) (mask := mask_Hi_9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Hi_9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_1_30_0.symm | inr hi => subst hi; exact hst_Hi_9_1_30_12.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_31_0 : statsWU 199 66 32 = (192885, 22263395, 8229507, 3036493075) := by decide +kernel
private def ivs_Hi_9_1_31 : List AQInterval := [⟨0,214,2,4043392,4480799,13337614442,13181017792,0⟩,⟨0,218,2,4480800,4770000,0,0,0⟩]
private def mask_Hi_9_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192885, 22263395, 8229507, 3036493075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_31 : checkProfileFor 0 true 31 9 1 ivs_Hi_9_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_31) (mask := mask_Hi_9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_1_31_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_32_0 : statsWU 198 66 32 = (191730, 22033550, 8178896, 2990753920) := by decide +kernel
private def ivs_Hi_9_1_32 : List AQInterval := [⟨0,215,2,4174463,4608956,7373617291,7219730166,0⟩,⟨0,220,2,4608957,4770000,0,0,0⟩]
private def mask_Hi_9_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191730, 22033550, 8178896, 2990753920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_32 : checkProfileFor 0 true 32 9 1 ivs_Hi_9_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_32) (mask := mask_Hi_9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_1_32_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_33_0 : statsWU 197 66 32 = (190575, 21804860, 8128285, 2945473300) := by decide +kernel
private def ivs_Hi_9_1_33 : List AQInterval := [⟨0,217,2,4305534,4770000,2176117291,2023605771,0⟩]
private def mask_Hi_9_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190575, 21804860, 8128285, 2945473300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_33 : checkProfileFor 0 true 33 9 1 ivs_Hi_9_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_33) (mask := mask_Hi_9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_1_33_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_1_34_0 : statsWU 196 66 32 = (189420, 21577325, 8077674, 2900648905) := by decide +kernel
private def ivs_Hi_9_1_34 : List AQInterval := [⟨0,218,2,4436605,4770000,2762614442,2608816642,0⟩]
private def mask_Hi_9_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (189420, 21577325, 8077674, 2900648905)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_1_34 : checkProfileFor 0 true 34 9 1 ivs_Hi_9_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_1) (ySt := yStLit) (pSt := pSt_Hi_9_1_34) (mask := mask_Hi_9_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Hi_9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_1_34_0.symm)
    (by decide +kernel)

theorem groupHi_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Hi_9_1_8, hpr_Hi_9_1_8⟩
  | 9 => exact ⟨ivs_Hi_9_1_9, hpr_Hi_9_1_9⟩
  | 10 => exact ⟨ivs_Hi_9_1_10, hpr_Hi_9_1_10⟩
  | 11 => exact ⟨ivs_Hi_9_1_11, hpr_Hi_9_1_11⟩
  | 12 => exact ⟨ivs_Hi_9_1_12, hpr_Hi_9_1_12⟩
  | 13 => exact ⟨ivs_Hi_9_1_13, hpr_Hi_9_1_13⟩
  | 14 => exact ⟨ivs_Hi_9_1_14, hpr_Hi_9_1_14⟩
  | 15 => exact ⟨ivs_Hi_9_1_15, hpr_Hi_9_1_15⟩
  | 16 => exact ⟨ivs_Hi_9_1_16, hpr_Hi_9_1_16⟩
  | 17 => exact ⟨ivs_Hi_9_1_17, hpr_Hi_9_1_17⟩
  | 18 => exact ⟨ivs_Hi_9_1_18, hpr_Hi_9_1_18⟩
  | 19 => exact ⟨ivs_Hi_9_1_19, hpr_Hi_9_1_19⟩
  | 20 => exact ⟨ivs_Hi_9_1_20, hpr_Hi_9_1_20⟩
  | 21 => exact ⟨ivs_Hi_9_1_21, hpr_Hi_9_1_21⟩
  | 22 => exact ⟨ivs_Hi_9_1_22, hpr_Hi_9_1_22⟩
  | 23 => exact ⟨ivs_Hi_9_1_23, hpr_Hi_9_1_23⟩
  | 24 => exact ⟨ivs_Hi_9_1_24, hpr_Hi_9_1_24⟩
  | 25 => exact ⟨ivs_Hi_9_1_25, hpr_Hi_9_1_25⟩
  | 26 => exact ⟨ivs_Hi_9_1_26, hpr_Hi_9_1_26⟩
  | 27 => exact ⟨ivs_Hi_9_1_27, hpr_Hi_9_1_27⟩
  | 28 => exact ⟨ivs_Hi_9_1_28, hpr_Hi_9_1_28⟩
  | 29 => exact ⟨ivs_Hi_9_1_29, hpr_Hi_9_1_29⟩
  | 30 => exact ⟨ivs_Hi_9_1_30, hpr_Hi_9_1_30⟩
  | 31 => exact ⟨ivs_Hi_9_1_31, hpr_Hi_9_1_31⟩
  | 32 => exact ⟨ivs_Hi_9_1_32, hpr_Hi_9_1_32⟩
  | 33 => exact ⟨ivs_Hi_9_1_33, hpr_Hi_9_1_33⟩
  | 34 => exact ⟨ivs_Hi_9_1_34, hpr_Hi_9_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB174, yT174)
  | 1 => (yB185, yT185)
  | 3 => (yB211, yT211)
  | 4 => (yB245, yT245)
  | 6 => (yB135, yT135)
  | 8 => (yB272, yT272)
  | 13 => (yB149, yT149)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_8_2_6_0 : statsWU 224 67 31 = (226736, 29074304, 9829328, 4443609424) := by decide +kernel
private theorem hst_Up_8_2_6_3 : statsWU 210 61 31 = (179056, 21449520, 7087840, 3070368960) := by decide +kernel
private theorem hst_Up_8_2_6_4 : statsWU 204 55 27 = (144130, 16628136, 5150922, 2306501834) := by decide +kernel
private def ivs_Up_8_2_6 : List AQInterval := [⟨0,192,4,768418,1116213,12071200742,11750700260,0⟩,⟨4,172,3,1116214,1370847,5764117331,5610672067,0⟩,⟨4,177,3,1370848,1636299,1282111095,1127376375,0⟩,⟨3,186,3,1636300,1923507,3631034197,3445149269,0⟩,⟨3,190,3,1923508,2129753,0,0,0⟩,⟨0,204,3,2129754,2405681,17295919535,17060897123,0⟩,⟨0,208,3,2405682,2694457,1706428082,1478924850,0⟩,⟨0,169,0,2694458,4770000,0,0,0⟩]
private def mask_Up_8_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226736, 29074304, 9829328, 4443609424)
  | 3 => (179056, 21449520, 7087840, 3070368960)
  | 4 => (144130, 16628136, 5150922, 2306501834)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_6 : checkProfileFor 3301 true 6 8 2 ivs_Up_8_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_6) (mask := mask_Up_8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Up_8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_6_3.symm | inr hi => subst hi; exact hst_Up_8_2_6_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_7_0 : statsWU 223 67 31 = (225552, 28809088, 9776768, 4384201040) := by decide +kernel
private theorem hst_Up_8_2_7_3 : statsWU 209 61 31 = (178064, 21241200, 7047664, 3026621760) := by decide +kernel
private theorem hst_Up_8_2_7_4 : statsWU 203 55 27 = (143318, 16462488, 5121284, 2272709642) := by decide +kernel
private def ivs_Up_8_2_7 : List AQInterval := [⟨0,195,4,899489,1257017,2912206323,2596345580,0⟩,⟨4,175,3,1257018,1540723,892117331,739961523,0⟩,⟨4,180,3,1540724,1756505,0,0,0⟩,⟨3,188,3,1756506,2004677,4451526818,4262495268,0⟩,⟨3,192,3,2004678,2204735,0,0,0⟩,⟨0,205,3,2204736,2498418,8810428082,8581044658,0⟩,⟨0,210,3,2498419,2773184,3092419535,2861156316,0⟩,⟨0,168,0,2773185,4770000,0,0,0⟩]
private def mask_Up_8_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225552, 28809088, 9776768, 4384201040)
  | 3 => (178064, 21241200, 7047664, 3026621760)
  | 4 => (143318, 16462488, 5121284, 2272709642)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_7 : checkProfileFor 3301 true 7 8 2 ivs_Up_8_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_7) (mask := mask_Up_8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Up_8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_7_3.symm | inr hi => subst hi; exact hst_Up_8_2_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_8_0 : statsWU 222 67 31 = (224368, 28545056, 9724208, 4325321904) := by decide +kernel
private theorem hst_Up_8_2_8_3 : statsWU 208 61 31 = (177072, 21033872, 7007488, 2983290208) := by decide +kernel
private theorem hst_Up_8_2_8_4 : statsWU 202 55 27 = (142506, 16297652, 5091646, 2239247934) := by decide +kernel
private def ivs_Up_8_2_8 : List AQInterval := [⟨0,198,4,1030560,1273202,3425189663,3102579126,0⟩,⟨4,175,3,1273203,1534068,892117331,739961523,0⟩,⟨4,179,3,1534069,1712033,0,0,0⟩,⟨3,187,3,1712034,1953130,4024030501,3836574247,0⟩,⟨3,191,3,1953131,2155358,0,0,0⟩,⟨0,204,3,2155359,2437222,8148932377,7921429145,0⟩,⟨0,209,3,2437223,2722573,2387423801,2158040774,0⟩,⟨0,214,3,2722574,2950202,0,0,0⟩,⟨0,168,0,2950203,4770000,0,0,0⟩]
private def mask_Up_8_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224368, 28545056, 9724208, 4325321904)
  | 3 => (177072, 21033872, 7007488, 2983290208)
  | 4 => (142506, 16297652, 5091646, 2239247934)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_8 : checkProfileFor 3301 true 8 8 2 ivs_Up_8_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_8) (mask := mask_Up_8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Up_8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_8_3.symm | inr hi => subst hi; exact hst_Up_8_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_9_0 : statsWU 221 67 31 = (223184, 28282208, 9671648, 4266969648) := by decide +kernel
private theorem hst_Up_8_2_9_3 : statsWU 207 61 31 = (176080, 20827536, 6967312, 2940372320) := by decide +kernel
private theorem hst_Up_8_2_9_4 : statsWU 201 55 27 = (141694, 16133628, 5062008, 2206115086) := by decide +kernel
private def ivs_Up_8_2_9 : List AQInterval := [⟨4,176,3,1161631,1525634,6541104895,6382516893,0⟩,⟨4,179,3,1525635,1704718,0,0,0⟩,⟨3,187,3,1704719,1944388,4007530501,3820078614,0⟩,⟨3,191,3,1944389,2146105,0,0,0⟩,⟨0,204,3,2146106,2376727,17244919535,17009910621,0⟩,⟨0,208,3,2376728,2668830,1704928082,1477425247,0⟩,⟨0,213,3,2668831,2901070,0,0,0⟩,⟨0,200,2,2901071,3578630,56264620150,56098928230,0⟩,⟨0,170,0,3578631,4770000,0,0,0⟩]
private def mask_Up_8_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223184, 28282208, 9671648, 4266969648)
  | 3 => (176080, 20827536, 6967312, 2940372320)
  | 4 => (141694, 16133628, 5062008, 2206115086)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_9 : checkProfileFor 3301 true 9 8 2 ivs_Up_8_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_9) (mask := mask_Up_8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Up_8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_9_3.symm | inr hi => subst hi; exact hst_Up_8_2_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_10_0 : statsWU 220 67 31 = (222000, 28020544, 9619088, 4209141904) := by decide +kernel
private theorem hst_Up_8_2_10_3 : statsWU 206 61 31 = (175088, 20622192, 6927136, 2897866112) := by decide +kernel
private theorem hst_Up_8_2_10_4 : statsWU 200 55 27 = (140882, 15970416, 5032370, 2173309474) := by decide +kernel
private def ivs_Up_8_2_10 : List AQInterval := [⟨4,179,3,1292702,1685718,1669104895,1511806349,0⟩,⟨3,186,3,1685719,1887771,3599534197,3413657606,0⟩,⟨3,190,3,1887772,2094555,0,0,0⟩,⟨0,203,3,2094556,2318612,16539923801,16306795079,0⟩,⟨0,207,3,2318613,2563069,10140919535,9907790813,0⟩,⟨0,211,3,2563070,2806623,0,0,0⟩,⟨0,215,3,2806624,2970122,0,0,0⟩,⟨3,191,2,2970123,3473736,30080688230,29948954102,0⟩,⟨0,169,0,3473737,4770000,0,0,0⟩]
private def mask_Up_8_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222000, 28020544, 9619088, 4209141904)
  | 3 => (175088, 20622192, 6927136, 2897866112)
  | 4 => (140882, 15970416, 5032370, 2173309474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_10 : checkProfileFor 3301 true 10 8 2 ivs_Up_8_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_10) (mask := mask_Up_8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Up_8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_10_3.symm | inr hi => subst hi; exact hst_Up_8_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_11_0 : statsWU 219 67 31 = (220816, 27760064, 9566528, 4151836304) := by decide +kernel
private theorem hst_Up_8_2_11_3 : statsWU 205 61 31 = (174096, 20417840, 6886960, 2855769600) := by decide +kernel
private theorem hst_Up_8_2_11_4 : statsWU 199 55 27 = (140070, 15808016, 5002732, 2140829474) := by decide +kernel
private def ivs_Up_8_2_11 : List AQInterval := [⟨4,181,3,1423773,1739527,2029098739,1869260981,0⟩,⟨3,187,3,1739528,1925896,3946030501,3758594891,0⟩,⟨3,191,3,1925897,2127757,0,0,0⟩,⟨0,204,3,2127758,2356838,17159419535,16924433250,0⟩,⟨0,207,3,2356839,2601310,1038932377,813310925,0⟩,⟨0,212,3,2601311,2841117,0,0,0⟩,⟨0,216,3,2841118,2996379,0,0,0⟩,⟨4,186,2,2996380,3326809,15880243845,15774347271,0⟩,⟨0,205,2,3326810,3996722,46648117291,46483835515,0⟩,⟨0,170,0,3996723,4770000,0,0,0⟩]
private def mask_Up_8_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220816, 27760064, 9566528, 4151836304)
  | 3 => (174096, 20417840, 6886960, 2855769600)
  | 4 => (140070, 15808016, 5002732, 2140829474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_11 : checkProfileFor 3301 true 11 8 2 ivs_Up_8_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_11) (mask := mask_Up_8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => subst hi; exact hyWU_245.symm)
    (by intro i hi; unfold mask_Up_8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_11_3.symm | inr hi => subst hi; exact hst_Up_8_2_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_12_0 : statsWU 218 67 31 = (219632, 27500768, 9513968, 4095050480) := by decide +kernel
private theorem hst_Up_8_2_12_3 : statsWU 204 61 31 = (173104, 20214480, 6846784, 2814080800) := by decide +kernel
private theorem hst_Up_8_2_12_4 : statsWU 198 55 27 = (139258, 15646428, 4973094, 2108673462) := by decide +kernel
private theorem hst_Up_8_2_12_8 : statsWU 183 50 23 = (106848, 11074168, 3458204, 1378897912) := by decide +kernel
private def ivs_Up_8_2_12 : List AQInterval := [⟨4,183,3,1554844,1803268,0,0,0⟩,⟨3,188,3,1803269,1983135,0,0,0⟩,⟨3,191,3,1983136,2117400,0,0,0⟩,⟨0,204,3,2117401,2345713,17094919535,16859950321,0⟩,⟨0,207,3,2345714,2592092,1029932377,804313307,0⟩,⟨0,212,3,2592093,2831637,0,0,0⟩,⟨0,216,3,2831638,2985484,0,0,0⟩,⟨8,175,2,2985485,3265460,4465299361,4384463809,0⟩,⟨3,194,2,3265461,3763009,20390690698,20262500986,0⟩,⟨0,168,0,3763010,4770000,0,0,0⟩]
private def mask_Up_8_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219632, 27500768, 9513968, 4095050480)
  | 3 => (173104, 20214480, 6846784, 2814080800)
  | 4 => (139258, 15646428, 4973094, 2108673462)
  | 8 => (106848, 11074168, 3458204, 1378897912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_12 : checkProfileFor 3301 true 12 8 2 ivs_Up_8_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_12) (mask := mask_Up_8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_12_4.symm | inr hi => subst hi; exact hst_Up_8_2_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_13_0 : statsWU 217 67 31 = (218448, 27242656, 9461408, 4038782064) := by decide +kernel
private theorem hst_Up_8_2_13_3 : statsWU 203 61 31 = (172112, 20012112, 6806608, 2772797728) := by decide +kernel
private theorem hst_Up_8_2_13_4 : statsWU 197 55 27 = (138446, 15485652, 4943456, 2076839814) := by decide +kernel
private theorem hst_Up_8_2_13_8 : statsWU 182 50 23 = (106176, 10951192, 3435976, 1356393304) := by decide +kernel
private def ivs_Up_8_2_13 : List AQInterval := [⟨3,190,3,1685915,2025405,4876019495,4683968363,0⟩,⟨3,192,3,2025406,2144859,0,0,0⟩,⟨0,204,3,2144860,2334387,17013919535,16778971759,0⟩,⟨0,207,3,2334388,2582049,1013432377,787817674,0⟩,⟨0,211,3,2582050,2778696,0,0,0⟩,⟨0,215,3,2778697,2939914,0,0,0⟩,⟨8,175,2,2939915,3253844,4465299361,4384463809,0⟩,⟨4,189,2,3253845,3639851,8044245929,7941250631,0⟩,⟨0,208,2,3639852,4263636,34952620150,34792568806,0⟩,⟨0,170,0,4263637,4770000,0,0,0⟩]
private def mask_Up_8_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218448, 27242656, 9461408, 4038782064)
  | 3 => (172112, 20012112, 6806608, 2772797728)
  | 4 => (138446, 15485652, 4943456, 2076839814)
  | 8 => (106176, 10951192, 3435976, 1356393304)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_13 : checkProfileFor 3301 true 13 8 2 ivs_Up_8_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_13) (mask := mask_Up_8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_13_4.symm | inr hi => subst hi; exact hst_Up_8_2_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_14_0 : statsWU 216 67 31 = (217264, 26985728, 9408848, 3983028688) := by decide +kernel
private theorem hst_Up_8_2_14_1 : statsWU 186 65 31 = (173040, 18799760, 7253248, 2402813280) := by decide +kernel
private theorem hst_Up_8_2_14_3 : statsWU 202 61 31 = (171120, 19810736, 6766432, 2731918400) := by decide +kernel
private theorem hst_Up_8_2_14_4 : statsWU 196 55 27 = (137634, 15325688, 4913818, 2045326906) := by decide +kernel
private theorem hst_Up_8_2_14_8 : statsWU 181 50 23 = (105504, 10828888, 3413748, 1334133976) := by decide +kernel
private def ivs_Up_8_2_14 : List AQInterval := [⟨3,192,3,1816986,2133538,0,0,0⟩,⟨0,204,3,2133539,2323191,16913419535,16678498358,0⟩,⟨0,207,3,2323192,2524822,9909919535,9676851951,0⟩,⟨0,210,3,2524823,2723922,0,0,0⟩,⟨0,214,3,2723923,2892414,0,0,0⟩,⟨0,217,3,2892415,2992545,0,0,0⟩,⟨8,176,2,2992546,3300857,4861297609,4779661705,0⟩,⟨4,190,2,3300858,3693823,8572243845,8468281455,0⟩,⟨1,187,2,3693824,4186175,12595194272,12470486647,0⟩,⟨0,169,0,4186176,4770000,0,0,0⟩]
private def mask_Up_8_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217264, 26985728, 9408848, 3983028688)
  | 1 => (173040, 18799760, 7253248, 2402813280)
  | 3 => (171120, 19810736, 6766432, 2731918400)
  | 4 => (137634, 15325688, 4913818, 2045326906)
  | 8 => (105504, 10828888, 3413748, 1334133976)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_14 : checkProfileFor 3301 true 14 8 2 ivs_Up_8_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_14) (mask := mask_Up_8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_14_4.symm | inr hi => subst hi; exact hst_Up_8_2_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_15_0 : statsWU 215 67 31 = (216080, 26729984, 9356288, 3927787984) := by decide +kernel
private theorem hst_Up_8_2_15_1 : statsWU 185 65 31 = (171920, 18591440, 7204944, 2364065760) := by decide +kernel
private theorem hst_Up_8_2_15_3 : statsWU 201 61 31 = (170128, 19610352, 6726256, 2691440832) := by decide +kernel
private theorem hst_Up_8_2_15_4 : statsWU 195 55 27 = (136822, 15166536, 4884180, 2014133114) := by decide +kernel
private theorem hst_Up_8_2_15_8 : statsWU 180 50 23 = (104832, 10707256, 3391520, 1312118584) := by decide +kernel
private def ivs_Up_8_2_15 : List AQInterval := [⟨3,195,3,1948057,2189857,0,0,0⟩,⟨0,205,3,2189858,2417860,8603428082,8374099444,0⟩,⟨0,209,3,2417861,2658509,2181923801,1952595163,0⟩,⟨0,213,3,2658510,2842925,0,0,0⟩,⟨0,216,3,2842926,2949765,0,0,0⟩,⟨8,175,2,2949766,3231166,4465299361,4384463809,0⟩,⟨4,189,2,3231167,3615900,8044245929,7941250631,0⟩,⟨1,186,2,3615901,4108102,11537696927,11414323222,0⟩,⟨0,213,2,4108103,4678448,25336117291,25177476091,0⟩,⟨0,170,0,4678449,4770000,0,0,0⟩]
private def mask_Up_8_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216080, 26729984, 9356288, 3927787984)
  | 1 => (171920, 18591440, 7204944, 2364065760)
  | 3 => (170128, 19610352, 6726256, 2691440832)
  | 4 => (136822, 15166536, 4884180, 2014133114)
  | 8 => (104832, 10707256, 3391520, 1312118584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_15 : checkProfileFor 3301 true 15 8 2 ivs_Up_8_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_15) (mask := mask_Up_8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_15_4.symm | inr hi => subst hi; exact hst_Up_8_2_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_16_0 : statsWU 214 67 31 = (214896, 26475424, 9303728, 3873057584) := by decide +kernel
private theorem hst_Up_8_2_16_1 : statsWU 184 65 31 = (170800, 18384240, 7156640, 2325733760) := by decide +kernel
private theorem hst_Up_8_2_16_4 : statsWU 194 55 27 = (136010, 15008196, 4854542, 1983256814) := by decide +kernel
private theorem hst_Up_8_2_16_8 : statsWU 179 50 23 = (104160, 10586296, 3369292, 1290345784) := by decide +kernel
private def ivs_Up_8_2_16 : List AQInterval := [⟨0,206,3,2079128,2384437,17765411052,17526896628,0⟩,⟨0,208,3,2384438,2601951,1499428082,1271979636,0⟩,⟨0,212,3,2601952,2791391,0,0,0⟩,⟨0,215,3,2791392,2904729,0,0,0⟩,⟨8,175,2,2904730,3218855,4465299361,4384463809,0⟩,⟨4,189,2,3218856,3531158,12761741766,12655845192,0⟩,⟨1,185,2,3531159,3947956,17507694272,17381686472,0⟩,⟨1,190,2,3947957,4505940,1480196927,1359485107,0⟩,⟨0,168,0,4505941,4770000,0,0,0⟩]
private def mask_Up_8_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214896, 26475424, 9303728, 3873057584)
  | 1 => (170800, 18384240, 7156640, 2325733760)
  | 4 => (136010, 15008196, 4854542, 1983256814)
  | 8 => (104160, 10586296, 3369292, 1290345784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_16 : checkProfileFor 3301 true 16 8 2 ivs_Up_8_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_16) (mask := mask_Up_8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_16_4.symm | inr hi => subst hi; exact hst_Up_8_2_16_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_17_0 : statsWU 213 67 31 = (213712, 26222048, 9251168, 3818835120) := by decide +kernel
private theorem hst_Up_8_2_17_1 : statsWU 183 65 31 = (169680, 18178160, 7108336, 2287815040) := by decide +kernel
private theorem hst_Up_8_2_17_4 : statsWU 193 55 27 = (135198, 14850668, 4824904, 1952696382) := by decide +kernel
private theorem hst_Up_8_2_17_8 : statsWU 178 50 23 = (103488, 10466008, 3347064, 1268814232) := by decide +kernel
private def ivs_Up_8_2_17 : List AQInterval := [⟨0,208,3,2210199,2534490,10103415285,9868609238,0⟩,⟨0,211,3,2534491,2737752,0,0,0⟩,⟨0,214,3,2737753,2857357,0,0,0⟩,⟨0,216,3,2857358,2921428,0,0,0⟩,⟨8,175,2,2921429,3205972,4465299361,4384463809,0⟩,⟨4,189,2,3205973,3518538,12761741766,12655845192,0⟩,⟨1,185,2,3518539,3936517,17440194272,17314204337,0⟩,⟨1,190,2,3936518,4420577,8506191631,8381517751,0⟩,⟨0,217,2,4420578,4770000,14680117291,14524296379,0⟩]
private def mask_Up_8_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213712, 26222048, 9251168, 3818835120)
  | 1 => (169680, 18178160, 7108336, 2287815040)
  | 4 => (135198, 14850668, 4824904, 1952696382)
  | 8 => (103488, 10466008, 3347064, 1268814232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_17 : checkProfileFor 3301 true 17 8 2 ivs_Up_8_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_17) (mask := mask_Up_8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_17_4.symm | inr hi => subst hi; exact hst_Up_8_2_17_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_18_0 : statsWU 212 67 31 = (212528, 25969856, 9198608, 3765118224) := by decide +kernel
private theorem hst_Up_8_2_18_1 : statsWU 182 65 31 = (168560, 17973200, 7060032, 2250307360) := by decide +kernel
private theorem hst_Up_8_2_18_4 : statsWU 192 55 27 = (134386, 14693952, 4795266, 1922450194) := by decide +kernel
private theorem hst_Up_8_2_18_8 : statsWU 177 50 23 = (102816, 10346392, 3324836, 1247522584) := by decide +kernel
private def ivs_Up_8_2_18 : List AQInterval := [⟨0,211,3,2341270,2709915,2999415285,2766489430,0⟩,⟨0,214,3,2709916,2843653,0,0,0⟩,⟨0,216,3,2843654,2903205,0,0,0⟩,⟨8,175,2,2903206,3193312,4465299361,4384463809,0⟩,⟨4,189,2,3193313,3506110,12761741766,12655845192,0⟩,⟨1,185,2,3506111,3924041,17357694272,17231726172,0⟩,⟨1,190,2,3924042,4411555,8438691631,8314035616,0⟩,⟨1,196,2,4411556,4770000,0,0,0⟩]
private def mask_Up_8_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212528, 25969856, 9198608, 3765118224)
  | 1 => (168560, 17973200, 7060032, 2250307360)
  | 4 => (134386, 14693952, 4795266, 1922450194)
  | 8 => (102816, 10346392, 3324836, 1247522584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_18 : checkProfileFor 3301 true 18 8 2 ivs_Up_8_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_18) (mask := mask_Up_8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_18_4.symm | inr hi => subst hi; exact hst_Up_8_2_18_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_19_0 : statsWU 211 67 31 = (211344, 25718848, 9146048, 3711904528) := by decide +kernel
private theorem hst_Up_8_2_19_1 : statsWU 181 65 31 = (167440, 17769360, 7011728, 2213208480) := by decide +kernel
private theorem hst_Up_8_2_19_4 : statsWU 191 55 27 = (133574, 14538048, 4765628, 1892516626) := by decide +kernel
private theorem hst_Up_8_2_19_8 : statsWU 176 50 23 = (102144, 10227448, 3302608, 1226469496) := by decide +kernel
private def ivs_Up_8_2_19 : List AQInterval := [⟨0,213,3,2472341,2761974,3857406837,3620900042,0⟩,⟨0,215,3,2761975,2858989,0,0,0⟩,⟨8,174,2,2858990,3044243,7879297609,7796862941,0⟩,⟨8,176,2,3044244,3240793,4859797609,4778162102,0⟩,⟨4,189,2,3240794,3566597,8044245929,7941250631,0⟩,⟨1,186,2,3566598,3979526,18220191631,18092946779,0⟩,⟨1,190,2,3979527,4476784,1384196927,1263510515,0⟩,⟨0,217,2,4476785,4770000,14680117291,14524296379,0⟩]
private def mask_Up_8_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211344, 25718848, 9146048, 3711904528)
  | 1 => (167440, 17769360, 7011728, 2213208480)
  | 4 => (133574, 14538048, 4765628, 1892516626)
  | 8 => (102144, 10227448, 3302608, 1226469496)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_19 : checkProfileFor 3301 true 19 8 2 ivs_Up_8_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_19) (mask := mask_Up_8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_19_4.symm | inr hi => subst hi; exact hst_Up_8_2_19_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_20_0 : statsWU 210 67 31 = (210160, 25469024, 9093488, 3659191664) := by decide +kernel
private theorem hst_Up_8_2_20_1 : statsWU 180 65 31 = (166320, 17566640, 6963424, 2176516160) := by decide +kernel
private theorem hst_Up_8_2_20_4 : statsWU 190 55 27 = (132762, 14382956, 4735990, 1862894054) := by decide +kernel
private theorem hst_Up_8_2_20_8 : statsWU 175 50 23 = (101472, 10109176, 3280380, 1205653624) := by decide +kernel
private def ivs_Up_8_2_20 : List AQInterval := [⟨0,216,3,2603412,2858016,0,0,0⟩,⟨8,174,2,2858017,3030071,7870297609,7787865323,0⟩,⟨8,176,2,3030072,3227042,4855297609,4773663293,0⟩,⟨4,189,2,3227043,3553706,8044245929,7941250631,0⟩,⟨1,186,2,3553707,3967542,18083691631,17956482906,0⟩,⟨1,190,2,3967543,4467222,1330196927,1209524807,0⟩,⟨0,217,2,4467223,4770000,14678617291,14522796776,0⟩]
private def mask_Up_8_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210160, 25469024, 9093488, 3659191664)
  | 1 => (166320, 17566640, 6963424, 2176516160)
  | 4 => (132762, 14382956, 4735990, 1862894054)
  | 8 => (101472, 10109176, 3280380, 1205653624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_20 : checkProfileFor 3301 true 20 8 2 ivs_Up_8_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_20) (mask := mask_Up_8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_20_4.symm | inr hi => subst hi; exact hst_Up_8_2_20_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_21_0 : statsWU 209 67 31 = (208976, 25220384, 9040928, 3606977264) := by decide +kernel
private theorem hst_Up_8_2_21_1 : statsWU 179 65 31 = (165200, 17365040, 6915120, 2140228160) := by decide +kernel
private theorem hst_Up_8_2_21_3 : statsWU 195 61 31 = (164176, 18428880, 6485200, 2456901280) := by decide +kernel
private theorem hst_Up_8_2_21_4 : statsWU 189 55 27 = (131950, 14228676, 4706352, 1833580854) := by decide +kernel
private theorem hst_Up_8_2_21_8 : statsWU 174 50 23 = (100800, 9991576, 3258152, 1185073624) := by decide +kernel
private def ivs_Up_8_2_21 : List AQInterval := [⟨0,218,3,2734483,2847508,0,0,0⟩,⟨8,174,2,2847509,3012818,7855297609,7772869293,0⟩,⟨8,176,2,3012819,3212873,4846297609,4764665675,0⟩,⟨4,189,2,3212874,3464538,12746741766,12640849162,0⟩,⟨3,196,2,3464539,3842072,15896690698,15769690398,0⟩,⟨1,189,2,3842073,4322247,7178694272,7055420214,0⟩,⟨1,195,2,4322248,4770000,0,0,0⟩]
private def mask_Up_8_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208976, 25220384, 9040928, 3606977264)
  | 1 => (165200, 17365040, 6915120, 2140228160)
  | 3 => (164176, 18428880, 6485200, 2456901280)
  | 4 => (131950, 14228676, 4706352, 1833580854)
  | 8 => (100800, 9991576, 3258152, 1185073624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_21 : checkProfileFor 3301 true 21 8 2 ivs_Up_8_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_21) (mask := mask_Up_8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_21_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_21_4.symm | inr hi => subst hi; exact hst_Up_8_2_21_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_22_1 : statsWU 178 65 31 = (164080, 17164560, 6866816, 2104342240) := by decide +kernel
private theorem hst_Up_8_2_22_3 : statsWU 194 61 31 = (163184, 18235440, 6445024, 2419180480) := by decide +kernel
private theorem hst_Up_8_2_22_4 : statsWU 188 55 27 = (131138, 14075208, 4676714, 1804575402) := by decide +kernel
private theorem hst_Up_8_2_22_8 : statsWU 173 50 23 = (100128, 9874648, 3235924, 1164728152) := by decide +kernel
private def ivs_Up_8_2_22 : List AQInterval := [⟨8,175,2,2865554,3050517,8204795862,8121581486,0⟩,⟨8,176,2,3050518,3258341,1049801117,970566666,0⟩,⟨4,189,2,3258342,3525874,8042745929,7939751028,0⟩,⟨3,197,2,3525875,3898409,16604688230,16476520750,0⟩,⟨1,189,2,3898410,4312454,7061694272,6938451180,0⟩,⟨1,195,2,4312455,4770000,0,0,0⟩]
private def mask_Up_8_2_22 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164080, 17164560, 6866816, 2104342240)
  | 3 => (163184, 18235440, 6445024, 2419180480)
  | 4 => (131138, 14075208, 4676714, 1804575402)
  | 8 => (100128, 9874648, 3235924, 1164728152)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_22 : checkProfileFor 3301 true 22 8 2 ivs_Up_8_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_22) (mask := mask_Up_8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_272.symm)
    (by intro i hi; unfold mask_Up_8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_22_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_22_4.symm | inr hi => subst hi; exact hst_Up_8_2_22_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_23_1 : statsWU 177 65 31 = (162960, 16965200, 6818512, 2068856160) := by decide +kernel
private theorem hst_Up_8_2_23_3 : statsWU 193 61 31 = (162192, 18042992, 6404848, 2381845568) := by decide +kernel
private theorem hst_Up_8_2_23_6 : statsWU 232 74 36 = (282828, 37866725, 13554802, 6009156569) := by decide +kernel
private theorem hst_Up_8_2_23_13 : statsWU 207 72 32 = (232716, 28118948, 10759892, 3998035624) := by decide +kernel
private def ivs_Up_8_2_23 : List AQInterval := [⟨6,239,3,2996625,3341419,5040716484,4728326315,0⟩,⟨6,242,3,3341420,3486184,0,0,0⟩,⟨6,245,3,3486185,3581290,0,0,0⟩,⟨3,197,2,3581291,3885303,16562688230,16434531866,0⟩,⟨1,189,2,3885304,4302728,6925194272,6801987307,0⟩,⟨13,215,2,4302729,4770000,21863584406,21692806916,0⟩]
private def mask_Up_8_2_23 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162960, 16965200, 6818512, 2068856160)
  | 3 => (162192, 18042992, 6404848, 2381845568)
  | 6 => (282828, 37866725, 13554802, 6009156569)
  | 13 => (232716, 28118948, 10759892, 3998035624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_23 : checkProfileFor 3301 true 23 8 2 ivs_Up_8_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_23) (mask := mask_Up_8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Up_8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_23_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_23_6.symm | inr hi => subst hi; exact hst_Up_8_2_23_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_24_1 : statsWU 176 65 31 = (161840, 16766960, 6770208, 2033767680) := by decide +kernel
private theorem hst_Up_8_2_24_3 : statsWU 192 61 31 = (161200, 17851536, 6364672, 2344894560) := by decide +kernel
private theorem hst_Up_8_2_24_6 : statsWU 231 74 36 = (281385, 37531949, 13483873, 5931488537) := by decide +kernel
private theorem hst_Up_8_2_24_13 : statsWU 206 72 32 = (231363, 27838877, 10695520, 3940060927) := by decide +kernel
private def ivs_Up_8_2_24 : List AQInterval := [⟨6,242,3,3127696,3473678,0,0,0⟩,⟨6,245,3,3473679,3563759,0,0,0⟩,⟨3,197,2,3563760,3872186,16508688230,16380546158,0⟩,⟨1,189,2,3872187,4291967,6767694272,6644528992,0⟩,⟨13,215,2,4291968,4770000,30298078054,30122546489,0⟩]
private def mask_Up_8_2_24 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161840, 16766960, 6770208, 2033767680)
  | 3 => (161200, 17851536, 6364672, 2344894560)
  | 6 => (281385, 37531949, 13483873, 5931488537)
  | 13 => (231363, 27838877, 10695520, 3940060927)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_24 : checkProfileFor 3301 true 24 8 2 ivs_Up_8_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_24) (mask := mask_Up_8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Up_8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_24_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_24_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_24_6.symm | inr hi => subst hi; exact hst_Up_8_2_24_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_25_1 : statsWU 175 65 31 = (160720, 16569840, 6721904, 1999074560) := by decide +kernel
private theorem hst_Up_8_2_25_3 : statsWU 191 61 31 = (160208, 17661072, 6324496, 2308325472) := by decide +kernel
private theorem hst_Up_8_2_25_6 : statsWU 230 74 36 = (279942, 37198616, 13412944, 5854488614) := by decide +kernel
private theorem hst_Up_8_2_25_13 : statsWU 205 72 32 = (230010, 27560159, 10631148, 3882645019) := by decide +kernel
private def ivs_Up_8_2_25 : List AQInterval := [⟨6,245,3,3258767,3542936,0,0,0⟩,⟨3,197,2,3542937,3859264,16441188230,16313064023,0⟩,⟨1,189,2,3859265,4280827,6587694272,6464576632,0⟩,⟨13,215,2,4280828,4770000,30181078054,30005577455,0⟩]
private def mask_Up_8_2_25 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160720, 16569840, 6721904, 1999074560)
  | 3 => (160208, 17661072, 6324496, 2308325472)
  | 6 => (279942, 37198616, 13412944, 5854488614)
  | 13 => (230010, 27560159, 10631148, 3882645019)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_25 : checkProfileFor 3301 true 25 8 2 ivs_Up_8_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_25) (mask := mask_Up_8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Up_8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_25_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_25_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_25_6.symm | inr hi => subst hi; exact hst_Up_8_2_25_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_26_1 : statsWU 174 65 31 = (159600, 16373840, 6673600, 1964774560) := by decide +kernel
private theorem hst_Up_8_2_26_3 : statsWU 190 61 31 = (159216, 17471600, 6284320, 2272136320) := by decide +kernel
private theorem hst_Up_8_2_26_6 : statsWU 229 74 36 = (278499, 36866726, 13342015, 5778153914) := by decide +kernel
private theorem hst_Up_8_2_26_13 : statsWU 204 72 32 = (228657, 27282794, 10566776, 3825785194) := by decide +kernel
private def ivs_Up_8_2_26 : List AQInterval := [⟨6,248,3,3389838,3531987,0,0,0⟩,⟨3,197,2,3531988,3846172,16358688230,16230585858,0⟩,⟨1,189,2,3846173,4269568,6383694272,6260630624,0⟩,⟨1,194,2,4269569,4691296,0,0,0⟩,⟨13,219,2,4691297,4770000,9632584406,9465044054,0⟩]
private def mask_Up_8_2_26 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 6) || ((i == 13))))
private def pSt_Up_8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159600, 16373840, 6673600, 1964774560)
  | 3 => (159216, 17471600, 6284320, 2272136320)
  | 6 => (278499, 36866726, 13342015, 5778153914)
  | 13 => (228657, 27282794, 10566776, 3825785194)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_26 : checkProfileFor 3301 true 26 8 2 ivs_Up_8_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_26) (mask := mask_Up_8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_211.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_135.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Up_8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_26_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_26_6.symm | inr hi => subst hi; exact hst_Up_8_2_26_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_27_1 : statsWU 173 65 31 = (158480, 16178960, 6625296, 1930865440) := by decide +kernel
private theorem hst_Up_8_2_27_4 : statsWU 183 55 27 = (127078, 13320048, 4528524, 1664107522) := by decide +kernel
private theorem hst_Up_8_2_27_13 : statsWU 203 72 32 = (227304, 27006782, 10502404, 3769478746) := by decide +kernel
private def ivs_Up_8_2_27 : List AQInterval := [⟨4,193,2,3520909,3789760,5327741766,5223812724,0⟩,⟨1,188,2,3789761,4186088,5326196927,5204467199,0⟩,⟨1,193,2,4186089,4612431,0,0,0⟩,⟨13,219,2,4612432,4770000,18004078054,17831800301,0⟩]
private def mask_Up_8_2_27 (i : Nat) : Bool := (i == 1) || ((i == 4) || ((i == 13)))
private def pSt_Up_8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158480, 16178960, 6625296, 1930865440)
  | 4 => (127078, 13320048, 4528524, 1664107522)
  | 13 => (227304, 27006782, 10502404, 3769478746)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_27 : checkProfileFor 3301 true 27 8 2 ivs_Up_8_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_27) (mask := mask_Up_8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_245.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Up_8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_27_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_27_4.symm | inr hi => subst hi; exact hst_Up_8_2_27_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_28_0 : statsWU 202 67 31 = (200688, 23513056, 8673008, 3255234544) := by decide +kernel
private theorem hst_Up_8_2_28_1 : statsWU 172 65 31 = (157360, 15985200, 6576992, 1897344960) := by decide +kernel
private theorem hst_Up_8_2_28_3 : statsWU 188 61 31 = (157232, 17095632, 6203968, 2200889888) := by decide +kernel
private def ivs_Up_8_2_28 : List AQInterval := [⟨3,199,2,3651980,4039956,11795688230,11668793532,0⟩,⟨1,191,2,4039957,4451402,1114194272,992525285,0⟩,⟨0,217,2,4451403,4770000,14432617291,14276861884,0⟩]
private def mask_Up_8_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200688, 23513056, 8673008, 3255234544)
  | 1 => (157360, 15985200, 6576992, 1897344960)
  | 3 => (157232, 17095632, 6203968, 2200889888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_28 : checkProfileFor 3301 true 28 8 2 ivs_Up_8_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_28) (mask := mask_Up_8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_211.symm)
    (by intro i hi; unfold mask_Up_8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_2_28_1.symm | inr hi => subst hi; exact hst_Up_8_2_28_3.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_29_0 : statsWU 201 67 31 = (199504, 23273888, 8620448, 3206922608) := by decide +kernel
private theorem hst_Up_8_2_29_1 : statsWU 171 65 31 = (156240, 15792560, 6528688, 1864210880) := by decide +kernel
private def ivs_Up_8_2_29 : List AQInterval := [⟨1,190,2,3783051,4299387,6376191631,6252081491,0⟩,⟨1,194,2,4299388,4650607,0,0,0⟩,⟨0,219,2,4650608,4770000,9104617291,8950272028,0⟩]
private def mask_Up_8_2_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199504, 23273888, 8620448, 3206922608)
  | 1 => (156240, 15792560, 6528688, 1864210880)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_29 : checkProfileFor 3301 true 29 8 2 ivs_Up_8_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_29) (mask := mask_Up_8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_29_0.symm | inr hi => subst hi; exact hst_Up_8_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_30_0 : statsWU 200 67 31 = (198320, 23035904, 8567888, 3159087824) := by decide +kernel
private theorem hst_Up_8_2_30_1 : statsWU 170 65 31 = (155120, 15601040, 6480384, 1831460960) := by decide +kernel
private def ivs_Up_8_2_30 : List AQInterval := [⟨1,191,2,3914122,4346126,6749689004,6624437092,0⟩,⟨0,216,2,4346127,4770000,13310620150,13156296722,0⟩]
private def mask_Up_8_2_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198320, 23035904, 8567888, 3159087824)
  | 1 => (155120, 15601040, 6480384, 1831460960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_30 : checkProfileFor 3301 true 30 8 2 ivs_Up_8_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_30) (mask := mask_Up_8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_30_0.symm | inr hi => subst hi; exact hst_Up_8_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_31_0 : statsWU 199 67 31 = (197136, 22799104, 8515328, 3111727824) := by decide +kernel
private theorem hst_Up_8_2_31_1 : statsWU 169 65 31 = (154000, 15410640, 6432080, 1799092960) := by decide +kernel
private def ivs_Up_8_2_31 : List AQInterval := [⟨1,193,2,4045193,4535603,1709689004,1585771012,0⟩,⟨0,218,2,4535604,4770000,7982620150,7829706866,0⟩]
private def mask_Up_8_2_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197136, 22799104, 8515328, 3111727824)
  | 1 => (154000, 15410640, 6432080, 1799092960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_31 : checkProfileFor 3301 true 31 8 2 ivs_Up_8_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_31) (mask := mask_Up_8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_31_0.symm | inr hi => subst hi; exact hst_Up_8_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_32_0 : statsWU 198 67 31 = (195952, 22563488, 8462768, 3064840240) := by decide +kernel
private theorem hst_Up_8_2_32_1 : statsWU 168 65 31 = (152880, 15221360, 6383776, 1767104640) := by decide +kernel
private def ivs_Up_8_2_32 : List AQInterval := [⟨1,195,2,4176264,4660156,0,0,0⟩,⟨0,219,2,4660157,4770000,1711123018,1561008187,0⟩]
private def mask_Up_8_2_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195952, 22563488, 8462768, 3064840240)
  | 1 => (152880, 15221360, 6383776, 1767104640)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_32 : checkProfileFor 3301 true 32 8 2 ivs_Up_8_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_32) (mask := mask_Up_8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_32_0.symm | inr hi => subst hi; exact hst_Up_8_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_33_0 : statsWU 197 67 31 = (194768, 22329056, 8410208, 3018422704) := by decide +kernel
private theorem hst_Up_8_2_33_1 : statsWU 167 65 31 = (151760, 15033200, 6335472, 1735493760) := by decide +kernel
private def ivs_Up_8_2_33 : List AQInterval := [⟨1,197,2,4307335,4745051,0,0,0⟩,⟨0,220,2,4745052,4770000,2555620150,2404143212,0⟩]
private def mask_Up_8_2_33 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_8_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194768, 22329056, 8410208, 3018422704)
  | 1 => (151760, 15033200, 6335472, 1735493760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_33 : checkProfileFor 3301 true 33 8 2 ivs_Up_8_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_33) (mask := mask_Up_8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_174.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_2_33_0.symm | inr hi => subst hi; exact hst_Up_8_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_8_2_34_0 : statsWU 196 67 31 = (193584, 22095808, 8357648, 2972472848) := by decide +kernel
private def ivs_Up_8_2_34 : List AQInterval := [⟨0,217,2,4438406,4770000,13660117291,13504566339,0⟩]
private def mask_Up_8_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_8_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193584, 22095808, 8357648, 2972472848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_2_34 : checkProfileFor 3301 true 34 8 2 ivs_Up_8_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_2) (ySt := yStLit) (pSt := pSt_Up_8_2_34) (mask := mask_Up_8_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_174.symm)
    (by intro i hi; unfold mask_Up_8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_2_34_0.symm)
    (by decide +kernel)

theorem groupUp_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Up_8_2_6, hpr_Up_8_2_6⟩
  | 7 => exact ⟨ivs_Up_8_2_7, hpr_Up_8_2_7⟩
  | 8 => exact ⟨ivs_Up_8_2_8, hpr_Up_8_2_8⟩
  | 9 => exact ⟨ivs_Up_8_2_9, hpr_Up_8_2_9⟩
  | 10 => exact ⟨ivs_Up_8_2_10, hpr_Up_8_2_10⟩
  | 11 => exact ⟨ivs_Up_8_2_11, hpr_Up_8_2_11⟩
  | 12 => exact ⟨ivs_Up_8_2_12, hpr_Up_8_2_12⟩
  | 13 => exact ⟨ivs_Up_8_2_13, hpr_Up_8_2_13⟩
  | 14 => exact ⟨ivs_Up_8_2_14, hpr_Up_8_2_14⟩
  | 15 => exact ⟨ivs_Up_8_2_15, hpr_Up_8_2_15⟩
  | 16 => exact ⟨ivs_Up_8_2_16, hpr_Up_8_2_16⟩
  | 17 => exact ⟨ivs_Up_8_2_17, hpr_Up_8_2_17⟩
  | 18 => exact ⟨ivs_Up_8_2_18, hpr_Up_8_2_18⟩
  | 19 => exact ⟨ivs_Up_8_2_19, hpr_Up_8_2_19⟩
  | 20 => exact ⟨ivs_Up_8_2_20, hpr_Up_8_2_20⟩
  | 21 => exact ⟨ivs_Up_8_2_21, hpr_Up_8_2_21⟩
  | 22 => exact ⟨ivs_Up_8_2_22, hpr_Up_8_2_22⟩
  | 23 => exact ⟨ivs_Up_8_2_23, hpr_Up_8_2_23⟩
  | 24 => exact ⟨ivs_Up_8_2_24, hpr_Up_8_2_24⟩
  | 25 => exact ⟨ivs_Up_8_2_25, hpr_Up_8_2_25⟩
  | 26 => exact ⟨ivs_Up_8_2_26, hpr_Up_8_2_26⟩
  | 27 => exact ⟨ivs_Up_8_2_27, hpr_Up_8_2_27⟩
  | 28 => exact ⟨ivs_Up_8_2_28, hpr_Up_8_2_28⟩
  | 29 => exact ⟨ivs_Up_8_2_29, hpr_Up_8_2_29⟩
  | 30 => exact ⟨ivs_Up_8_2_30, hpr_Up_8_2_30⟩
  | 31 => exact ⟨ivs_Up_8_2_31, hpr_Up_8_2_31⟩
  | 32 => exact ⟨ivs_Up_8_2_32, hpr_Up_8_2_32⟩
  | 33 => exact ⟨ivs_Up_8_2_33, hpr_Up_8_2_33⟩
  | 34 => exact ⟨ivs_Up_8_2_34, hpr_Up_8_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
