import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g8_4_0 := baseRank_92_43
private abbrev pT_g8_4_0 := tailRank_92_43
private theorem hpT_g8_4_0 : buildWUTables 92 43 = (pB_g8_4_0, pT_g8_4_0) := rank_eq_92_43
private abbrev pB_g8_4_2 := baseRank_85_39
private abbrev pT_g8_4_2 := tailRank_85_39
private theorem hpT_g8_4_2 : buildWUTables 85 39 = (pB_g8_4_2, pT_g8_4_2) := rank_eq_85_39
private abbrev pB_g8_4_8 := baseRank_72_32
private abbrev pT_g8_4_8 := tailRank_72_32
private theorem hpT_g8_4_8 : buildWUTables 72 32 = (pB_g8_4_8, pT_g8_4_8) := rank_eq_72_32
private abbrev pB_g8_4_11 := baseRank_80_39
private abbrev pT_g8_4_11 := tailRank_80_39
private theorem hpT_g8_4_11 : buildWUTables 80 39 = (pB_g8_4_11, pT_g8_4_11) := rank_eq_80_39
private abbrev pB_g8_4_16 := baseRank_76_34
private abbrev pT_g8_4_16 := tailRank_76_34
private theorem hpT_g8_4_16 : buildWUTables 76 34 = (pB_g8_4_16, pT_g8_4_16) := rank_eq_76_34
private abbrev pB_g8_4_21 := baseRank_83_38
private abbrev pT_g8_4_21 := tailRank_83_38
private theorem hpT_g8_4_21 : buildWUTables 83 38 = (pB_g8_4_21, pT_g8_4_21) := rank_eq_83_38
private def pTbl_g8_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_4_0, pT_g8_4_0)
  | 2 => (pB_g8_4_2, pT_g8_4_2)
  | 8 => (pB_g8_4_8, pT_g8_4_8)
  | 11 => (pB_g8_4_11, pT_g8_4_11)
  | 16 => (pB_g8_4_16, pT_g8_4_16)
  | 21 => (pB_g8_4_21, pT_g8_4_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_4_4_2 : statsWU 296 85 39 = (478460, 80681140, 26355120, 16263163720) := groupStats_296_85_39
private def ivs_g8_4_4 : List AQInterval := [⟨2, 251, 5, 507531, 1735047, 21153859881, 20012099849, 0⟩, ⟨2, 214, 1, 1735048, 6560000, 678500373485, 678254295385, 0⟩]
private def mask_g8_4_4 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478460, 80681140, 26355120, 16263163720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_4 : checkProfileCanon true 4 8 4 ivs_g8_4_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_4) (mask := mask_g8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_4_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_5_2 : statsWU 295 85 39 = (476580, 80124660, 26249220, 16098445640) := groupStats_295_85_39
private def ivs_g8_4_5 : List AQInterval := [⟨2, 255, 5, 638602, 1810232, 0, 0, 0⟩, ⟨2, 230, 2, 1810233, 4211484, 449986373504, 449454964374, 0⟩, ⟨2, 291, 3, 4211485, 6560000, 0, 0, 0⟩]
private def mask_g8_4_5 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476580, 80124660, 26249220, 16098445640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_5 : checkProfileCanon true 5 8 4 ivs_g8_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_5) (mask := mask_g8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_5_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_6_2 : statsWU 294 85 39 = (474700, 79570060, 26143320, 15934838640) := groupStats_294_85_39
private def ivs_g8_4_6 : List AQInterval := [⟨2, 252, 5, 769673, 1644177, 0, 0, 0⟩, ⟨2, 259, 4, 1644178, 2959797, 21843812114, 20771263387, 0⟩, ⟨2, 235, 2, 2959798, 6560000, 0, 0, 0⟩]
private def mask_g8_4_6 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474700, 79570060, 26143320, 15934838640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_6 : checkProfileCanon true 6 8 4 ivs_g8_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_6) (mask := mask_g8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_6_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_7_2 : statsWU 293 85 39 = (472820, 79017340, 26037420, 15772338960) := groupStats_293_85_39
private def ivs_g8_4_7 : List AQInterval := [⟨2, 251, 5, 900744, 1340572, 0, 0, 0⟩, ⟨2, 250, 4, 1340573, 2409009, 107137660718, 104548554537, 0⟩, ⟨2, 237, 2, 2409010, 6560000, 21429104632, 21019700504, 0⟩]
private def mask_g8_4_7 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (472820, 79017340, 26037420, 15772338960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_7 : checkProfileCanon true 7 8 4 ivs_g8_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_7) (mask := mask_g8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_7_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_8_0 : statsWU 297 92 43 = (554400, 94673150, 33033220, 19203003050) := groupStats_297_92_43
private def ivs_g8_4_8 : List AQInterval := [⟨0, 264, 5, 1031815, 2030256, 10036233046, 8688044240, 0⟩, ⟨0, 270, 4, 2030257, 3345153, 8856672076, 7598765472, 0⟩, ⟨0, 240, 2, 3345154, 6560000, 0, 0, 0⟩]
private def mask_g8_4_8 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554400, 94673150, 33033220, 19203003050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_8 : checkProfileCanon true 8 8 4 ivs_g8_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_8) (mask := mask_g8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_8_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_9_0 : statsWU 296 92 43 = (552200, 94019750, 32898910, 19008943250) := groupStats_296_92_43
private def ivs_g8_4_9 : List AQInterval := [⟨0, 263, 5, 1162886, 1859226, 0, 0, 0⟩, ⟨0, 265, 4, 1859227, 3014431, 78643560759, 77378984928, 0⟩, ⟨0, 241, 2, 3014432, 6560000, 0, 0, 0⟩]
private def mask_g8_4_9 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552200, 94019750, 32898910, 19008943250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_9 : checkProfileCanon true 9 8 4 ivs_g8_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_9) (mask := mask_g8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_9_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_10_11 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private def ivs_g8_4_10 : List AQInterval := [⟨11, 247, 4, 1293957, 2580723, 28532669526, 27601910048, 0⟩, ⟨11, 229, 2, 2580724, 5208707, 164746727771, 164312986402, 0⟩, ⟨11, 295, 3, 5208708, 6560000, 0, 0, 0⟩]
private def mask_g8_4_10 (i : Nat) : Bool := (i == 11)
private def pSt_g8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_10 : checkProfileCanon true 10 8 4 ivs_g8_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_10) (mask := mask_g8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_10_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_11_2 : statsWU 289 85 39 = (465300, 76825260, 25613820, 15133338240) := groupStats_289_85_39
private def ivs_g8_4_11 : List AQInterval := [⟨2, 259, 4, 1425028, 2541763, 106781727269, 105019169356, 0⟩, ⟨2, 260, 3, 2541764, 4225872, 112851296966, 112030388334, 0⟩, ⟨2, 302, 3, 4225873, 6560000, 0, 0, 0⟩]
private def mask_g8_4_11 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465300, 76825260, 25613820, 15133338240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_11 : checkProfileCanon true 11 8 4 ivs_g8_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_11) (mask := mask_g8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_11_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_12_2 : statsWU 288 85 39 = (463420, 76281940, 25507920, 14976318760) := groupStats_288_85_39
private def ivs_g8_4_12 : List AQInterval := [⟨2, 263, 4, 1556099, 2745684, 70164285232, 68789496573, 0⟩, ⟨2, 238, 2, 2745685, 4681849, 356310663076, 355659305014, 0⟩, ⟨2, 304, 3, 4681850, 6560000, 0, 0, 0⟩]
private def mask_g8_4_12 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463420, 76281940, 25507920, 14976318760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_12 : checkProfileCanon true 12 8 4 ivs_g8_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_12) (mask := mask_g8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_12_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_13_2 : statsWU 287 85 39 = (461540, 75740500, 25402020, 14820384040) := groupStats_287_85_39
private def ivs_g8_4_13 : List AQInterval := [⟨2, 267, 4, 1687170, 2911038, 42060421579, 40946305683, 0⟩, ⟨2, 241, 2, 2911039, 5005240, 329553884311, 328899695837, 0⟩, ⟨2, 306, 3, 5005241, 6560000, 0, 0, 0⟩]
private def mask_g8_4_13 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461540, 75740500, 25402020, 14820384040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_13 : checkProfileCanon true 13 8 4 ivs_g8_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_13) (mask := mask_g8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_13_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_14_2 : statsWU 286 85 39 = (459660, 75200940, 25296120, 14665530320) := groupStats_286_85_39
private def ivs_g8_4_14 : List AQInterval := [⟨2, 271, 4, 1818241, 3052446, 18699408856, 17774219677, 0⟩, ⟨2, 243, 2, 3052447, 5172718, 315004323853, 314369153509, 0⟩, ⟨2, 307, 3, 5172719, 6560000, 0, 0, 0⟩]
private def mask_g8_4_14 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459660, 75200940, 25296120, 14665530320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_14 : checkProfileCanon true 14 8 4 ivs_g8_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_14) (mask := mask_g8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_14_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_15_2 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) := groupStats_285_85_39
private def ivs_g8_4_15 : List AQInterval := [⟨2, 274, 4, 1949312, 3124738, 0, 0, 0⟩, ⟨2, 242, 2, 3124739, 4956061, 319697898182, 318958909082, 0⟩, ⟨2, 309, 3, 4956062, 6560000, 0, 0, 0⟩]
private def mask_g8_4_15 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457780, 74663260, 25190220, 14511753840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_15 : checkProfileCanon true 15 8 4 ivs_g8_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_15) (mask := mask_g8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_15_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_16_2 : statsWU 284 85 39 = (455900, 74127460, 25084320, 14359050840) := groupStats_284_85_39
private def ivs_g8_4_16 : List AQInterval := [⟨2, 271, 4, 2080383, 2895098, 0, 0, 0⟩, ⟨2, 266, 3, 2895099, 4475698, 69384455500, 68370286080, 0⟩, ⟨2, 248, 2, 4475699, 6560000, 0, 0, 0⟩]
private def mask_g8_4_16 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455900, 74127460, 25084320, 14359050840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_16 : checkProfileCanon true 16 8 4 ivs_g8_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_16) (mask := mask_g8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_16_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_17_0 : statsWU 288 92 43 = (534600, 88871750, 31824430, 17503060850) := groupStats_288_92_43
private def ivs_g8_4_17 : List AQInterval := [⟨0, 281, 4, 2211454, 3335257, 32386023050, 30750575276, 0⟩, ⟨0, 279, 3, 3335258, 5149254, 54610645191, 53617458643, 0⟩, ⟨0, 307, 3, 5149255, 6560000, 0, 0, 0⟩]
private def mask_g8_4_17 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534600, 88871750, 31824430, 17503060850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_17 : checkProfileCanon true 17 8 4 ivs_g8_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_17) (mask := mask_g8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_17_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_18_0 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) := groupStats_287_92_43
private def ivs_g8_4_18 : List AQInterval := [⟨0, 285, 4, 2342525, 3477504, 3899669161, 2805325735, 0⟩, ⟨0, 282, 3, 3477505, 5319712, 30778108727, 29893480669, 0⟩, ⟨0, 308, 3, 5319713, 6560000, 0, 0, 0⟩]
private def mask_g8_4_18 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532400, 88238150, 31690120, 17320584050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_18 : checkProfileCanon true 18 8 4 ivs_g8_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_18) (mask := mask_g8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_18_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_19_0 : statsWU 286 92 43 = (530200, 87606750, 31555810, 17139372250) := groupStats_286_92_43
private def ivs_g8_4_19 : List AQInterval := [⟨0, 285, 4, 2473596, 3322406, 0, 0, 0⟩, ⟨0, 278, 3, 3322407, 4987855, 76291059584, 75307590639, 0⟩, ⟨0, 309, 3, 4987856, 6560000, 0, 0, 0⟩]
private def mask_g8_4_19 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530200, 87606750, 31555810, 17139372250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_19 : checkProfileCanon true 19 8 4 ivs_g8_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_19) (mask := mask_g8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_19_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_20_0 : statsWU 285 92 43 = (528000, 86977550, 31421500, 16959421050) := groupStats_285_92_43
private theorem hst_g8_4_20_11 : statsWU 264 80 39 = (378000, 57220660, 19621820, 10309376140) := groupStats_264_80_39
private def ivs_g8_4_20 : List AQInterval := [⟨0, 286, 4, 2604667, 2851969, 0, 0, 0⟩, ⟨11, 254, 3, 2851970, 4147522, 39122990691, 38199368511, 0⟩, ⟨11, 241, 2, 4147523, 6560000, 0, 0, 0⟩]
private def mask_g8_4_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528000, 86977550, 31421500, 16959421050)
  | 11 => (378000, 57220660, 19621820, 10309376140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_20 : checkProfileCanon true 20 8 4 ivs_g8_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_20) (mask := mask_g8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_20_0.symm | inr hi => subst hi; exact hst_g8_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_21_16 : statsWU 246 76 34 = (314545, 44472750, 15422435, 7472981180) := groupStats_246_76_34
private def ivs_g8_4_21 : List AQInterval := [⟨16, 245, 3, 2735738, 4633387, 25773597338, 25037502329, 0⟩, ⟨16, 224, 2, 4633388, 6560000, 0, 0, 0⟩]
private def mask_g8_4_21 (i : Nat) : Bool := (i == 16)
private def pSt_g8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (314545, 44472750, 15422435, 7472981180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_21 : checkProfileCanon true 21 8 4 ivs_g8_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_21) (mask := mask_g8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_16.symm)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_21_16.symm)
    (by decide +kernel)

private theorem hst_g8_4_22_16 : statsWU 245 76 34 = (313040, 44102520, 15346800, 7381904600) := groupStats_245_76_34
private def ivs_g8_4_22 : List AQInterval := [⟨16, 247, 3, 2866809, 4800763, 1354009713, 842780326, 0⟩, ⟨16, 226, 2, 4800764, 6560000, 0, 0, 0⟩]
private def mask_g8_4_22 (i : Nat) : Bool := (i == 16)
private def pSt_g8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (313040, 44102520, 15346800, 7381904600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_22 : checkProfileCanon true 22 8 4 ivs_g8_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_22) (mask := mask_g8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_16.symm)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_22_16.symm)
    (by decide +kernel)

private theorem hst_g8_4_23_11 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) := groupStats_261_80_39
private def ivs_g8_4_23 : List AQInterval := [⟨11, 259, 3, 2997880, 4164570, 40715154311, 38628421768, 0⟩, ⟨11, 245, 2, 4164571, 6560000, 46471034543, 46047457570, 0⟩]
private def mask_g8_4_23 (i : Nat) : Bool := (i == 11)
private def pSt_g8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372960, 55895140, 19353920, 9960761020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_23 : checkProfileCanon true 23 8 4 ivs_g8_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_23) (mask := mask_g8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_23_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_24_11 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) := groupStats_260_80_39
private def ivs_g8_4_24 : List AQInterval := [⟨11, 263, 3, 3128951, 4482391, 18189468391, 17265115409, 0⟩, ⟨11, 243, 2, 4482392, 6560000, 0, 0, 0⟩]
private def mask_g8_4_24 (i : Nat) : Bool := (i == 11)
private def pSt_g8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371280, 55456660, 19264620, 9846317740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_24 : checkProfileCanon true 24 8 4 ivs_g8_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_24) (mask := mask_g8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_25_11 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) := groupStats_259_80_39
private def ivs_g8_4_25 : List AQInterval := [⟨11, 266, 3, 3260022, 4637978, 6543551364, 5699589246, 0⟩, ⟨11, 244, 2, 4637979, 6560000, 0, 0, 0⟩]
private def mask_g8_4_25 (i : Nat) : Bool := (i == 11)
private def pSt_g8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369600, 55019860, 19175320, 9732749740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_25 : checkProfileCanon true 25 8 4 ivs_g8_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_25) (mask := mask_g8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_26_2 : statsWU 274 85 39 = (437100, 68872860, 24025320, 12890235040) := groupStats_274_85_39
private def ivs_g8_4_26 : List AQInterval := [⟨2, 278, 3, 3391093, 4643154, 62056418971, 60942540104, 0⟩, ⟨2, 256, 2, 4643155, 6560000, 16864010687, 16485617957, 0⟩]
private def mask_g8_4_26 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437100, 68872860, 24025320, 12890235040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_26 : checkProfileCanon true 26 8 4 ivs_g8_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_26) (mask := mask_g8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_26_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_27_2 : statsWU 273 85 39 = (435220, 68357740, 23919420, 12749092160) := groupStats_273_85_39
private def ivs_g8_4_27 : List AQInterval := [⟨2, 282, 3, 3522164, 4856486, 40739662810, 39868204446, 0⟩, ⟨2, 256, 2, 4856487, 6560000, 0, 0, 0⟩]
private def mask_g8_4_27 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435220, 68357740, 23919420, 12749092160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_27 : checkProfileCanon true 27 8 4 ivs_g8_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_27) (mask := mask_g8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_27_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_28_2 : statsWU 272 85 39 = (433340, 67844500, 23813520, 12608977640) := groupStats_272_85_39
private def ivs_g8_4_28 : List AQInterval := [⟨2, 285, 3, 3653235, 5026983, 17257816729, 16553592004, 0⟩, ⟨2, 257, 2, 5026984, 6560000, 0, 0, 0⟩]
private def mask_g8_4_28 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433340, 67844500, 23813520, 12608977640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_28 : checkProfileCanon true 28 8 4 ivs_g8_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_28) (mask := mask_g8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_28_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_29_2 : statsWU 271 85 39 = (431460, 67333140, 23707620, 12469887720) := groupStats_271_85_39
private def ivs_g8_4_29 : List AQInterval := [⟨2, 288, 3, 3784306, 5159623, 0, 0, 0⟩, ⟨2, 257, 2, 5159624, 6560000, 0, 0, 0⟩]
private def mask_g8_4_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431460, 67333140, 23707620, 12469887720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_29 : checkProfileCanon true 29 8 4 ivs_g8_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_29) (mask := mask_g8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_30_2 : statsWU 270 85 39 = (429580, 66823660, 23601720, 12331818640) := groupStats_270_85_39
private def ivs_g8_4_30 : List AQInterval := [⟨2, 292, 3, 3915377, 5217382, 822546669, 116319358, 0⟩, ⟨2, 258, 2, 5217383, 6560000, 0, 0, 0⟩]
private def mask_g8_4_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429580, 66823660, 23601720, 12331818640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_30 : checkProfileCanon true 30 8 4 ivs_g8_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_30) (mask := mask_g8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_31_2 : statsWU 269 85 39 = (427700, 66316060, 23495820, 12194766640) := groupStats_269_85_39
private def ivs_g8_4_31 : List AQInterval := [⟨2, 290, 3, 4046448, 4971273, 0, 0, 0⟩, ⟨2, 258, 2, 4971274, 6560000, 604635608, 238560151, 0⟩]
private def mask_g8_4_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427700, 66316060, 23495820, 12194766640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_31 : checkProfileCanon true 31 8 4 ivs_g8_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_31) (mask := mask_g8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_32_0 : statsWU 273 92 43 = (501600, 79598750, 29809780, 14896731850) := groupStats_273_92_43
private def ivs_g8_4_32 : List AQInterval := [⟨0, 302, 3, 4177519, 5760286, 696724463, 0, 0⟩, ⟨0, 265, 2, 5760287, 6560000, 0, 0, 0⟩]
private def mask_g8_4_32 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501600, 79598750, 29809780, 14896731850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_32 : checkProfileCanon true 32 8 4 ivs_g8_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_32) (mask := mask_g8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_32_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_33_0 : statsWU 272 92 43 = (499400, 78998150, 29675470, 14732768050) := groupStats_272_92_43
private def ivs_g8_4_33 : List AQInterval := [⟨0, 305, 3, 4308590, 5781681, 0, 0, 0⟩, ⟨0, 265, 2, 5781682, 6560000, 0, 0, 0⟩]
private def mask_g8_4_33 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499400, 78998150, 29675470, 14732768050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_33 : checkProfileCanon true 33 8 4 ivs_g8_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_33) (mask := mask_g8_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_33_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_34_0 : statsWU 271 92 43 = (497200, 78399750, 29541160, 14570003250) := groupStats_271_92_43
private def ivs_g8_4_34 : List AQInterval := [⟨0, 306, 3, 4439661, 5643563, 0, 0, 0⟩, ⟨0, 264, 2, 5643564, 6560000, 0, 0, 0⟩]
private def mask_g8_4_34 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497200, 78399750, 29541160, 14570003250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_34 : checkProfileCanon true 34 8 4 ivs_g8_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_34) (mask := mask_g8_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_34_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_35_0 : statsWU 270 92 43 = (495000, 77803550, 29406850, 14408433050) := groupStats_270_92_43
private def ivs_g8_4_35 : List AQInterval := [⟨0, 301, 3, 4570732, 5179044, 0, 0, 0⟩, ⟨0, 264, 2, 5179045, 6560000, 48943225658, 48457917358, 0⟩]
private def mask_g8_4_35 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495000, 77803550, 29406850, 14408433050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_35 : checkProfileCanon true 35 8 4 ivs_g8_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_35) (mask := mask_g8_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_35_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_36_8 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) := groupStats_181_72_32
private def ivs_g8_4_36 : List AQInterval := [⟨8, 209, 2, 4701803, 6560000, 0, 0, 0⟩]
private def mask_g8_4_36 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197538, 21276827, 9086220, 2665264327)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_36 : checkProfileCanon true 36 8 4 ivs_g8_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_36) (mask := mask_g8_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_36_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_37_8 : statsWU 180 72 32 = (196185, 21031934, 9021848, 2620938694) := groupStats_180_72_32
private def ivs_g8_4_37 : List AQInterval := [⟨8, 214, 2, 4832874, 5735705, 0, 0, 0⟩, ⟨8, 169, 1, 5735706, 6560000, 0, 0, 0⟩]
private def mask_g8_4_37 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196185, 21031934, 9021848, 2620938694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_37 : checkProfileCanon true 37 8 4 ivs_g8_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_37) (mask := mask_g8_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_37_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_38_21 : statsWU 236 83 38 = (350727, 48391655, 18744011, 7846805603) := groupStats_236_83_38
private def ivs_g8_4_38 : List AQInterval := [⟨21, 251, 2, 4963945, 5916676, 72671601435, 70613366803, 0⟩, ⟨21, 253, 2, 5916677, 6560000, 0, 0, 0⟩]
private def mask_g8_4_38 (i : Nat) : Bool := (i == 21)
private def pSt_g8_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (350727, 48391655, 18744011, 7846805603)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_38 : checkProfileCanon true 38 8 4 ivs_g8_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_38) (mask := mask_g8_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_21.symm)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_38_21.symm)
    (by decide +kernel)

private theorem hst_g8_4_39_21 : statsWU 235 83 38 = (348933, 47968271, 18645354, 7746886979) := groupStats_235_83_38
private def ivs_g8_4_39 : List AQInterval := [⟨21, 257, 2, 5095016, 6498253, 56813670265, 55502371981, 0⟩, ⟨21, 254, 2, 6498254, 6560000, 0, 0, 0⟩]
private def mask_g8_4_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (348933, 47968271, 18645354, 7746886979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_39 : checkProfileCanon true 39 8 4 ivs_g8_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_39) (mask := mask_g8_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_21.symm)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_4_40_21 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) := groupStats_234_83_38
private def ivs_g8_4_40 : List AQInterval := [⟨21, 256, 2, 5226087, 6560000, 23537745972, 23112563279, 0⟩]
private def mask_g8_4_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347139, 47546681, 18546697, 7647813329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_40 : checkProfileCanon true 40 8 4 ivs_g8_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_40) (mask := mask_g8_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_21.symm)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_4_41_21 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) := groupStats_233_83_38
private def ivs_g8_4_41 : List AQInterval := [⟨21, 255, 2, 5357158, 6560000, 2155649160, 1788452867, 0⟩]
private def mask_g8_4_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345345, 47126885, 18448040, 7549581065)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_41 : checkProfileCanon true 41 8 4 ivs_g8_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_41) (mask := mask_g8_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_21.symm)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_41_21.symm)
    (by decide +kernel)

private theorem hst_g8_4_42_11 : statsWU 242 80 39 = (341040, 47851300, 17657220, 7932755740) := groupStats_242_80_39
private def ivs_g8_4_42 : List AQInterval := [⟨11, 260, 2, 5488229, 6560000, 30243862894, 29302738115, 0⟩]
private def mask_g8_4_42 (i : Nat) : Bool := (i == 11)
private def pSt_g8_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (341040, 47851300, 17657220, 7932755740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_42 : checkProfileCanon true 42 8 4 ivs_g8_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_42) (mask := mask_g8_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_42_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_43_11 : statsWU 241 80 39 = (339360, 47444740, 17567920, 7834368220) := groupStats_241_80_39
private def ivs_g8_4_43 : List AQInterval := [⟨11, 259, 2, 5619300, 6560000, 18011022833, 17562837599, 0⟩]
private def mask_g8_4_43 (i : Nat) : Bool := (i == 11)
private def pSt_g8_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339360, 47444740, 17567920, 7834368220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_43 : checkProfileCanon true 43 8 4 ivs_g8_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_43) (mask := mask_g8_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_43_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_44_0 : statsWU 261 92 43 = (475200, 72536750, 28198060, 13007332250) := groupStats_261_92_43
private def ivs_g8_4_44 : List AQInterval := [⟨0, 272, 2, 5750371, 6560000, 104410349933, 103604892764, 0⟩]
private def mask_g8_4_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (475200, 72536750, 28198060, 13007332250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_44 : checkProfileCanon true 44 8 4 ivs_g8_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_44) (mask := mask_g8_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_45_2 : statsWU 255 85 39 = (401380, 59407060, 22013220, 10380726440) := groupStats_255_85_39
private def ivs_g8_4_45 : List AQInterval := [⟨2, 272, 2, 5881442, 6560000, 69556953634, 67146447761, 0⟩]
private def mask_g8_4_45 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (401380, 59407060, 22013220, 10380726440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_45 : checkProfileCanon true 45 8 4 ivs_g8_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_45) (mask := mask_g8_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_45_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_46_2 : statsWU 254 85 39 = (399500, 58927660, 21907320, 10258479440) := groupStats_254_85_39
private def ivs_g8_4_46 : List AQInterval := [⟨2, 272, 2, 6012513, 6560000, 28062121931, 27636294062, 0⟩]
private def mask_g8_4_46 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (399500, 58927660, 21907320, 10258479440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_46 : checkProfileCanon true 46 8 4 ivs_g8_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_46) (mask := mask_g8_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_46_2.symm)
    (by decide +kernel)

theorem groupHi_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g8_4_4, hpr_g8_4_4⟩
  | 5 => exact ⟨ivs_g8_4_5, hpr_g8_4_5⟩
  | 6 => exact ⟨ivs_g8_4_6, hpr_g8_4_6⟩
  | 7 => exact ⟨ivs_g8_4_7, hpr_g8_4_7⟩
  | 8 => exact ⟨ivs_g8_4_8, hpr_g8_4_8⟩
  | 9 => exact ⟨ivs_g8_4_9, hpr_g8_4_9⟩
  | 10 => exact ⟨ivs_g8_4_10, hpr_g8_4_10⟩
  | 11 => exact ⟨ivs_g8_4_11, hpr_g8_4_11⟩
  | 12 => exact ⟨ivs_g8_4_12, hpr_g8_4_12⟩
  | 13 => exact ⟨ivs_g8_4_13, hpr_g8_4_13⟩
  | 14 => exact ⟨ivs_g8_4_14, hpr_g8_4_14⟩
  | 15 => exact ⟨ivs_g8_4_15, hpr_g8_4_15⟩
  | 16 => exact ⟨ivs_g8_4_16, hpr_g8_4_16⟩
  | 17 => exact ⟨ivs_g8_4_17, hpr_g8_4_17⟩
  | 18 => exact ⟨ivs_g8_4_18, hpr_g8_4_18⟩
  | 19 => exact ⟨ivs_g8_4_19, hpr_g8_4_19⟩
  | 20 => exact ⟨ivs_g8_4_20, hpr_g8_4_20⟩
  | 21 => exact ⟨ivs_g8_4_21, hpr_g8_4_21⟩
  | 22 => exact ⟨ivs_g8_4_22, hpr_g8_4_22⟩
  | 23 => exact ⟨ivs_g8_4_23, hpr_g8_4_23⟩
  | 24 => exact ⟨ivs_g8_4_24, hpr_g8_4_24⟩
  | 25 => exact ⟨ivs_g8_4_25, hpr_g8_4_25⟩
  | 26 => exact ⟨ivs_g8_4_26, hpr_g8_4_26⟩
  | 27 => exact ⟨ivs_g8_4_27, hpr_g8_4_27⟩
  | 28 => exact ⟨ivs_g8_4_28, hpr_g8_4_28⟩
  | 29 => exact ⟨ivs_g8_4_29, hpr_g8_4_29⟩
  | 30 => exact ⟨ivs_g8_4_30, hpr_g8_4_30⟩
  | 31 => exact ⟨ivs_g8_4_31, hpr_g8_4_31⟩
  | 32 => exact ⟨ivs_g8_4_32, hpr_g8_4_32⟩
  | 33 => exact ⟨ivs_g8_4_33, hpr_g8_4_33⟩
  | 34 => exact ⟨ivs_g8_4_34, hpr_g8_4_34⟩
  | 35 => exact ⟨ivs_g8_4_35, hpr_g8_4_35⟩
  | 36 => exact ⟨ivs_g8_4_36, hpr_g8_4_36⟩
  | 37 => exact ⟨ivs_g8_4_37, hpr_g8_4_37⟩
  | 38 => exact ⟨ivs_g8_4_38, hpr_g8_4_38⟩
  | 39 => exact ⟨ivs_g8_4_39, hpr_g8_4_39⟩
  | 40 => exact ⟨ivs_g8_4_40, hpr_g8_4_40⟩
  | 41 => exact ⟨ivs_g8_4_41, hpr_g8_4_41⟩
  | 42 => exact ⟨ivs_g8_4_42, hpr_g8_4_42⟩
  | 43 => exact ⟨ivs_g8_4_43, hpr_g8_4_43⟩
  | 44 => exact ⟨ivs_g8_4_44, hpr_g8_4_44⟩
  | 45 => exact ⟨ivs_g8_4_45, hpr_g8_4_45⟩
  | 46 => exact ⟨ivs_g8_4_46, hpr_g8_4_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
