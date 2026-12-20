import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup42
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

private abbrev pB_g12_3_0 := baseRank_88_44
private abbrev pT_g12_3_0 := tailRank_88_44
private theorem hpT_g12_3_0 : buildWUTables 88 44 = (pB_g12_3_0, pT_g12_3_0) := rank_eq_88_44
private abbrev pB_g12_3_2 := baseRank_81_40
private abbrev pT_g12_3_2 := tailRank_81_40
private theorem hpT_g12_3_2 : buildWUTables 81 40 = (pB_g12_3_2, pT_g12_3_2) := rank_eq_81_40
private abbrev pB_g12_3_11 := baseRank_76_40
private abbrev pT_g12_3_11 := tailRank_76_40
private theorem hpT_g12_3_11 : buildWUTables 76 40 = (pB_g12_3_11, pT_g12_3_11) := rank_eq_76_40
private abbrev pB_g12_3_14 := baseRank_67_33
private abbrev pT_g12_3_14 := tailRank_67_33
private theorem hpT_g12_3_14 : buildWUTables 67 33 = (pB_g12_3_14, pT_g12_3_14) := rank_eq_67_33
private abbrev pB_g12_3_18 := baseRank_79_40
private abbrev pT_g12_3_18 := tailRank_79_40
private theorem hpT_g12_3_18 : buildWUTables 79 40 = (pB_g12_3_18, pT_g12_3_18) := rank_eq_79_40
private abbrev pB_g12_3_32 := baseRank_87_44
private abbrev pT_g12_3_32 := tailRank_87_44
private theorem hpT_g12_3_32 : buildWUTables 87 44 = (pB_g12_3_32, pT_g12_3_32) := rank_eq_87_44
private def pTbl_g12_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 18 => (pB_g12_3_18, pT_g12_3_18)
  | 32 => (pB_g12_3_32, pT_g12_3_32)
  | 0 => (pB_g12_3_0, pT_g12_3_0)
  | 2 => (pB_g12_3_2, pT_g12_3_2)
  | 11 => (pB_g12_3_11, pT_g12_3_11)
  | 14 => (pB_g12_3_14, pT_g12_3_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_3_9_2 : statsWU 291 81 40 = (433083, 71536472, 22820231, 14161106932) := groupStats_291_81_40
private def ivs_g12_3_9 : List AQInterval := [⟨2, 257, 3, 1149729, 3031861, 44680354139, 44180204011, 0⟩, ⟨2, 255, 3, 3031862, 3217742, 0, 0, 0⟩, ⟨2, 216, 1, 3217743, 6560000, 429138862278, 428951546562, 0⟩]
private def mask_g12_3_9 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433083, 71536472, 22820231, 14161106932)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_9 : checkProfileCanon true 9 12 3 ivs_g12_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_9) (mask := mask_g12_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_9_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_10_2 : statsWU 290 81 40 = (431361, 71035370, 22727530, 14015286250) := groupStats_290_81_40
private def ivs_g12_3_10 : List AQInterval := [⟨2, 256, 3, 1280800, 3198318, 0, 0, 0⟩, ⟨2, 257, 3, 3198319, 3233401, 0, 0, 0⟩, ⟨2, 217, 1, 3233402, 6560000, 432978860034, 432790177050, 0⟩]
private def mask_g12_3_10 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431361, 71035370, 22727530, 14015286250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_10 : checkProfileCanon true 10 12 3 ivs_g12_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_10) (mask := mask_g12_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_10_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_11_2 : statsWU 289 81 40 = (429639, 70535990, 22634829, 13870466050) := groupStats_289_81_40
private def ivs_g12_3_11 : List AQInterval := [⟨2, 261, 3, 1411871, 3275172, 0, 0, 0⟩, ⟨2, 220, 1, 3275173, 6560000, 459359651058, 459164131734, 0⟩]
private def mask_g12_3_11 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429639, 70535990, 22634829, 13870466050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_11 : checkProfileCanon true 11 12 3 ivs_g12_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_11) (mask := mask_g12_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_11_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_12_2 : statsWU 288 81 40 = (427917, 70038332, 22542128, 13726642888) := groupStats_288_81_40
private def ivs_g12_3_12 : List AQInterval := [⟨2, 261, 3, 1542942, 3158668, 0, 0, 0⟩, ⟨2, 255, 2, 3158669, 5716573, 146063237166, 145742271003, 0⟩, ⟨2, 254, 2, 5716574, 6209788, 0, 0, 0⟩, ⟨2, 262, 2, 6209789, 6560000, 0, 0, 0⟩]
private def mask_g12_3_12 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427917, 70038332, 22542128, 13726642888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_12 : checkProfileCanon true 12 12 3 ivs_g12_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_12) (mask := mask_g12_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_12_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_13_2 : statsWU 287 81 40 = (426195, 69542396, 22449427, 13583813320) := groupStats_287_81_40
private def ivs_g12_3_13 : List AQInterval := [⟨2, 258, 3, 1674013, 2961201, 0, 0, 0⟩, ⟨2, 249, 2, 2961202, 5181210, 153605655021, 153290841564, 0⟩, ⟨2, 249, 2, 5181211, 5714654, 0, 0, 0⟩, ⟨2, 259, 2, 5714655, 6560000, 0, 0, 0⟩]
private def mask_g12_3_13 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426195, 69542396, 22449427, 13583813320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_13 : checkProfileCanon true 13 12 3 ivs_g12_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_13) (mask := mask_g12_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_13_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_14_0 : statsWU 291 88 44 = (502200, 83776950, 28697460, 16634034450) := groupStats_291_88_44
private def ivs_g12_3_14 : List AQInterval := [⟨0, 267, 3, 1805084, 3344004, 54881781052, 54311649749, 0⟩, ⟨0, 266, 3, 3344005, 3609222, 0, 0, 0⟩, ⟨0, 264, 2, 3609223, 6210048, 189551111535, 189174874635, 0⟩, ⟨0, 261, 2, 6210049, 6560000, 0, 0, 0⟩]
private def mask_g12_3_14 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502200, 83776950, 28697460, 16634034450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_14 : checkProfileCanon true 14 12 3 ivs_g12_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_14) (mask := mask_g12_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_14_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_15_0 : statsWU 290 88 44 = (500175, 83187675, 28578990, 16462555425) := groupStats_290_88_44
private def ivs_g12_3_15 : List AQInterval := [⟨0, 268, 3, 1936155, 3619985, 0, 0, 0⟩, ⟨0, 269, 3, 3619986, 3657387, 0, 0, 0⟩, ⟨0, 265, 2, 3657388, 6329056, 166952716623, 166581303273, 0⟩, ⟨0, 263, 2, 6329057, 6560000, 0, 0, 0⟩]
private def mask_g12_3_15 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500175, 83187675, 28578990, 16462555425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_15 : checkProfileCanon true 15 12 3 ivs_g12_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_15) (mask := mask_g12_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_15_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_16_0 : statsWU 289 88 44 = (498150, 82600425, 28460520, 16292252925) := groupStats_289_88_44
private def ivs_g12_3_16 : List AQInterval := [⟨0, 273, 3, 2067226, 3659491, 0, 0, 0⟩, ⟨0, 264, 2, 3659492, 6226421, 163829521722, 163460520147, 0⟩, ⟨0, 263, 2, 6226422, 6560000, 0, 0, 0⟩]
private def mask_g12_3_16 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498150, 82600425, 28460520, 16292252925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_16 : checkProfileCanon true 16 12 3 ivs_g12_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_16) (mask := mask_g12_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_16_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_17_0 : statsWU 288 88 44 = (496125, 82015200, 28342050, 16123122900) := groupStats_288_88_44
private def ivs_g12_3_17 : List AQInterval := [⟨0, 269, 3, 2198297, 3380795, 0, 0, 0⟩, ⟨0, 255, 2, 3380796, 5385503, 187544747358, 187182981108, 0⟩, ⟨0, 256, 2, 5385504, 6021165, 0, 0, 0⟩, ⟨0, 263, 2, 6021166, 6560000, 0, 0, 0⟩]
private def mask_g12_3_17 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 82015200, 28342050, 16123122900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_17 : checkProfileCanon true 17 12 3 ivs_g12_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_17) (mask := mask_g12_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_17_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_18_0 : statsWU 287 88 44 = (494100, 81432000, 28223580, 15955161300) := groupStats_287_88_44
private theorem hst_g12_3_18_11 : statsWU 266 76 40 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_40
private def ivs_g12_3_18 : List AQInterval := [⟨0, 269, 3, 2329368, 2945647, 0, 0, 0⟩, ⟨11, 237, 2, 2945648, 4944072, 47153366505, 46892508921, 0⟩, ⟨11, 239, 2, 4944073, 5459717, 0, 0, 0⟩, ⟨11, 255, 2, 5459718, 6560000, 0, 0, 0⟩]
private def mask_g12_3_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494100, 81432000, 28223580, 15955161300)
  | 11 => (348309, 52750308, 17205773, 9554991966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_18 : checkProfileCanon true 18 12 3 ivs_g12_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_18) (mask := mask_g12_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_3_0.symm | inr hi => subst hi; exact hpT_g12_3_11.symm)
    (by intro i hi; unfold mask_g12_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_3_18_0.symm | inr hi => subst hi; exact hst_g12_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g12_3_19_14 : statsWU 255 67 33 = (264775, 38075835, 11546570, 6593982185) := groupStats_255_67_33
private def ivs_g12_3_19 : List AQInterval := [⟨14, 233, 2, 2460439, 5407752, 55465069338, 55247515323, 0⟩, ⟨14, 233, 2, 5407753, 5998584, 0, 0, 0⟩, ⟨14, 242, 2, 5998585, 6560000, 0, 0, 0⟩]
private def mask_g12_3_19 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264775, 38075835, 11546570, 6593982185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_19 : checkProfileCanon true 19 12 3 ivs_g12_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_19) (mask := mask_g12_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_19_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_20_14 : statsWU 254 67 33 = (263585, 37772385, 11493615, 6516602435) := groupStats_254_67_33
private def ivs_g12_3_20 : List AQInterval := [⟨14, 235, 2, 2591510, 5576537, 44041069338, 43824932613, 0⟩, ⟨14, 235, 2, 5576538, 6060315, 0, 0, 0⟩, ⟨14, 244, 2, 6060316, 6560000, 0, 0, 0⟩]
private def mask_g12_3_20 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263585, 37772385, 11493615, 6516602435)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_20 : checkProfileCanon true 20 12 3 ivs_g12_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_20) (mask := mask_g12_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_20_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_21_14 : statsWU 253 67 33 = (262395, 37470125, 11440660, 6439828395) := groupStats_253_67_33
private def ivs_g12_3_21 : List AQInterval := [⟨14, 239, 2, 2722581, 5601038, 48469856462, 48248058517, 0⟩, ⟨14, 237, 2, 5601039, 6112828, 0, 0, 0⟩, ⟨14, 245, 2, 6112829, 6560000, 0, 0, 0⟩]
private def mask_g12_3_21 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262395, 37470125, 11440660, 6439828395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_21 : checkProfileCanon true 21 12 3 ivs_g12_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_21) (mask := mask_g12_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_22_14 : statsWU 252 67 33 = (261205, 37169055, 11387705, 6363657685) := groupStats_252_67_33
private def ivs_g12_3_22 : List AQInterval := [⟨14, 241, 2, 2853652, 5761441, 37045856462, 36825475807, 0⟩, ⟨14, 239, 2, 5761442, 6154856, 0, 0, 0⟩, ⟨14, 247, 2, 6154857, 6560000, 0, 0, 0⟩]
private def mask_g12_3_22 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261205, 37169055, 11387705, 6363657685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_22 : checkProfileCanon true 22 12 3 ivs_g12_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_22) (mask := mask_g12_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_23_14 : statsWU 251 67 33 = (260015, 36869175, 11334750, 6288087925) := groupStats_251_67_33
private def ivs_g12_3_23 : List AQInterval := [⟨14, 237, 2, 2984723, 5935671, 0, 0, 0⟩, ⟨14, 240, 2, 5935672, 6123779, 0, 0, 0⟩, ⟨14, 249, 2, 6123780, 6560000, 0, 0, 0⟩]
private def mask_g12_3_23 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260015, 36869175, 11334750, 6288087925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_23 : checkProfileCanon true 23 12 3 ivs_g12_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_23) (mask := mask_g12_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_24_14 : statsWU 250 67 33 = (258825, 36570485, 11281795, 6213116735) := groupStats_250_67_33
private def ivs_g12_3_24 : List AQInterval := [⟨14, 241, 2, 3115794, 6079698, 0, 0, 0⟩, ⟨14, 252, 2, 6079699, 6560000, 0, 0, 0⟩]
private def mask_g12_3_24 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258825, 36570485, 11281795, 6213116735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_24 : checkProfileCanon true 24 12 3 ivs_g12_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_24) (mask := mask_g12_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_25_11 : statsWU 259 76 40 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_40
private theorem hst_g12_3_25_14 : statsWU 249 67 33 = (257635, 36272985, 11228840, 6138741735) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 67 33 = (39865, 1865325, 1538075, 94607975)) (by decide +kernel : tailPlate 67 33 = (1190, 52955)) (by decide +kernel)
private def ivs_g12_3_25 : List AQInterval := [⟨14, 244, 2, 3246865, 6122944, 0, 0, 0⟩, ⟨11, 266, 2, 6122945, 6560000, 0, 0, 0⟩]
private def mask_g12_3_25 (i : Nat) : Bool := (i == 11) || (((i == 14)))
private def pSt_g12_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337662, 49950147, 16668054, 8818507035)
  | 14 => (257635, 36272985, 11228840, 6138741735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_25 : checkProfileCanon true 25 12 3 ivs_g12_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_25) (mask := mask_g12_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_3_11.symm | inr hi => subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_3_25_11.symm | inr hi => subst hi; exact hst_g12_3_25_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_26_11 : statsWU 258 76 40 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_40
private def ivs_g12_3_26 : List AQInterval := [⟨11, 250, 2, 3377936, 5011896, 60997314563, 60713087971, 0⟩, ⟨11, 249, 2, 5011897, 5827582, 0, 0, 0⟩, ⟨11, 261, 2, 5827583, 6560000, 0, 0, 0⟩]
private def mask_g12_3_26 (i : Nat) : Bool := (i == 11)
private def pSt_g12_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336141, 49556208, 16591237, 8716476834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_26 : checkProfileCanon true 26 12 3 ivs_g12_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_26) (mask := mask_g12_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_11.symm)
    (by intro i hi; unfold mask_g12_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_3_27_11 : statsWU 257 76 40 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_40
private def ivs_g12_3_27 : List AQInterval := [⟨11, 249, 2, 3509007, 5481221, 26213342366, 25947058189, 0⟩, ⟨11, 251, 2, 5481222, 5910298, 0, 0, 0⟩, ⟨11, 262, 2, 5910299, 6560000, 0, 0, 0⟩]
private def mask_g12_3_27 (i : Nat) : Bool := (i == 11)
private def pSt_g12_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_27 : checkProfileCanon true 27 12 3 ivs_g12_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_27) (mask := mask_g12_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_11.symm)
    (by intro i hi; unfold mask_g12_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_3_28_11 : statsWU 256 76 40 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_40
private def ivs_g12_3_28 : List AQInterval := [⟨11, 252, 2, 3640078, 5708489, 18183338366, 17917060144, 0⟩, ⟨11, 254, 2, 5708490, 6052010, 0, 0, 0⟩, ⟨11, 263, 2, 6052011, 6560000, 0, 0, 0⟩]
private def mask_g12_3_28 (i : Nat) : Bool := (i == 11)
private def pSt_g12_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_28 : checkProfileCanon true 28 12 3 ivs_g12_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_28) (mask := mask_g12_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_11.symm)
    (by intro i hi; unfold mask_g12_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_3_29_11 : statsWU 255 76 40 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_40
private def ivs_g12_3_29 : List AQInterval := [⟨11, 257, 2, 3771149, 5832339, 23585318503, 23310082373, 0⟩, ⟨11, 256, 2, 5832340, 6113668, 0, 0, 0⟩, ⟨11, 265, 2, 6113669, 6560000, 0, 0, 0⟩]
private def mask_g12_3_29 (i : Nat) : Bool := (i == 11)
private def pSt_g12_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_29 : checkProfileCanon true 29 12 3 ivs_g12_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_29) (mask := mask_g12_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_11.symm)
    (by intro i hi; unfold mask_g12_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_3_30_11 : statsWU 254 76 40 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_40
private def ivs_g12_3_30 : List AQInterval := [⟨11, 259, 2, 3902220, 5994559, 14459318503, 14185893884, 0⟩, ⟨11, 257, 2, 5994560, 6100598, 0, 0, 0⟩, ⟨11, 267, 2, 6100599, 6560000, 0, 0, 0⟩]
private def mask_g12_3_30 (i : Nat) : Bool := (i == 11)
private def pSt_g12_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_30 : checkProfileCanon true 30 12 3 ivs_g12_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_30) (mask := mask_g12_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_11.symm)
    (by intro i hi; unfold mask_g12_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_30_11.symm)
    (by decide +kernel)

private theorem hst_g12_3_31_2 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private theorem hst_g12_3_31_18 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_40
private def ivs_g12_3_31 : List AQInterval := [⟨18, 250, 2, 4033291, 6220479, 13413728147, 13145338282, 0⟩, ⟨2, 284, 2, 6220480, 6560000, 0, 0, 0⟩]
private def mask_g12_3_31 (i : Nat) : Bool := (i == 2) || (((i == 18)))
private def pSt_g12_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395199, 60910010, 20780809, 11178859510)
  | 18 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_31 : checkProfileCanon true 31 12 3 ivs_g12_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_31) (mask := mask_g12_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_3_2.symm | inr hi => subst hi; exact hpT_g12_3_18.symm)
    (by intro i hi; unfold mask_g12_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_3_31_2.symm | inr hi => subst hi; exact hst_g12_3_31_18.symm)
    (by decide +kernel)

private theorem hst_g12_3_32_2 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private def ivs_g12_3_32 : List AQInterval := [⟨2, 268, 2, 4164362, 6016816, 69992823846, 69676007127, 0⟩, ⟨2, 269, 2, 6016817, 6505149, 0, 0, 0⟩, ⟨2, 270, 2, 6505150, 6560000, 0, 0, 0⟩]
private def mask_g12_3_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_32 : checkProfileCanon true 32 12 3 ivs_g12_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_32) (mask := mask_g12_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_33_2 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g12_3_33 : List AQInterval := [⟨2, 271, 2, 4295433, 6244997, 55695219423, 55378420569, 0⟩, ⟨2, 272, 2, 6244998, 6560000, 0, 0, 0⟩]
private def mask_g12_3_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_33 : checkProfileCanon true 33 12 3 ivs_g12_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_33) (mask := mask_g12_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_34_2 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_40
private def ivs_g12_3_34 : List AQInterval := [⟨2, 274, 2, 4426504, 6463988, 41397615010, 41080837991, 0⟩, ⟨2, 274, 2, 6463989, 6560000, 0, 0, 0⟩]
private def mask_g12_3_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_34 : checkProfileCanon true 34 12 3 ivs_g12_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_34) (mask := mask_g12_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_35_2 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_40
private def ivs_g12_3_35 : List AQInterval := [⟨2, 275, 2, 4557575, 6560000, 22632819423, 22320122373, 0⟩]
private def mask_g12_3_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_35 : checkProfileCanon true 35 12 3 ivs_g12_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_35) (mask := mask_g12_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_36_2 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_40
private def ivs_g12_3_36 : List AQInterval := [⟨2, 274, 2, 4688646, 6560000, 0, 0, 0⟩]
private def mask_g12_3_36 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386589, 58611140, 20317304, 10565044000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_36 : checkProfileCanon true 36 12 3 ivs_g12_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_36) (mask := mask_g12_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_36_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_37_2 : statsWU 263 81 40 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_40
private def ivs_g12_3_37 : List AQInterval := [⟨2, 275, 2, 4819717, 6560000, 0, 0, 0⟩]
private def mask_g12_3_37 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384867, 58156532, 20224603, 10445027488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_37 : checkProfileCanon true 37 12 3 ivs_g12_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_37) (mask := mask_g12_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_37_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_38_2 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_40
private def ivs_g12_3_38 : List AQInterval := [⟨2, 276, 2, 4950788, 6560000, 0, 0, 0⟩]
private def mask_g12_3_38 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383145, 57703646, 20131902, 10325918470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_38 : checkProfileCanon true 38 12 3 ivs_g12_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_38) (mask := mask_g12_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_38_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_39_2 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_40
private def ivs_g12_3_39 : List AQInterval := [⟨2, 278, 2, 5081859, 6560000, 0, 0, 0⟩]
private def mask_g12_3_39 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381423, 57252482, 20039201, 10207713502)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_39 : checkProfileCanon true 39 12 3 ivs_g12_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_39) (mask := mask_g12_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_39_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_40_2 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_40
private def ivs_g12_3_40 : List AQInterval := [⟨2, 282, 2, 5212930, 6560000, 0, 0, 0⟩]
private def mask_g12_3_40 (i : Nat) : Bool := (i == 2)
private def pSt_g12_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (379701, 56803040, 19946500, 10090409140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_40 : checkProfileCanon true 40 12 3 ivs_g12_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_40) (mask := mask_g12_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_2.symm)
    (by intro i hi; unfold mask_g12_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_40_2.symm)
    (by decide +kernel)

private theorem hst_g12_3_41_0 : statsWU 264 88 44 = (447525, 68577300, 25498770, 12405214800) := groupStats_264_88_44
private def ivs_g12_3_41 : List AQInterval := [⟨0, 277, 2, 5344001, 6560000, 0, 0, 0⟩]
private def mask_g12_3_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447525, 68577300, 25498770, 12405214800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_41 : checkProfileCanon true 41 12 3 ivs_g12_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_41) (mask := mask_g12_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_41_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_42_0 : statsWU 263 88 44 = (445500, 68042700, 25380300, 12264080400) := groupStats_263_88_44
private def ivs_g12_3_42 : List AQInterval := [⟨0, 278, 2, 5475072, 6560000, 994331950, 649592633, 0⟩]
private def mask_g12_3_42 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445500, 68042700, 25380300, 12264080400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_42 : checkProfileCanon true 42 12 3 ivs_g12_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_42) (mask := mask_g12_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_42_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_43_0 : statsWU 262 88 44 = (443475, 67510125, 25261830, 12124013175) := groupStats_262_88_44
private def ivs_g12_3_43 : List AQInterval := [⟨0, 280, 2, 5606143, 6560000, 0, 0, 0⟩]
private def mask_g12_3_43 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443475, 67510125, 25261830, 12124013175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_43 : checkProfileCanon true 43 12 3 ivs_g12_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_43) (mask := mask_g12_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_43_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_44_0 : statsWU 261 88 44 = (441450, 66979575, 25143360, 11985009075) := groupStats_261_88_44
private def ivs_g12_3_44 : List AQInterval := [⟨0, 282, 2, 5737214, 6560000, 0, 0, 0⟩]
private def mask_g12_3_44 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441450, 66979575, 25143360, 11985009075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_44 : checkProfileCanon true 44 12 3 ivs_g12_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_44) (mask := mask_g12_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_44_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_45_0 : statsWU 260 88 44 = (439425, 66451050, 25024890, 11847064050) := groupStats_260_88_44
private def ivs_g12_3_45 : List AQInterval := [⟨0, 285, 2, 5868285, 6560000, 0, 0, 0⟩]
private def mask_g12_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439425, 66451050, 25024890, 11847064050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_45 : checkProfileCanon true 45 12 3 ivs_g12_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_45) (mask := mask_g12_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_46_0 : statsWU 259 88 44 = (437400, 65924550, 24906420, 11710174050) := groupStats_259_88_44
private theorem hst_g12_3_46_32 : statsWU 288 87 44 = (486090, 80242800, 27458970, 15767648490) := groupStats_288_87_44
private def ivs_g12_3_46 : List AQInterval := [⟨0, 293, 2, 5999356, 6532608, 0, 0, 0⟩, ⟨32, 301, 2, 6532609, 6560000, 0, 0, 0⟩]
private def mask_g12_3_46 (i : Nat) : Bool := (i == 0) || (((i == 32)))
private def pSt_g12_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437400, 65924550, 24906420, 11710174050)
  | 32 => (486090, 80242800, 27458970, 15767648490)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_46 : checkProfileCanon true 46 12 3 ivs_g12_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_46) (mask := mask_g12_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_3_0.symm | inr hi => subst hi; exact hpT_g12_3_32.symm)
    (by intro i hi; unfold mask_g12_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_3_46_0.symm | inr hi => subst hi; exact hst_g12_3_46_32.symm)
    (by decide +kernel)

theorem groupHi_12_3_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 12 3 ivs = true := by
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
  | 9 => exact ⟨ivs_g12_3_9, hpr_g12_3_9⟩
  | 10 => exact ⟨ivs_g12_3_10, hpr_g12_3_10⟩
  | 11 => exact ⟨ivs_g12_3_11, hpr_g12_3_11⟩
  | 12 => exact ⟨ivs_g12_3_12, hpr_g12_3_12⟩
  | 13 => exact ⟨ivs_g12_3_13, hpr_g12_3_13⟩
  | 14 => exact ⟨ivs_g12_3_14, hpr_g12_3_14⟩
  | 15 => exact ⟨ivs_g12_3_15, hpr_g12_3_15⟩
  | 16 => exact ⟨ivs_g12_3_16, hpr_g12_3_16⟩
  | 17 => exact ⟨ivs_g12_3_17, hpr_g12_3_17⟩
  | 18 => exact ⟨ivs_g12_3_18, hpr_g12_3_18⟩
  | 19 => exact ⟨ivs_g12_3_19, hpr_g12_3_19⟩
  | 20 => exact ⟨ivs_g12_3_20, hpr_g12_3_20⟩
  | 21 => exact ⟨ivs_g12_3_21, hpr_g12_3_21⟩
  | 22 => exact ⟨ivs_g12_3_22, hpr_g12_3_22⟩
  | 23 => exact ⟨ivs_g12_3_23, hpr_g12_3_23⟩
  | 24 => exact ⟨ivs_g12_3_24, hpr_g12_3_24⟩
  | 25 => exact ⟨ivs_g12_3_25, hpr_g12_3_25⟩
  | 26 => exact ⟨ivs_g12_3_26, hpr_g12_3_26⟩
  | 27 => exact ⟨ivs_g12_3_27, hpr_g12_3_27⟩
  | 28 => exact ⟨ivs_g12_3_28, hpr_g12_3_28⟩
  | 29 => exact ⟨ivs_g12_3_29, hpr_g12_3_29⟩
  | 30 => exact ⟨ivs_g12_3_30, hpr_g12_3_30⟩
  | 31 => exact ⟨ivs_g12_3_31, hpr_g12_3_31⟩
  | 32 => exact ⟨ivs_g12_3_32, hpr_g12_3_32⟩
  | 33 => exact ⟨ivs_g12_3_33, hpr_g12_3_33⟩
  | 34 => exact ⟨ivs_g12_3_34, hpr_g12_3_34⟩
  | 35 => exact ⟨ivs_g12_3_35, hpr_g12_3_35⟩
  | 36 => exact ⟨ivs_g12_3_36, hpr_g12_3_36⟩
  | 37 => exact ⟨ivs_g12_3_37, hpr_g12_3_37⟩
  | 38 => exact ⟨ivs_g12_3_38, hpr_g12_3_38⟩
  | 39 => exact ⟨ivs_g12_3_39, hpr_g12_3_39⟩
  | 40 => exact ⟨ivs_g12_3_40, hpr_g12_3_40⟩
  | 41 => exact ⟨ivs_g12_3_41, hpr_g12_3_41⟩
  | 42 => exact ⟨ivs_g12_3_42, hpr_g12_3_42⟩
  | 43 => exact ⟨ivs_g12_3_43, hpr_g12_3_43⟩
  | 44 => exact ⟨ivs_g12_3_44, hpr_g12_3_44⟩
  | 45 => exact ⟨ivs_g12_3_45, hpr_g12_3_45⟩
  | 46 => exact ⟨ivs_g12_3_46, hpr_g12_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
