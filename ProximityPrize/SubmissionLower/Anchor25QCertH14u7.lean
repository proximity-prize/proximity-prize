import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g14_7_0 := baseRank_86_40
private abbrev pT_g14_7_0 := tailRank_86_40
private theorem hpT_g14_7_0 : buildWUTables 86 40 = (pB_g14_7_0, pT_g14_7_0) := rank_eq_86_40
private abbrev pB_g14_7_1 := baseRank_57_24
private abbrev pT_g14_7_1 := tailRank_57_24
private theorem hpT_g14_7_1 : buildWUTables 57 24 = (pB_g14_7_1, pT_g14_7_1) := rank_eq_57_24
private abbrev pB_g14_7_2 := baseRank_79_36
private abbrev pT_g14_7_2 := tailRank_79_36
private theorem hpT_g14_7_2 : buildWUTables 79 36 = (pB_g14_7_2, pT_g14_7_2) := rank_eq_79_36
private abbrev pB_g14_7_11 := baseRank_74_36
private abbrev pT_g14_7_11 := tailRank_74_36
private theorem hpT_g14_7_11 : buildWUTables 74 36 = (pB_g14_7_11, pT_g14_7_11) := rank_eq_74_36
private abbrev pB_g14_7_13 := baseRank_49_21
private abbrev pT_g14_7_13 := tailRank_49_21
private theorem hpT_g14_7_13 : buildWUTables 49 21 = (pB_g14_7_13, pT_g14_7_13) := rank_eq_49_21
private abbrev pB_g14_7_17 := baseRank_54_24
private abbrev pT_g14_7_17 := tailRank_54_24
private theorem hpT_g14_7_17 : buildWUTables 54 24 = (pB_g14_7_17, pT_g14_7_17) := rank_eq_54_24
private abbrev pB_g14_7_39 := baseRank_98_47
private abbrev pT_g14_7_39 := tailRank_98_47
private theorem hpT_g14_7_39 : buildWUTables 98 47 = (pB_g14_7_39, pT_g14_7_39) := rank_eq_98_47
private abbrev pB_g14_7_8 := baseRank_66_29
private abbrev pT_g14_7_8 := tailRank_66_29
private theorem hpT_g14_7_8 : buildWUTables 66 29 = (pB_g14_7_8, pT_g14_7_8) := rank_eq_66_29
private abbrev pB_g14_7_32 := baseRank_85_40
private abbrev pT_g14_7_32 := tailRank_85_40
private theorem hpT_g14_7_32 : buildWUTables 85 40 = (pB_g14_7_32, pT_g14_7_32) := rank_eq_85_40
private def pTbl_g14_7 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 8 => (pB_g14_7_8, pT_g14_7_8)
  | 32 => (pB_g14_7_32, pT_g14_7_32)
  | 0 => (pB_g14_7_0, pT_g14_7_0)
  | 1 => (pB_g14_7_1, pT_g14_7_1)
  | 2 => (pB_g14_7_2, pT_g14_7_2)
  | 11 => (pB_g14_7_11, pT_g14_7_11)
  | 13 => (pB_g14_7_13, pT_g14_7_13)
  | 17 => (pB_g14_7_17, pT_g14_7_17)
  | 39 => (pB_g14_7_39, pT_g14_7_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_7_7_0 : statsWU 298 86 40 = (493312, 83797522, 27515428, 17008268538) := groupStats_298_86_40
private theorem hst_g14_7_7_11 : statsWU 277 74 36 = (347763, 54425150, 16746607, 10242507314) := groupStats_277_74_36
private def ivs_g14_7_7 : List AQInterval := [⟨0, 246, 3, 880941, 1884508, 0, 0, 0⟩, ⟨11, 233, 2, 1884509, 4431451, 45369334374, 45096074907, 0⟩, ⟨11, 233, 2, 4431452, 4826366, 0, 0, 0⟩, ⟨11, 211, 1, 4826367, 6560000, 0, 0, 0⟩]
private def mask_g14_7_7 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_7_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493312, 83797522, 27515428, 17008268538)
  | 11 => (347763, 54425150, 16746607, 10242507314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_7 : checkProfileCanon true 7 14 7 ivs_g14_7_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_7) (mask := mask_g14_7_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_7_0.symm | inr hi => subst hi; exact hst_g14_7_7_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_8_0 : statsWU 297 86 40 = (491385, 83223276, 27405507, 16837143230) := groupStats_297_86_40
private theorem hst_g14_7_8_11 : statsWU 276 74 36 = (346320, 54025439, 16675678, 10131787367) := groupStats_276_74_36
private def ivs_g14_7_8 : List AQInterval := [⟨0, 249, 3, 1012012, 1710357, 0, 0, 0⟩, ⟨11, 230, 2, 1710358, 4098357, 53353338366, 53080078899, 0⟩, ⟨11, 230, 2, 4098358, 4557126, 0, 0, 0⟩, ⟨11, 209, 1, 4557127, 6560000, 0, 0, 0⟩]
private def mask_g14_7_8 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_7_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (491385, 83223276, 27405507, 16837143230)
  | 11 => (346320, 54025439, 16675678, 10131787367)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_8 : checkProfileCanon true 8 14 7 ivs_g14_7_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_8) (mask := mask_g14_7_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_8_0.symm | inr hi => subst hi; exact hst_g14_7_8_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_9_0 : statsWU 296 86 40 = (489458, 82650957, 27295586, 16667164487) := groupStats_296_86_40
private theorem hst_g14_7_9_11 : statsWU 275 74 36 = (344877, 53627171, 16604749, 10021865399) := groupStats_275_74_36
private def ivs_g14_7_9 : List AQInterval := [⟨0, 251, 3, 1143083, 1647282, 0, 0, 0⟩, ⟨11, 229, 2, 1647283, 3868700, 62685334374, 62408637681, 0⟩, ⟨11, 229, 2, 3868701, 4432372, 0, 0, 0⟩, ⟨11, 208, 1, 4432373, 6560000, 0, 0, 0⟩]
private def mask_g14_7_9 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_7_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (489458, 82650957, 27295586, 16667164487)
  | 11 => (344877, 53627171, 16604749, 10021865399)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_9 : checkProfileCanon true 9 14 7 ivs_g14_7_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_9) (mask := mask_g14_7_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_9_0.symm | inr hi => subst hi; exact hst_g14_7_9_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_10_0 : statsWU 295 86 40 = (487531, 82080565, 27185665, 16498328455) := groupStats_295_86_40
private theorem hst_g14_7_10_11 : statsWU 274 74 36 = (343434, 53230346, 16533820, 9912738524) := groupStats_274_74_36
private def ivs_g14_7_10 : List AQInterval := [⟨0, 253, 3, 1274154, 1631405, 0, 0, 0⟩, ⟨11, 229, 2, 1631406, 3807406, 62685334374, 62408637681, 0⟩, ⟨11, 230, 2, 3807407, 4466129, 0, 0, 0⟩, ⟨11, 207, 1, 4466130, 6560000, 0, 0, 0⟩]
private def mask_g14_7_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_7_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (487531, 82080565, 27185665, 16498328455)
  | 11 => (343434, 53230346, 16533820, 9912738524)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_10 : checkProfileCanon true 10 14 7 ivs_g14_7_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_10) (mask := mask_g14_7_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_10_0.symm | inr hi => subst hi; exact hst_g14_7_10_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_11_0 : statsWU 294 86 40 = (485604, 81512100, 27075744, 16330631280) := groupStats_294_86_40
private theorem hst_g14_7_11_11 : statsWU 273 74 36 = (341991, 52834964, 16462891, 9804403856) := groupStats_273_74_36
private def ivs_g14_7_11 : List AQInterval := [⟨0, 255, 3, 1405225, 1639682, 0, 0, 0⟩, ⟨11, 231, 2, 1639683, 3858015, 64087326418, 63807192896, 0⟩, ⟨11, 227, 1, 3858016, 6560000, 195737672184, 195568675239, 0⟩]
private def mask_g14_7_11 (i : Nat) : Bool := (i == 0) || (((i == 11)))
private def pSt_g14_7_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (485604, 81512100, 27075744, 16330631280)
  | 11 => (341991, 52834964, 16462891, 9804403856)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_11 : checkProfileCanon true 11 14 7 ivs_g14_7_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_11) (mask := mask_g14_7_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_11_0.symm | inr hi => subst hi; exact hst_g14_7_11_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_12_11 : statsWU 272 74 36 = (340548, 52441025, 16391962, 9696858509) := groupStats_272_74_36
private def ivs_g14_7_12 : List AQInterval := [⟨11, 233, 2, 1536296, 3472628, 85715302819, 85421507336, 0⟩, ⟨11, 232, 2, 3472629, 4526694, 0, 0, 0⟩, ⟨11, 207, 1, 4526695, 6560000, 131129720688, 130992804519, 0⟩]
private def mask_g14_7_12 (i : Nat) : Bool := (i == 11)
private def pSt_g14_7_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340548, 52441025, 16391962, 9696858509)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_12 : checkProfileCanon true 12 14 7 ivs_g14_7_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_12) (mask := mask_g14_7_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_12_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_13_11 : statsWU 271 74 36 = (339105, 52048529, 16321033, 9590099597) := groupStats_271_74_36
private def ivs_g14_7_13 : List AQInterval := [⟨11, 236, 2, 1667367, 3936294, 67743306720, 67454627376, 0⟩, ⟨11, 235, 2, 3936295, 4703626, 0, 0, 0⟩, ⟨11, 208, 1, 4703627, 6560000, 125357720688, 125221950261, 0⟩]
private def mask_g14_7_13 (i : Nat) : Bool := (i == 11)
private def pSt_g14_7_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339105, 52048529, 16321033, 9590099597)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_13 : checkProfileCanon true 13 14 7 ivs_g14_7_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_13) (mask := mask_g14_7_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_13_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_14_11 : statsWU 270 74 36 = (337662, 51657476, 16250104, 9484124234) := groupStats_270_74_36
private def ivs_g14_7_14 : List AQInterval := [⟨11, 238, 2, 1798438, 4115380, 59085306720, 58798345989, 0⟩, ⟨11, 237, 2, 4115381, 4797041, 0, 0, 0⟩, ⟨11, 209, 1, 4797042, 6560000, 127081718664, 126944802495, 0⟩]
private def mask_g14_7_14 (i : Nat) : Bool := (i == 11)
private def pSt_g14_7_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337662, 51657476, 16250104, 9484124234)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_14 : checkProfileCanon true 14 14 7 ivs_g14_7_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_14) (mask := mask_g14_7_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_14_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_15_11 : statsWU 269 74 36 = (336219, 51267866, 16179175, 9378929534) := groupStats_269_74_36
private def ivs_g14_7_15 : List AQInterval := [⟨11, 241, 2, 1929509, 4320791, 51193302819, 50906359953, 0⟩, ⟨11, 239, 2, 4320792, 4883218, 0, 0, 0⟩, ⟨11, 210, 1, 4883219, 6560000, 121309718664, 121173948237, 0⟩]
private def mask_g14_7_15 (i : Nat) : Bool := (i == 11)
private def pSt_g14_7_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336219, 51267866, 16179175, 9378929534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_15 : checkProfileCanon true 15 14 7 ivs_g14_7_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_15) (mask := mask_g14_7_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_15_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_16_11 : statsWU 268 74 36 = (334776, 50879699, 16108246, 9274512611) := groupStats_268_74_36
private def ivs_g14_7_16 : List AQInterval := [⟨11, 243, 2, 2060580, 4487467, 42535302819, 42250078566, 0⟩, ⟨11, 241, 2, 4487468, 4961044, 0, 0, 0⟩, ⟨11, 211, 1, 4961045, 6560000, 123033716640, 122896800471, 0⟩]
private def mask_g14_7_16 (i : Nat) : Bool := (i == 11)
private def pSt_g14_7_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334776, 50879699, 16108246, 9274512611)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_16 : checkProfileCanon true 16 14 7 ivs_g14_7_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_16) (mask := mask_g14_7_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_16_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_17_2 : statsWU 283 79 36 = (398046, 63960864, 20376936, 12315249386) := groupStats_283_79_36
private def ivs_g14_7_17 : List AQInterval := [⟨2, 249, 2, 2191651, 4210762, 122911210607, 122582572816, 0⟩, ⟨2, 250, 2, 4210763, 4999605, 0, 0, 0⟩, ⟨2, 224, 1, 4999606, 6560000, 273785262278, 273617220118, 0⟩]
private def mask_g14_7_17 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (398046, 63960864, 20376936, 12315249386)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_17 : checkProfileCanon true 17 14 7 ivs_g14_7_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_17) (mask := mask_g14_7_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_17_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_18_2 : statsWU 282 79 36 = (396418, 63500140, 20291762, 12184864494) := groupStats_282_79_36
private def ivs_g14_7_18 : List AQInterval := [⟨2, 253, 2, 2322722, 4495232, 110312801835, 109982244549, 0⟩, ⟨2, 253, 2, 4495233, 5181366, 0, 0, 0⟩, ⟨2, 223, 1, 5181367, 6560000, 256889266766, 256725102502, 0⟩]
private def mask_g14_7_18 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396418, 63500140, 20291762, 12184864494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_18 : checkProfileCanon true 18 14 7 ivs_g14_7_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_18) (mask := mask_g14_7_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_18_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_19_2 : statsWU 281 79 36 = (394790, 63041044, 20206588, 12055399422) := groupStats_281_79_36
private def ivs_g14_7_19 : List AQInterval := [⟨2, 256, 2, 2453793, 4716347, 96219997467, 95889454473, 0⟩, ⟨2, 255, 2, 4716348, 5277144, 0, 0, 0⟩, ⟨2, 223, 1, 5277145, 6560000, 243231669010, 243070090010, 0⟩]
private def mask_g14_7_19 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394790, 63041044, 20206588, 12055399422)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_19 : checkProfileCanon true 19 14 7 ivs_g14_7_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_19) (mask := mask_g14_7_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_19_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_20_2 : statsWU 280 79 36 = (393162, 62583576, 20121414, 11926850914) := groupStats_280_79_36
private def ivs_g14_7_20 : List AQInterval := [⟨2, 258, 2, 2584864, 4889730, 80591197467, 80262593421, 0⟩, ⟨2, 257, 2, 4889731, 5365480, 0, 0, 0⟩, ⟨2, 224, 1, 5365481, 6560000, 246470066766, 246307195134, 0⟩]
private def mask_g14_7_20 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393162, 62583576, 20121414, 11926850914)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_20 : checkProfileCanon true 20 14 7 ivs_g14_7_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_20) (mask := mask_g14_7_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_20_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_21_2 : statsWU 279 79 36 = (391534, 62127736, 20036240, 11799215714) := groupStats_279_79_36
private def ivs_g14_7_21 : List AQInterval := [⟨2, 261, 2, 2715935, 4897893, 85023184444, 84688860422, 0⟩, ⟨2, 259, 2, 4897894, 5446392, 0, 0, 0⟩, ⟨2, 225, 1, 5446393, 6560000, 236050866766, 235889287766, 0⟩]
private def mask_g14_7_21 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391534, 62127736, 20036240, 11799215714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_21 : checkProfileCanon true 21 14 7 ivs_g14_7_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_21) (mask := mask_g14_7_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_21_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_22_2 : statsWU 278 79 36 = (389906, 61673524, 19951066, 11672490566) := groupStats_278_79_36
private def ivs_g14_7_22 : List AQInterval := [⟨2, 263, 2, 2847006, 5063754, 69394384444, 69061999370, 0⟩, ⟨2, 261, 2, 5063755, 5518750, 0, 0, 0⟩, ⟨2, 226, 1, 5518751, 6560000, 239289264522, 239126392890, 0⟩]
private def mask_g14_7_22 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389906, 61673524, 19951066, 11672490566)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_22 : checkProfileCanon true 22 14 7 ivs_g14_7_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_22) (mask := mask_g14_7_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_22_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_23_2 : statsWU 277 79 36 = (388278, 61220940, 19865892, 11546672214) := groupStats_277_79_36
private def ivs_g14_7_23 : List AQInterval := [⟨2, 265, 2, 2978077, 5223971, 53765584444, 53435138318, 0⟩, ⟨2, 263, 2, 5223972, 5581178, 0, 0, 0⟩, ⟨2, 227, 1, 5581179, 6560000, 228870064522, 228708485522, 0⟩]
private def mask_g14_7_23 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388278, 61220940, 19865892, 11546672214)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_23 : checkProfileCanon true 23 14 7 ivs_g14_7_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_23) (mask := mask_g14_7_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_23_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_24_2 : statsWU 276 79 36 = (386650, 60769984, 19780718, 11421757402) := groupStats_276_79_36
private def ivs_g14_7_24 : List AQInterval := [⟨2, 262, 2, 3109148, 5459641, 0, 0, 0⟩, ⟨2, 265, 2, 5459642, 5631896, 0, 0, 0⟩, ⟨2, 227, 1, 5631897, 6560000, 228870064522, 228708485522, 0⟩]
private def mask_g14_7_24 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386650, 60769984, 19780718, 11421757402)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_24 : checkProfileCanon true 24 14 7 ivs_g14_7_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_24) (mask := mask_g14_7_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_24_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_25_2 : statsWU 275 79 36 = (385022, 60320656, 19695544, 11297742874) := groupStats_275_79_36
private def ivs_g14_7_25 : List AQInterval := [⟨2, 266, 2, 3240219, 5615438, 0, 0, 0⟩, ⟨2, 267, 2, 5615439, 5665411, 0, 0, 0⟩, ⟨2, 228, 1, 5665412, 6560000, 232108462278, 231945590646, 0⟩]
private def mask_g14_7_25 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385022, 60320656, 19695544, 11297742874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_25 : checkProfileCanon true 25 14 7 ivs_g14_7_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_25) (mask := mask_g14_7_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_25_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_26_2 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) := groupStats_274_79_36
private def ivs_g14_7_26 : List AQInterval := [⟨2, 269, 2, 3371290, 5670981, 0, 0, 0⟩, ⟨2, 228, 1, 5670982, 6560000, 232108462278, 231945590646, 0⟩]
private def mask_g14_7_26 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383394, 59872956, 19610370, 11174625374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_26 : checkProfileCanon true 26 14 7 ivs_g14_7_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_26) (mask := mask_g14_7_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_26_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_27_2 : statsWU 273 79 36 = (381766, 59426884, 19525196, 11052401646) := groupStats_273_79_36
private def ivs_g14_7_27 : List AQInterval := [⟨2, 271, 2, 3502361, 5628323, 0, 0, 0⟩, ⟨2, 230, 1, 5628324, 6560000, 238585257790, 238419800894, 0⟩]
private def mask_g14_7_27 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381766, 59426884, 19525196, 11052401646)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_27 : checkProfileCanon true 27 14 7 ivs_g14_7_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_27) (mask := mask_g14_7_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_27_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_28_2 : statsWU 272 79 36 = (380138, 58982440, 19440022, 10931068434) := groupStats_272_79_36
private theorem hst_g14_7_28_8 : statsWU 189 66 29 = (178980, 19755535, 7573345, 2565606575) := groupStats_189_66_29
private def ivs_g14_7_28 : List AQInterval := [⟨2, 270, 2, 3633432, 5452222, 0, 0, 0⟩, ⟨8, 158, 1, 5452223, 6560000, 2604653480, 2546161882, 0⟩]
private def mask_g14_7_28 (i : Nat) : Bool := (i == 2) || (((i == 8)))
private def pSt_g14_7_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380138, 58982440, 19440022, 10931068434)
  | 8 => (178980, 19755535, 7573345, 2565606575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_28 : checkProfileCanon true 28 14 7 ivs_g14_7_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_28) (mask := mask_g14_7_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_2.symm | inr hi => subst hi; exact hpT_g14_7_8.symm)
    (by intro i hi; unfold mask_g14_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_28_2.symm | inr hi => subst hi; exact hst_g14_7_28_8.symm)
    (by decide +kernel)

private theorem hst_g14_7_29_0 : statsWU 276 86 40 = (450918, 71609247, 25097166, 13502433117) := groupStats_276_86_40
private def ivs_g14_7_29 : List AQInterval := [⟨0, 276, 2, 3764503, 5855588, 63115861408, 62735409956, 0⟩, ⟨0, 274, 2, 5855589, 6222803, 0, 0, 0⟩, ⟨0, 280, 2, 6222804, 6558533, 0, 0, 0⟩, ⟨0, 281, 2, 6558534, 6560000, 0, 0, 0⟩]
private def mask_g14_7_29 (i : Nat) : Bool := (i == 0)
private def pSt_g14_7_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450918, 71609247, 25097166, 13502433117)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_29 : checkProfileCanon true 29 14 7 ivs_g14_7_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_29) (mask := mask_g14_7_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_0.symm)
    (by intro i hi; unfold mask_g14_7_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_29_0.symm)
    (by decide +kernel)

private theorem hst_g14_7_30_0 : statsWU 275 86 40 = (448991, 71077395, 24987245, 13355641965) := groupStats_275_86_40
private def ivs_g14_7_30 : List AQInterval := [⟨0, 278, 2, 3895574, 6021204, 44616661408, 44238505013, 0⟩, ⟨0, 276, 2, 6021205, 6276283, 0, 0, 0⟩, ⟨0, 282, 2, 6276284, 6560000, 0, 0, 0⟩]
private def mask_g14_7_30 (i : Nat) : Bool := (i == 0)
private def pSt_g14_7_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448991, 71077395, 24987245, 13355641965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_30 : checkProfileCanon true 30 14 7 ivs_g14_7_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_30) (mask := mask_g14_7_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_0.symm)
    (by intro i hi; unfold mask_g14_7_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_30_0.symm)
    (by decide +kernel)

private theorem hst_g14_7_31_0 : statsWU 274 86 40 = (447064, 70547470, 24877324, 13209912590) := groupStats_274_86_40
private def ivs_g14_7_31 : List AQInterval := [⟨0, 277, 2, 4026645, 6259171, 0, 0, 0⟩, ⟨0, 278, 2, 6259172, 6313909, 0, 0, 0⟩, ⟨0, 284, 2, 6313910, 6560000, 0, 0, 0⟩]
private def mask_g14_7_31 (i : Nat) : Bool := (i == 0)
private def pSt_g14_7_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447064, 70547470, 24877324, 13209912590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_31 : checkProfileCanon true 31 14 7 ivs_g14_7_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_31) (mask := mask_g14_7_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_0.symm)
    (by intro i hi; unfold mask_g14_7_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_31_0.symm)
    (by decide +kernel)

private theorem hst_g14_7_32_0 : statsWU 273 86 40 = (445137, 70019472, 24767403, 13065241138) := groupStats_273_86_40
private def ivs_g14_7_32 : List AQInterval := [⟨0, 280, 2, 4157716, 6322495, 0, 0, 0⟩, ⟨0, 236, 1, 6322496, 6560000, 258313208608, 258125778953, 0⟩]
private def mask_g14_7_32 (i : Nat) : Bool := (i == 0)
private def pSt_g14_7_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445137, 70019472, 24767403, 13065241138)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_32 : checkProfileCanon true 32 14 7 ivs_g14_7_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_32) (mask := mask_g14_7_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_0.symm)
    (by intro i hi; unfold mask_g14_7_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_32_0.symm)
    (by decide +kernel)

private theorem hst_g14_7_33_0 : statsWU 272 86 40 = (443210, 69493401, 24657482, 12921623755) := groupStats_272_86_40
private def ivs_g14_7_33 : List AQInterval := [⟨0, 283, 2, 4288787, 6302703, 0, 0, 0⟩, ⟨0, 237, 1, 6302704, 6560000, 262351606016, 262162646323, 0⟩]
private def mask_g14_7_33 (i : Nat) : Bool := (i == 0)
private def pSt_g14_7_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443210, 69493401, 24657482, 12921623755)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_33 : checkProfileCanon true 33 14 7 ivs_g14_7_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_33) (mask := mask_g14_7_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_0.symm)
    (by intro i hi; unfold mask_g14_7_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_33_0.symm)
    (by decide +kernel)

private theorem hst_g14_7_34_0 : statsWU 271 86 40 = (441283, 68969257, 24547561, 12779056587) := groupStats_271_86_40
private theorem hst_g14_7_34_11 : statsWU 250 74 36 = (308802, 44139446, 14831524, 7524717824) := groupStats_250_74_36
private def ivs_g14_7_34 : List AQInterval := [⟨0, 281, 2, 4419858, 6060870, 0, 0, 0⟩, ⟨11, 220, 1, 6060871, 6560000, 93573710568, 93440231625, 0⟩]
private def mask_g14_7_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_7_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441283, 68969257, 24547561, 12779056587)
  | 11 => (308802, 44139446, 14831524, 7524717824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_34 : checkProfileCanon true 34 14 7 ivs_g14_7_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_34) (mask := mask_g14_7_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_34_0.symm | inr hi => subst hi; exact hst_g14_7_34_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_35_0 : statsWU 270 86 40 = (439356, 68447040, 24437640, 12637535780) := groupStats_270_86_40
private theorem hst_g14_7_35_1 : statsWU 175 57 24 = (125375, 12693900, 4568175, 1521783900) := groupStats_175_57_24
private def ivs_g14_7_35 : List AQInterval := [⟨0, 278, 2, 4550929, 5558728, 0, 0, 0⟩, ⟨1, 176, 1, 5558729, 6560000, 2732656354, 2675289854, 0⟩]
private def mask_g14_7_35 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_7_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439356, 68447040, 24437640, 12637535780)
  | 1 => (125375, 12693900, 4568175, 1521783900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_35 : checkProfileCanon true 35 14 7 ivs_g14_7_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_35) (mask := mask_g14_7_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_1.symm)
    (by intro i hi; unfold mask_g14_7_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_35_0.symm | inr hi => subst hi; exact hst_g14_7_35_1.symm)
    (by decide +kernel)

private theorem hst_g14_7_36_0 : statsWU 269 86 40 = (437429, 67926750, 24327719, 12497057480) := groupStats_269_86_40
private theorem hst_g14_7_36_1 : statsWU 174 57 24 = (124525, 12545150, 4536350, 1495752650) := groupStats_174_57_24
private def ivs_g14_7_36 : List AQInterval := [⟨0, 280, 2, 4682000, 5277468, 0, 0, 0⟩, ⟨1, 177, 1, 5277469, 6560000, 4003055051, 3945013651, 0⟩]
private def mask_g14_7_36 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_7_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437429, 67926750, 24327719, 12497057480)
  | 1 => (124525, 12545150, 4536350, 1495752650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_36 : checkProfileCanon true 36 14 7 ivs_g14_7_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_36) (mask := mask_g14_7_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_1.symm)
    (by intro i hi; unfold mask_g14_7_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_36_0.symm | inr hi => subst hi; exact hst_g14_7_36_1.symm)
    (by decide +kernel)

private theorem hst_g14_7_37_0 : statsWU 268 86 40 = (435502, 67408387, 24217798, 12357617833) := groupStats_268_86_40
private theorem hst_g14_7_37_13 : statsWU 180 49 21 = (99847, 10174186, 3147144, 1245999964) := groupStats_180_49_21
private def ivs_g14_7_37 : List AQInterval := [⟨0, 281, 2, 4813071, 5188032, 0, 0, 0⟩, ⟨13, 182, 1, 5188033, 6560000, 3155072110, 3103908338, 0⟩]
private def mask_g14_7_37 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g14_7_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (435502, 67408387, 24217798, 12357617833)
  | 13 => (99847, 10174186, 3147144, 1245999964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_37 : checkProfileCanon true 37 14 7 ivs_g14_7_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_37) (mask := mask_g14_7_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_13.symm)
    (by intro i hi; unfold mask_g14_7_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_37_0.symm | inr hi => subst hi; exact hst_g14_7_37_13.symm)
    (by decide +kernel)

private theorem hst_g14_7_38_0 : statsWU 267 86 40 = (433575, 66891951, 24107877, 12219212985) := groupStats_267_86_40
private theorem hst_g14_7_38_13 : statsWU 179 49 21 = (99209, 10059346, 3126585, 1225328764) := groupStats_179_49_21
private def ivs_g14_7_38 : List AQInterval := [⟨0, 283, 2, 4944142, 5167436, 0, 0, 0⟩, ⟨13, 185, 1, 5167437, 6560000, 5391868981, 5339185493, 0⟩]
private def mask_g14_7_38 (i : Nat) : Bool := (i == 0) || (((i == 13)))
private def pSt_g14_7_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (433575, 66891951, 24107877, 12219212985)
  | 13 => (99209, 10059346, 3126585, 1225328764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_38 : checkProfileCanon true 38 14 7 ivs_g14_7_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_38) (mask := mask_g14_7_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_0.symm | inr hi => subst hi; exact hpT_g14_7_13.symm)
    (by intro i hi; unfold mask_g14_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_38_0.symm | inr hi => subst hi; exact hst_g14_7_38_13.symm)
    (by decide +kernel)

private theorem hst_g14_7_39_13 : statsWU 178 49 21 = (98571, 9945144, 3106026, 1204886606) := groupStats_178_49_21
private theorem hst_g14_7_39_32 : statsWU 295 85 40 = (478101, 80381320, 26374685, 16149902870) := groupStats_295_85_40
private def ivs_g14_7_39 : List AQInterval := [⟨32, 303, 2, 5075213, 5587425, 0, 0, 0⟩, ⟨13, 184, 1, 5587426, 6560000, 0, 0, 0⟩]
private def mask_g14_7_39 (i : Nat) : Bool := (i == 13) || (((i == 32)))
private def pSt_g14_7_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (98571, 9945144, 3106026, 1204886606)
  | 32 => (478101, 80381320, 26374685, 16149902870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_39 : checkProfileCanon true 39 14 7 ivs_g14_7_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_39) (mask := mask_g14_7_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_13.symm | inr hi => subst hi; exact hpT_g14_7_32.symm)
    (by intro i hi; unfold mask_g14_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_39_13.symm | inr hi => subst hi; exact hst_g14_7_39_32.symm)
    (by decide +kernel)

private theorem hst_g14_7_40_13 : statsWU 177 49 21 = (97933, 9831580, 3085467, 1184672214) := groupStats_177_49_21
private theorem hst_g14_7_40_32 : statsWU 294 85 40 = (476215, 79824950, 26268290, 15985773720) := groupStats_294_85_40
private def ivs_g14_7_40 : List AQInterval := [⟨32, 305, 2, 5206284, 5513784, 0, 0, 0⟩, ⟨13, 187, 1, 5513785, 6560000, 0, 0, 0⟩]
private def mask_g14_7_40 (i : Nat) : Bool := (i == 13) || (((i == 32)))
private def pSt_g14_7_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (97933, 9831580, 3085467, 1184672214)
  | 32 => (476215, 79824950, 26268290, 15985773720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_40 : checkProfileCanon true 40 14 7 ivs_g14_7_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_40) (mask := mask_g14_7_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_13.symm | inr hi => subst hi; exact hpT_g14_7_32.symm)
    (by intro i hi; unfold mask_g14_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_40_13.symm | inr hi => subst hi; exact hst_g14_7_40_32.symm)
    (by decide +kernel)

private theorem hst_g14_7_41_1 : statsWU 169 57 24 = (120275, 11814150, 4377225, 1370012150) := groupStats_169_57_24
private theorem hst_g14_7_41_39 : statsWU 262 98 47 = (534144, 82538768, 33741456, 14903661968) := groupStats_262_98_47
private def ivs_g14_7_41 : List AQInterval := [⟨39, 290, 2, 5337355, 5963526, 0, 0, 0⟩, ⟨1, 179, 1, 5963527, 6560000, 0, 0, 0⟩]
private def mask_g14_7_41 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_7_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (120275, 11814150, 4377225, 1370012150)
  | 39 => (534144, 82538768, 33741456, 14903661968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_41 : checkProfileCanon true 41 14 7 ivs_g14_7_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_41) (mask := mask_g14_7_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_1.symm | inr hi => subst hi; exact hpT_g14_7_39.symm)
    (by intro i hi; unfold mask_g14_7_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_41_1.symm | inr hi => subst hi; exact hst_g14_7_41_39.symm)
    (by decide +kernel)

private theorem hst_g14_7_42_17 : statsWU 175 54 24 = (115475, 11611825, 4013825, 1388878275) := groupStats_175_54_24
private theorem hst_g14_7_42_32 : statsWU 292 85 40 = (472443, 78717868, 26055500, 15660844210) := groupStats_292_85_40
private def ivs_g14_7_42 : List AQInterval := [⟨32, 309, 2, 5468426, 5507242, 0, 0, 0⟩, ⟨17, 189, 1, 5507243, 6560000, 17059048072, 16996616249, 0⟩]
private def mask_g14_7_42 (i : Nat) : Bool := (i == 17) || (((i == 32)))
private def pSt_g14_7_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (115475, 11611825, 4013825, 1388878275)
  | 32 => (472443, 78717868, 26055500, 15660844210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_42 : checkProfileCanon true 42 14 7 ivs_g14_7_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_42) (mask := mask_g14_7_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_7_17.symm | inr hi => subst hi; exact hpT_g14_7_32.symm)
    (by intro i hi; unfold mask_g14_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_7_42_17.symm | inr hi => subst hi; exact hst_g14_7_42_32.symm)
    (by decide +kernel)

private theorem hst_g14_7_43_17 : statsWU 174 54 24 = (114700, 11476200, 3986200, 1365143900) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 54 24 = (20925, 785850, 643575, 32038500)) (by decide +kernel : tailPlate 54 24 = (775, 27625)) (by decide +kernel)
private def ivs_g14_7_43 : List AQInterval := [⟨17, 189, 1, 5599497, 6560000, 11039849270, 10978639810, 0⟩]
private def mask_g14_7_43 (i : Nat) : Bool := (i == 17)
private def pSt_g14_7_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (114700, 11476200, 3986200, 1365143900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_43 : checkProfileCanon true 43 14 7 ivs_g14_7_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_43) (mask := mask_g14_7_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g14_7_17.symm)
    (by intro i hi; unfold mask_g14_7_43 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g14_7_43_17.symm)
    (by decide +kernel)

private theorem hst_g14_7_44_1 : statsWU 166 57 24 = (117725, 11385750, 4281750, 1298039250) := groupStats_166_57_24
private def ivs_g14_7_44 : List AQInterval := [⟨1, 185, 1, 5730568, 6560000, 7075046025, 7013040183, 0⟩]
private def mask_g14_7_44 (i : Nat) : Bool := (i == 1)
private def pSt_g14_7_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (117725, 11385750, 4281750, 1298039250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_44 : checkProfileCanon true 44 14 7 ivs_g14_7_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_44) (mask := mask_g14_7_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_1.symm)
    (by intro i hi; unfold mask_g14_7_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_44_1.symm)
    (by decide +kernel)

private theorem hst_g14_7_45_1 : statsWU 165 57 24 = (116875, 11244650, 4249925, 1274616650) := groupStats_165_57_24
private def ivs_g14_7_45 : List AQInterval := [⟨1, 185, 1, 5861639, 6560000, 6895846025, 6833862415, 0⟩]
private def mask_g14_7_45 (i : Nat) : Bool := (i == 1)
private def pSt_g14_7_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (116875, 11244650, 4249925, 1274616650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_45 : checkProfileCanon true 45 14 7 ivs_g14_7_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_45) (mask := mask_g14_7_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_1.symm)
    (by intro i hi; unfold mask_g14_7_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_45_1.symm)
    (by decide +kernel)

private theorem hst_g14_7_46_1 : statsWU 164 57 24 = (116025, 11104400, 4218100, 1251475400) := groupStats_164_57_24
private def ivs_g14_7_46 : List AQInterval := [⟨1, 185, 1, 5992710, 6560000, 281447302, 220791260, 0⟩]
private def mask_g14_7_46 (i : Nat) : Bool := (i == 1)
private def pSt_g14_7_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (116025, 11104400, 4218100, 1251475400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_46 : checkProfileCanon true 46 14 7 ivs_g14_7_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_46) (mask := mask_g14_7_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_1.symm)
    (by intro i hi; unfold mask_g14_7_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_46_1.symm)
    (by decide +kernel)

theorem groupHi_14_7_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 7 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g14_7_7, hpr_g14_7_7⟩
  | 8 => exact ⟨ivs_g14_7_8, hpr_g14_7_8⟩
  | 9 => exact ⟨ivs_g14_7_9, hpr_g14_7_9⟩
  | 10 => exact ⟨ivs_g14_7_10, hpr_g14_7_10⟩
  | 11 => exact ⟨ivs_g14_7_11, hpr_g14_7_11⟩
  | 12 => exact ⟨ivs_g14_7_12, hpr_g14_7_12⟩
  | 13 => exact ⟨ivs_g14_7_13, hpr_g14_7_13⟩
  | 14 => exact ⟨ivs_g14_7_14, hpr_g14_7_14⟩
  | 15 => exact ⟨ivs_g14_7_15, hpr_g14_7_15⟩
  | 16 => exact ⟨ivs_g14_7_16, hpr_g14_7_16⟩
  | 17 => exact ⟨ivs_g14_7_17, hpr_g14_7_17⟩
  | 18 => exact ⟨ivs_g14_7_18, hpr_g14_7_18⟩
  | 19 => exact ⟨ivs_g14_7_19, hpr_g14_7_19⟩
  | 20 => exact ⟨ivs_g14_7_20, hpr_g14_7_20⟩
  | 21 => exact ⟨ivs_g14_7_21, hpr_g14_7_21⟩
  | 22 => exact ⟨ivs_g14_7_22, hpr_g14_7_22⟩
  | 23 => exact ⟨ivs_g14_7_23, hpr_g14_7_23⟩
  | 24 => exact ⟨ivs_g14_7_24, hpr_g14_7_24⟩
  | 25 => exact ⟨ivs_g14_7_25, hpr_g14_7_25⟩
  | 26 => exact ⟨ivs_g14_7_26, hpr_g14_7_26⟩
  | 27 => exact ⟨ivs_g14_7_27, hpr_g14_7_27⟩
  | 28 => exact ⟨ivs_g14_7_28, hpr_g14_7_28⟩
  | 29 => exact ⟨ivs_g14_7_29, hpr_g14_7_29⟩
  | 30 => exact ⟨ivs_g14_7_30, hpr_g14_7_30⟩
  | 31 => exact ⟨ivs_g14_7_31, hpr_g14_7_31⟩
  | 32 => exact ⟨ivs_g14_7_32, hpr_g14_7_32⟩
  | 33 => exact ⟨ivs_g14_7_33, hpr_g14_7_33⟩
  | 34 => exact ⟨ivs_g14_7_34, hpr_g14_7_34⟩
  | 35 => exact ⟨ivs_g14_7_35, hpr_g14_7_35⟩
  | 36 => exact ⟨ivs_g14_7_36, hpr_g14_7_36⟩
  | 37 => exact ⟨ivs_g14_7_37, hpr_g14_7_37⟩
  | 38 => exact ⟨ivs_g14_7_38, hpr_g14_7_38⟩
  | 39 => exact ⟨ivs_g14_7_39, hpr_g14_7_39⟩
  | 40 => exact ⟨ivs_g14_7_40, hpr_g14_7_40⟩
  | 41 => exact ⟨ivs_g14_7_41, hpr_g14_7_41⟩
  | 42 => exact ⟨ivs_g14_7_42, hpr_g14_7_42⟩
  | 43 => exact ⟨ivs_g14_7_43, hpr_g14_7_43⟩
  | 44 => exact ⟨ivs_g14_7_44, hpr_g14_7_44⟩
  | 45 => exact ⟨ivs_g14_7_45, hpr_g14_7_45⟩
  | 46 => exact ⟨ivs_g14_7_46, hpr_g14_7_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
