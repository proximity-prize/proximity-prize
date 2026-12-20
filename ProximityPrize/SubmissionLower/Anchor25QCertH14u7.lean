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
private def pTbl_g14_7 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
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
private def ivs_g14_7_7 : List AQInterval := [⟨0, 246, 3, 880644, 1905940, 0, 0, 0⟩, ⟨11, 233, 2, 1905941, 4551970, 33671246842, 33165999275, 0⟩, ⟨11, 211, 1, 4551971, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_8 : List AQInterval := [⟨0, 249, 3, 1011715, 1725672, 0, 0, 0⟩, ⟨11, 230, 2, 1725673, 4173936, 46511198103, 45856840263, 0⟩, ⟨11, 209, 1, 4173937, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_9 : List AQInterval := [⟨0, 251, 3, 1142786, 1659282, 0, 0, 0⟩, ⟨11, 229, 2, 1659283, 3986741, 52791311130, 52138078786, 0⟩, ⟨11, 208, 1, 3986742, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_10 : List AQInterval := [⟨0, 253, 3, 1273857, 1641346, 0, 0, 0⟩, ⟨11, 230, 2, 1641347, 3906297, 60609795335, 59810275060, 0⟩, ⟨11, 207, 1, 3906298, 6560000, 0, 0, 0⟩]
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

private theorem hst_g14_7_11_11 : statsWU 273 74 36 = (341991, 52834964, 16462891, 9804403856) := groupStats_273_74_36
private def ivs_g14_7_11 : List AQInterval := [⟨11, 228, 2, 1404928, 3365170, 82883539749, 80959465685, 0⟩, ⟨11, 208, 1, 3365171, 6560000, 158520053678, 158327860094, 0⟩]
private def mask_g14_7_11 (i : Nat) : Bool := (i == 11)
private def pSt_g14_7_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (341991, 52834964, 16462891, 9804403856)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_11 : checkProfileCanon true 11 14 7 ivs_g14_7_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_11) (mask := mask_g14_7_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_11.symm)
    (by intro i hi; unfold mask_g14_7_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_11_11.symm)
    (by decide +kernel)

private theorem hst_g14_7_12_11 : statsWU 272 74 36 = (340548, 52441025, 16391962, 9696858509) := groupStats_272_74_36
private def ivs_g14_7_12 : List AQInterval := [⟨11, 232, 2, 1535999, 3786279, 68491241718, 67486163044, 0⟩, ⟨11, 207, 1, 3786280, 6560000, 116585416747, 116452682373, 0⟩]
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
private def ivs_g14_7_13 : List AQInterval := [⟨11, 235, 2, 1667070, 4046580, 58795460024, 57957069643, 0⟩, ⟨11, 208, 1, 4046581, 6560000, 88419780231, 88301303411, 0⟩]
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
private def ivs_g14_7_14 : List AQInterval := [⟨11, 237, 2, 1798141, 4262326, 47637988792, 47069611485, 0⟩, ⟨11, 209, 1, 4262327, 6560000, 66834442944, 66724779188, 0⟩]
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
private def ivs_g14_7_15 : List AQInterval := [⟨11, 239, 2, 1929212, 4442620, 38384919850, 37869733439, 0⟩, ⟨11, 210, 1, 4442621, 6560000, 52482567415, 52375913430, 0⟩]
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
private def ivs_g14_7_16 : List AQInterval := [⟨11, 241, 2, 2060283, 4604470, 30141623577, 29637299805, 0⟩, ⟨11, 211, 1, 4604471, 6560000, 42442770656, 42335925632, 0⟩]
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
private def ivs_g14_7_17 : List AQInterval := [⟨2, 250, 2, 2191354, 4289521, 122143039943, 121177358579, 0⟩, ⟨2, 224, 1, 4289522, 6560000, 313047815861, 312663476044, 0⟩]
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
private def ivs_g14_7_18 : List AQInterval := [⟨2, 253, 2, 2322425, 4558255, 103825974457, 102995012742, 0⟩, ⟨2, 223, 1, 4558256, 6560000, 286000783837, 285624298571, 0⟩]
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
private def ivs_g14_7_19 : List AQInterval := [⟨2, 255, 2, 2453496, 4773037, 83662877944, 82876945519, 0⟩, ⟨2, 223, 1, 4773038, 6560000, 265760988640, 265549183785, 0⟩]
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
private def ivs_g14_7_20 : List AQInterval := [⟨2, 257, 2, 2584567, 4957688, 66493422010, 65797387720, 0⟩, ⟨2, 224, 1, 4957689, 6560000, 222513718210, 222336097817, 0⟩]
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
private def ivs_g14_7_21 : List AQInterval := [⟨2, 259, 2, 2715638, 5122717, 51367558878, 50745148214, 0⟩, ⟨2, 225, 1, 5122718, 6560000, 198122780282, 197951259013, 0⟩]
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
private def ivs_g14_7_22 : List AQInterval := [⟨2, 261, 2, 2846709, 5272755, 37742189158, 37181345944, 0⟩, ⟨2, 226, 1, 5272756, 6560000, 179880664873, 179712197597, 0⟩]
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
private def ivs_g14_7_23 : List AQInterval := [⟨2, 263, 2, 2977780, 5410493, 25245218250, 24736762680, 0⟩, ⟨2, 227, 1, 5410494, 6560000, 165098174545, 164928326819, 0⟩]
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
private def ivs_g14_7_24 : List AQInterval := [⟨2, 265, 2, 3108851, 5538072, 13618689290, 13155469460, 0⟩, ⟨2, 227, 1, 5538073, 6560000, 166724403669, 166553526799, 0⟩]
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
private def ivs_g14_7_25 : List AQInterval := [⟨2, 267, 2, 3239922, 5647304, 3439294778, 2928303480, 0⟩, ⟨2, 228, 1, 5647305, 6560000, 156408672158, 156233610706, 0⟩]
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
private def ivs_g14_7_26 : List AQInterval := [⟨2, 269, 2, 3370993, 5680510, 0, 0, 0⟩, ⟨2, 228, 1, 5680511, 6560000, 181353474907, 181145738584, 0⟩]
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
private def ivs_g14_7_27 : List AQInterval := [⟨2, 272, 2, 3502064, 5660516, 0, 0, 0⟩, ⟨2, 229, 1, 5660517, 6560000, 211115448564, 210756319502, 0⟩]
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
private def ivs_g14_7_28 : List AQInterval := [⟨2, 271, 2, 3633135, 5474944, 0, 0, 0⟩, ⟨2, 236, 1, 5474945, 6560000, 255104304605, 254491982695, 0⟩]
private def mask_g14_7_28 (i : Nat) : Bool := (i == 2)
private def pSt_g14_7_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380138, 58982440, 19440022, 10931068434)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_28 : checkProfileCanon true 28 14 7 ivs_g14_7_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_28) (mask := mask_g14_7_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_2.symm)
    (by intro i hi; unfold mask_g14_7_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_28_2.symm)
    (by decide +kernel)

private theorem hst_g14_7_29_0 : statsWU 276 86 40 = (450918, 71609247, 25097166, 13502433117) := groupStats_276_86_40
private def ivs_g14_7_29 : List AQInterval := [⟨0, 274, 2, 3764206, 6014703, 34602075611, 33998062824, 0⟩, ⟨0, 280, 2, 6014704, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_30 : List AQInterval := [⟨0, 276, 2, 3895277, 6170766, 17534878892, 16990568398, 0⟩, ⟨0, 282, 2, 6170767, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_31 : List AQInterval := [⟨0, 278, 2, 4026348, 6305946, 2673587030, 2129502077, 0⟩, ⟨0, 284, 2, 6305947, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_32 : List AQInterval := [⟨0, 281, 2, 4157419, 6375454, 0, 0, 0⟩, ⟨0, 236, 1, 6375455, 6560000, 187428087203, 187174469560, 0⟩]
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
private def ivs_g14_7_33 : List AQInterval := [⟨0, 283, 2, 4288490, 6319108, 0, 0, 0⟩, ⟨0, 237, 1, 6319109, 6560000, 229227280654, 228865996978, 0⟩]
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
private def ivs_g14_7_34 : List AQInterval := [⟨0, 281, 2, 4419561, 6089867, 0, 0, 0⟩, ⟨11, 220, 1, 6089868, 6560000, 64052998861, 63811084228, 0⟩]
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
private def ivs_g14_7_35 : List AQInterval := [⟨0, 278, 2, 4550632, 5622518, 0, 0, 0⟩, ⟨1, 176, 1, 5622519, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_36 : List AQInterval := [⟨0, 280, 2, 4681703, 5317314, 0, 0, 0⟩, ⟨1, 177, 1, 5317315, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_37 : List AQInterval := [⟨0, 281, 2, 4812774, 5217160, 0, 0, 0⟩, ⟨13, 181, 1, 5217161, 6560000, 0, 0, 0⟩]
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

private theorem hst_g14_7_38_13 : statsWU 179 49 21 = (99209, 10059346, 3126585, 1225328764) := groupStats_179_49_21
private def ivs_g14_7_38 : List AQInterval := [⟨13, 186, 1, 4943845, 6560000, 9462500663, 9270613146, 0⟩]
private def mask_g14_7_38 (i : Nat) : Bool := (i == 13)
private def pSt_g14_7_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (99209, 10059346, 3126585, 1225328764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_38 : checkProfileCanon true 38 14 7 ivs_g14_7_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_38) (mask := mask_g14_7_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_13.symm)
    (by intro i hi; unfold mask_g14_7_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_38_13.symm)
    (by decide +kernel)

private theorem hst_g14_7_39_13 : statsWU 178 49 21 = (98571, 9945144, 3106026, 1204886606) := groupStats_178_49_21
private def ivs_g14_7_39 : List AQInterval := [⟨13, 187, 1, 5074916, 6560000, 5437623645, 5329108688, 0⟩]
private def mask_g14_7_39 (i : Nat) : Bool := (i == 13)
private def pSt_g14_7_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (98571, 9945144, 3106026, 1204886606)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_39 : checkProfileCanon true 39 14 7 ivs_g14_7_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_39) (mask := mask_g14_7_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_13.symm)
    (by intro i hi; unfold mask_g14_7_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_39_13.symm)
    (by decide +kernel)

private theorem hst_g14_7_40_13 : statsWU 177 49 21 = (97933, 9831580, 3085467, 1184672214) := groupStats_177_49_21
private def ivs_g14_7_40 : List AQInterval := [⟨13, 188, 1, 5205987, 6560000, 2615981824, 2542927485, 0⟩]
private def mask_g14_7_40 (i : Nat) : Bool := (i == 13)
private def pSt_g14_7_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (97933, 9831580, 3085467, 1184672214)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_40 : checkProfileCanon true 40 14 7 ivs_g14_7_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_40) (mask := mask_g14_7_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_13.symm)
    (by intro i hi; unfold mask_g14_7_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_40_13.symm)
    (by decide +kernel)

private theorem hst_g14_7_41_1 : statsWU 169 57 24 = (120275, 11814150, 4377225, 1370012150) := groupStats_169_57_24
private theorem hst_g14_7_41_39 : statsWU 262 98 47 = (534144, 82538768, 33741456, 14903661968) := groupStats_262_98_47
private def ivs_g14_7_41 : List AQInterval := [⟨39, 290, 2, 5337058, 6006749, 0, 0, 0⟩, ⟨1, 179, 1, 6006750, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_42 : List AQInterval := [⟨17, 189, 1, 5468129, 6560000, 11351028437, 11139748450, 0⟩]
private def mask_g14_7_42 (i : Nat) : Bool := (i == 17)
private def pSt_g14_7_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (115475, 11611825, 4013825, 1388878275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_42 : checkProfileCanon true 42 14 7 ivs_g14_7_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_42) (mask := mask_g14_7_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_17.symm)
    (by intro i hi; unfold mask_g14_7_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_42_17.symm)
    (by decide +kernel)

private theorem hst_g14_7_43_1 : statsWU 167 57 24 = (118575, 11527700, 4313575, 1321744900) := groupStats_167_57_24
private def ivs_g14_7_43 : List AQInterval := [⟨1, 185, 1, 5599200, 6560000, 11019247035, 10851328828, 0⟩]
private def mask_g14_7_43 (i : Nat) : Bool := (i == 1)
private def pSt_g14_7_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (118575, 11527700, 4313575, 1321744900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_7_43 : checkProfileCanon true 43 14 7 ivs_g14_7_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_7) (ySt := yStLit) (pSt := pSt_g14_7_43) (mask := mask_g14_7_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_7_1.symm)
    (by intro i hi; unfold mask_g14_7_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_7_43_1.symm)
    (by decide +kernel)

private theorem hst_g14_7_44_1 : statsWU 166 57 24 = (117725, 11385750, 4281750, 1298039250) := groupStats_166_57_24
private def ivs_g14_7_44 : List AQInterval := [⟨1, 185, 1, 5730271, 6560000, 2660911421, 2544550994, 0⟩]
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
private def ivs_g14_7_45 : List AQInterval := [⟨1, 185, 1, 5861342, 6560000, 0, 0, 0⟩]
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
private def ivs_g14_7_46 : List AQInterval := [⟨1, 185, 1, 5992413, 6560000, 0, 0, 0⟩]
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
