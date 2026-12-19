import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g10_3_0 := baseRank_48_22
private abbrev pT_g10_3_0 := tailRank_48_22
private theorem hpT_g10_3_0 : buildWUTables 48 22 = (pB_g10_3_0, pT_g10_3_0) := rank_eq_48_22
private abbrev pB_g10_3_2 := baseRank_61_28
private abbrev pT_g10_3_2 := tailRank_61_28
private theorem hpT_g10_3_2 : buildWUTables 61 28 = (pB_g10_3_2, pT_g10_3_2) := rank_eq_61_28
private abbrev pB_g10_3_8 := baseRank_78_40
private abbrev pT_g10_3_8 := tailRank_78_40
private theorem hpT_g10_3_8 : buildWUTables 78 40 = (pB_g10_3_8, pT_g10_3_8) := rank_eq_78_40
private abbrev pB_g10_3_9 := baseRank_94_46
private abbrev pT_g10_3_9 := tailRank_94_46
private theorem hpT_g10_3_9 : buildWUTables 94 46 = (pB_g10_3_9, pT_g10_3_9) := rank_eq_94_46
private abbrev pB_g10_3_12 := baseRank_90_44
private abbrev pT_g10_3_12 := tailRank_90_44
private theorem hpT_g10_3_12 : buildWUTables 90 44 = (pB_g10_3_12, pT_g10_3_12) := rank_eq_90_44
private abbrev pB_g10_3_13 := baseRank_83_40
private abbrev pT_g10_3_13 := tailRank_83_40
private theorem hpT_g10_3_13 : buildWUTables 83 40 = (pB_g10_3_13, pT_g10_3_13) := rank_eq_83_40
private abbrev pB_g10_3_16 := baseRank_98_50
private abbrev pT_g10_3_16 := tailRank_98_50
private theorem hpT_g10_3_16 : buildWUTables 98 50 = (pB_g10_3_16, pT_g10_3_16) := rank_eq_98_50
private def pTbl_g10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_3_0, pT_g10_3_0)
  | 2 => (pB_g10_3_2, pT_g10_3_2)
  | 8 => (pB_g10_3_8, pT_g10_3_8)
  | 9 => (pB_g10_3_9, pT_g10_3_9)
  | 12 => (pB_g10_3_12, pT_g10_3_12)
  | 13 => (pB_g10_3_13, pT_g10_3_13)
  | 16 => (pB_g10_3_16, pT_g10_3_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_3_7_13 : statsWU 293 83 40 = (455510, 75912320, 24571710, 15139596450) := groupStats_293_83_40
private def ivs_g10_3_7 : List AQInterval := [⟨13, 255, 4, 891405, 2139949, 0, 0, 0⟩, ⟨13, 233, 2, 2139950, 4139434, 403218766798, 402577811398, 0⟩, ⟨13, 186, 0, 4139435, 4490000, 0, 0, 0⟩]
private def mask_g10_3_7 (i : Nat) : Bool := (i == 13)
private def pSt_g10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455510, 75912320, 24571710, 15139596450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_7 : checkProfileCanon true 7 10 3 ivs_g10_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_7) (mask := mask_g10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_13.symm)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_7_13.symm)
    (by decide +kernel)

private theorem hst_g10_3_8_13 : statsWU 292 83 40 = (453706, 75383748, 24472244, 14984724854) := groupStats_292_83_40
private def ivs_g10_3_8 : List AQInterval := [⟨13, 250, 4, 1022476, 1927382, 0, 0, 0⟩, ⟨13, 254, 3, 1927383, 3664812, 105665670284, 104681796446, 0⟩, ⟨13, 186, 0, 3664813, 4490000, 0, 0, 0⟩]
private def mask_g10_3_8 (i : Nat) : Bool := (i == 13)
private def pSt_g10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453706, 75383748, 24472244, 14984724854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_8 : checkProfileCanon true 8 10 3 ivs_g10_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_8) (mask := mask_g10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_13.symm)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_8_13.symm)
    (by decide +kernel)

private theorem hst_g10_3_9_0 : statsWU 171 48 22 = (91908, 8928531, 2852230, 1039928049) := groupStats_171_48_22
private def ivs_g10_3_9 : List AQInterval := [⟨0, 149, 2, 1153547, 2249188, 21875461718, 21723275214, 0⟩, ⟨0, 159, 2, 2249189, 3134993, 0, 0, 0⟩, ⟨0, 118, 0, 3134994, 4490000, 184941560430, 184957939852, 0⟩]
private def mask_g10_3_9 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91908, 8928531, 2852230, 1039928049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_9 : checkProfileCanon true 9 10 3 ivs_g10_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_9) (mask := mask_g10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_9_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_10_8 : statsWU 274 78 40 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_40
private def ivs_g10_3_10 : List AQInterval := [⟨8, 237, 3, 1284618, 2912745, 69019480493, 67294392687, 0⟩, ⟨8, 203, 1, 2912746, 4490000, 244562820688, 244410364654, 0⟩]
private def mask_g10_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_10 : checkProfileCanon true 10 10 3 ivs_g10_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_10) (mask := mask_g10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_11_8 : statsWU 273 78 40 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_40
private def ivs_g10_3_11 : List AQInterval := [⟨8, 241, 3, 1415689, 3159032, 54259730787, 53387688874, 0⟩, ⟨8, 202, 1, 3159033, 4490000, 225498251620, 225389139543, 0⟩]
private def mask_g10_3_11 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_11 : checkProfileCanon true 11 10 3 ivs_g10_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_11) (mask := mask_g10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_11_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_12_8 : statsWU 272 78 40 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_40
private def ivs_g10_3_12 : List AQInterval := [⟨8, 244, 3, 1546760, 3347705, 40028325408, 39266390274, 0⟩, ⟨8, 190, 0, 3347706, 4490000, 422811581930, 423200656911, 0⟩]
private def mask_g10_3_12 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_12 : checkProfileCanon true 12 10 3 ivs_g10_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_12) (mask := mask_g10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_12_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_13_8 : statsWU 271 78 40 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_40
private def ivs_g10_3_13 : List AQInterval := [⟨8, 247, 3, 1677831, 3515789, 27698166810, 27025364130, 0⟩, ⟨8, 190, 0, 3515790, 4490000, 412303173369, 412265344319, 0⟩]
private def mask_g10_3_13 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_13 : checkProfileCanon true 13 10 3 ivs_g10_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_13) (mask := mask_g10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_13_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_14_8 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_40
private def ivs_g10_3_14 : List AQInterval := [⟨8, 250, 3, 1808902, 3663609, 17154859993, 16359564779, 0⟩, ⟨8, 191, 0, 3663610, 4490000, 414420823394, 414388650947, 0⟩]
private def mask_g10_3_14 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_14 : checkProfileCanon true 14 10 3 ivs_g10_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_14) (mask := mask_g10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_14_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_15_8 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_40
private def ivs_g10_3_15 : List AQInterval := [⟨8, 252, 3, 1939973, 3792506, 3645642196, 2962142648, 0⟩, ⟨8, 204, 1, 3792507, 4490000, 204944747603, 204867267576, 0⟩]
private def mask_g10_3_15 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_15 : checkProfileCanon true 15 10 3 ivs_g10_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_15) (mask := mask_g10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_15_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_16_8 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_40
private def ivs_g10_3_16 : List AQInterval := [⟨8, 256, 3, 2071044, 3886447, 1443988097, 851406123, 0⟩, ⟨8, 206, 1, 3886448, 4490000, 195061775270, 194931575183, 0⟩]
private def mask_g10_3_16 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_16 : checkProfileCanon true 16 10 3 ivs_g10_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_16) (mask := mask_g10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_16_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_17_8 : statsWU 267 78 40 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_40
private def ivs_g10_3_17 : List AQInterval := [⟨8, 259, 3, 2202115, 3872771, 0, 0, 0⟩, ⟨8, 209, 1, 3872772, 4490000, 221235175815, 221022518586, 0⟩]
private def mask_g10_3_17 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_17 : checkProfileCanon true 17 10 3 ivs_g10_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_17) (mask := mask_g10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_17_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_18_8 : statsWU 266 78 40 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_40
private def ivs_g10_3_18 : List AQInterval := [⟨8, 256, 3, 2333186, 3656210, 0, 0, 0⟩, ⟨8, 226, 2, 3656211, 4490000, 0, 0, 0⟩]
private def mask_g10_3_18 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_18 : checkProfileCanon true 18 10 3 ivs_g10_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_18) (mask := mask_g10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_18_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_19_8 : statsWU 265 78 40 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_40
private def ivs_g10_3_19 : List AQInterval := [⟨8, 253, 3, 2464257, 3244953, 0, 0, 0⟩, ⟨8, 228, 2, 3244954, 4490000, 66389797486, 65896463481, 0⟩]
private def mask_g10_3_19 (i : Nat) : Bool := (i == 8)
private def pSt_g10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_19 : checkProfileCanon true 19 10 3 ivs_g10_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_19) (mask := mask_g10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_8.symm)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_19_8.symm)
    (by decide +kernel)

private theorem hst_g10_3_20_13 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) := groupStats_280_83_40
private def ivs_g10_3_20 : List AQInterval := [⟨13, 275, 3, 2595328, 4360778, 7633925351, 6932165398, 0⟩, ⟨13, 225, 1, 4360779, 4490000, 533249244002, 532954014281, 0⟩]
private def mask_g10_3_20 (i : Nat) : Bool := (i == 13)
private def pSt_g10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (432058, 69181596, 23278652, 13207550334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_20 : checkProfileCanon true 20 10 3 ivs_g10_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_20) (mask := mask_g10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_13.symm)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_20_13.symm)
    (by decide +kernel)

private theorem hst_g10_3_21_13 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) := groupStats_279_83_40
private def ivs_g10_3_21 : List AQInterval := [⟨13, 279, 3, 2726399, 4431213, 4975818573, 4282901275, 0⟩, ⟨13, 241, 2, 4431214, 4490000, 42767562587, 42524113122, 0⟩]
private def mask_g10_3_21 (i : Nat) : Bool := (i == 13)
private def pSt_g10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (430254, 68676476, 23179186, 13066116734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_21 : checkProfileCanon true 21 10 3 ivs_g10_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_21) (mask := mask_g10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_13.symm)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_21_13.symm)
    (by decide +kernel)

private theorem hst_g10_3_22_13 : statsWU 278 83 40 = (428450, 68173160, 23079720, 12925691570) := groupStats_278_83_40
private def ivs_g10_3_22 : List AQInterval := [⟨13, 281, 3, 2857470, 4384354, 0, 0, 0⟩, ⟨13, 242, 2, 4384355, 4490000, 26973647832, 26680096641, 0⟩]
private def mask_g10_3_22 (i : Nat) : Bool := (i == 13)
private def pSt_g10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (428450, 68173160, 23079720, 12925691570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_22 : checkProfileCanon true 22 10 3 ivs_g10_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_22) (mask := mask_g10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_13.symm)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_22_13.symm)
    (by decide +kernel)

private theorem hst_g10_3_23_2 : statsWU 187 61 28 = (155295, 16806370, 6107255, 2152699290) := groupStats_187_61_28
private def ivs_g10_3_23 : List AQInterval := [⟨2, 192, 2, 2988541, 4082708, 14757237027, 14523485237, 0⟩, ⟨2, 197, 2, 4082709, 4490000, 0, 0, 0⟩]
private def mask_g10_3_23 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155295, 16806370, 6107255, 2152699290)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_23 : checkProfileCanon true 23 10 3 ivs_g10_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_23) (mask := mask_g10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_23_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_24_12 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) := groupStats_281_90_44
private def ivs_g10_3_24 : List AQInterval := [⟨12, 279, 3, 3119612, 4490000, 0, 0, 0⟩]
private def mask_g10_3_24 (i : Nat) : Bool := (i == 12)
private def pSt_g10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (501255, 81331620, 29240535, 15630859560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_24 : checkProfileCanon true 24 10 3 ivs_g10_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_24) (mask := mask_g10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_12.symm)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_24_12.symm)
    (by decide +kernel)

private theorem hst_g10_3_25_12 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) := groupStats_280_90_44
private def ivs_g10_3_25 : List AQInterval := [⟨12, 281, 3, 3250683, 4490000, 0, 0, 0⟩]
private def mask_g10_3_25 (i : Nat) : Bool := (i == 12)
private def pSt_g10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (499140, 80737305, 29114010, 15463857045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_25 : checkProfileCanon true 25 10 3 ivs_g10_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_25) (mask := mask_g10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_12.symm)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_25_12.symm)
    (by decide +kernel)

private theorem hst_g10_3_26_12 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) := groupStats_279_90_44
private def ivs_g10_3_26 : List AQInterval := [⟨12, 283, 3, 3381754, 4490000, 0, 0, 0⟩]
private def mask_g10_3_26 (i : Nat) : Bool := (i == 12)
private def pSt_g10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (497025, 80145105, 28987485, 15298041045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_26 : checkProfileCanon true 26 10 3 ivs_g10_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_26) (mask := mask_g10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_12.symm)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_26_12.symm)
    (by decide +kernel)

private theorem hst_g10_3_27_12 : statsWU 278 90 44 = (494910, 79555020, 28860960, 15133407330) := groupStats_278_90_44
private def ivs_g10_3_27 : List AQInterval := [⟨12, 286, 3, 3512825, 4416955, 0, 0, 0⟩, ⟨12, 250, 2, 4416956, 4490000, 173201786783, 172480461090, 0⟩]
private def mask_g10_3_27 (i : Nat) : Bool := (i == 12)
private def pSt_g10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (494910, 79555020, 28860960, 15133407330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_27 : checkProfileCanon true 27 10 3 ivs_g10_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_27) (mask := mask_g10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_12.symm)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_27_12.symm)
    (by decide +kernel)

private theorem hst_g10_3_28_9 : statsWU 274 94 46 = (525084, 83833806, 31928040, 15759792874) := groupStats_274_94_46
private def ivs_g10_3_28 : List AQInterval := [⟨9, 282, 3, 3643896, 4490000, 0, 0, 0⟩]
private def mask_g10_3_28 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (525084, 83833806, 31928040, 15759792874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_28 : checkProfileCanon true 28 10 3 ivs_g10_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_28) (mask := mask_g10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_28_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_29_16 : statsWU 321 98 50 = (682500, 125741875, 43437275, 27546841875) := groupStats_321_98_50
private def ivs_g10_3_29 : List AQInterval := [⟨16, 315, 3, 3774967, 4490000, 0, 0, 0⟩]
private def mask_g10_3_29 (i : Nat) : Bool := (i == 16)
private def pSt_g10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (682500, 125741875, 43437275, 27546841875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_29 : checkProfileCanon true 29 10 3 ivs_g10_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_29) (mask := mask_g10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_29_16.symm)
    (by decide +kernel)

private theorem hst_g10_3_30_16 : statsWU 320 98 50 = (680000, 124939375, 43274350, 27289239375) := groupStats_320_98_50
private def ivs_g10_3_30 : List AQInterval := [⟨16, 315, 3, 3906038, 4490000, 0, 0, 0⟩]
private def mask_g10_3_30 (i : Nat) : Bool := (i == 16)
private def pSt_g10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_30 : checkProfileCanon true 30 10 3 ivs_g10_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_30) (mask := mask_g10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_30_16.symm)
    (by decide +kernel)

private theorem hst_g10_3_31_16 : statsWU 319 98 50 = (677500, 124139375, 43111425, 27033239375) := groupStats_319_98_50
private def ivs_g10_3_31 : List AQInterval := [⟨16, 316, 3, 4037109, 4490000, 0, 0, 0⟩]
private def mask_g10_3_31 (i : Nat) : Bool := (i == 16)
private def pSt_g10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_31 : checkProfileCanon true 31 10 3 ivs_g10_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_31) (mask := mask_g10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_31_16.symm)
    (by decide +kernel)

private theorem hst_g10_3_32_16 : statsWU 318 98 50 = (675000, 123341875, 42948500, 26778836875) := groupStats_318_98_50
private def ivs_g10_3_32 : List AQInterval := [⟨16, 317, 3, 4168180, 4490000, 0, 0, 0⟩]
private def mask_g10_3_32 (i : Nat) : Bool := (i == 16)
private def pSt_g10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_32 : checkProfileCanon true 32 10 3 ivs_g10_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_32) (mask := mask_g10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_32_16.symm)
    (by decide +kernel)

theorem groupHi_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g10_3_7, hpr_g10_3_7⟩
  | 8 => exact ⟨ivs_g10_3_8, hpr_g10_3_8⟩
  | 9 => exact ⟨ivs_g10_3_9, hpr_g10_3_9⟩
  | 10 => exact ⟨ivs_g10_3_10, hpr_g10_3_10⟩
  | 11 => exact ⟨ivs_g10_3_11, hpr_g10_3_11⟩
  | 12 => exact ⟨ivs_g10_3_12, hpr_g10_3_12⟩
  | 13 => exact ⟨ivs_g10_3_13, hpr_g10_3_13⟩
  | 14 => exact ⟨ivs_g10_3_14, hpr_g10_3_14⟩
  | 15 => exact ⟨ivs_g10_3_15, hpr_g10_3_15⟩
  | 16 => exact ⟨ivs_g10_3_16, hpr_g10_3_16⟩
  | 17 => exact ⟨ivs_g10_3_17, hpr_g10_3_17⟩
  | 18 => exact ⟨ivs_g10_3_18, hpr_g10_3_18⟩
  | 19 => exact ⟨ivs_g10_3_19, hpr_g10_3_19⟩
  | 20 => exact ⟨ivs_g10_3_20, hpr_g10_3_20⟩
  | 21 => exact ⟨ivs_g10_3_21, hpr_g10_3_21⟩
  | 22 => exact ⟨ivs_g10_3_22, hpr_g10_3_22⟩
  | 23 => exact ⟨ivs_g10_3_23, hpr_g10_3_23⟩
  | 24 => exact ⟨ivs_g10_3_24, hpr_g10_3_24⟩
  | 25 => exact ⟨ivs_g10_3_25, hpr_g10_3_25⟩
  | 26 => exact ⟨ivs_g10_3_26, hpr_g10_3_26⟩
  | 27 => exact ⟨ivs_g10_3_27, hpr_g10_3_27⟩
  | 28 => exact ⟨ivs_g10_3_28, hpr_g10_3_28⟩
  | 29 => exact ⟨ivs_g10_3_29, hpr_g10_3_29⟩
  | 30 => exact ⟨ivs_g10_3_30, hpr_g10_3_30⟩
  | 31 => exact ⟨ivs_g10_3_31, hpr_g10_3_31⟩
  | 32 => exact ⟨ivs_g10_3_32, hpr_g10_3_32⟩
  | _ + 33 => omega

private abbrev pB_g10_4_0 := baseRank_48_21
private abbrev pT_g10_4_0 := tailRank_48_21
private theorem hpT_g10_4_0 : buildWUTables 48 21 = (pB_g10_4_0, pT_g10_4_0) := rank_eq_48_21
private abbrev pB_g10_4_2 := baseRank_61_27
private abbrev pT_g10_4_2 := tailRank_61_27
private theorem hpT_g10_4_2 : buildWUTables 61 27 = (pB_g10_4_2, pT_g10_4_2) := rank_eq_61_27
private abbrev pB_g10_4_8 := baseRank_78_39
private abbrev pT_g10_4_8 := tailRank_78_39
private theorem hpT_g10_4_8 : buildWUTables 78 39 = (pB_g10_4_8, pT_g10_4_8) := rank_eq_78_39
private abbrev pB_g10_4_9 := baseRank_94_45
private abbrev pT_g10_4_9 := tailRank_94_45
private theorem hpT_g10_4_9 : buildWUTables 94 45 = (pB_g10_4_9, pT_g10_4_9) := rank_eq_94_45
private abbrev pB_g10_4_12 := baseRank_90_43
private abbrev pT_g10_4_12 := tailRank_90_43
private theorem hpT_g10_4_12 : buildWUTables 90 43 = (pB_g10_4_12, pT_g10_4_12) := rank_eq_90_43
private abbrev pB_g10_4_13 := baseRank_83_39
private abbrev pT_g10_4_13 := tailRank_83_39
private theorem hpT_g10_4_13 : buildWUTables 83 39 = (pB_g10_4_13, pT_g10_4_13) := rank_eq_83_39
private abbrev pB_g10_4_16 := baseRank_98_49
private abbrev pT_g10_4_16 := tailRank_98_49
private theorem hpT_g10_4_16 : buildWUTables 98 49 = (pB_g10_4_16, pT_g10_4_16) := rank_eq_98_49
private def pTbl_g10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_4_0, pT_g10_4_0)
  | 2 => (pB_g10_4_2, pT_g10_4_2)
  | 8 => (pB_g10_4_8, pT_g10_4_8)
  | 9 => (pB_g10_4_9, pT_g10_4_9)
  | 12 => (pB_g10_4_12, pT_g10_4_12)
  | 13 => (pB_g10_4_13, pT_g10_4_13)
  | 16 => (pB_g10_4_16, pT_g10_4_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_4_6_8 : statsWU 278 78 39 = (384000, 60650800, 19479200, 11473695600) := groupStats_278_78_39
private def ivs_g10_4_6 : List AQInterval := [⟨8, 232, 4, 760334, 1135118, 0, 0, 0⟩, ⟨8, 225, 3, 1135119, 2411589, 85915177969, 83976800927, 0⟩, ⟨8, 189, 0, 2411590, 4490000, 426534135222, 426516631886, 0⟩]
private def mask_g10_4_6 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (384000, 60650800, 19479200, 11473695600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_6 : checkProfileCanon true 6 10 4 ivs_g10_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_6) (mask := mask_g10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_6_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_7_0 : statsWU 173 48 21 = (92400, 9068906, 2857162, 1068202982) := groupStats_173_48_21
private def ivs_g10_4_7 : List AQInterval := [⟨0, 147, 2, 891405, 1935169, 31412365839, 31204565364, 0⟩, ⟨0, 157, 2, 1935170, 3025554, 0, 0, 0⟩, ⟨0, 115, 0, 3025555, 4490000, 79633860353, 80308387506, 0⟩]
private def mask_g10_4_7 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92400, 9068906, 2857162, 1068202982)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_7 : checkProfileCanon true 7 10 4 ivs_g10_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_7) (mask := mask_g10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_7_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_8_0 : statsWU 172 48 21 = (91784, 8962338, 2837681, 1049766718) := groupStats_172_48_21
private def ivs_g10_4_8 : List AQInterval := [⟨0, 149, 2, 1022476, 2207607, 20812574389, 20651682172, 0⟩, ⟨0, 159, 2, 2207608, 3036507, 0, 0, 0⟩, ⟨0, 117, 0, 3036508, 4490000, 181845964791, 181884800901, 0⟩]
private def mask_g10_4_8 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91784, 8962338, 2837681, 1049766718)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_8 : checkProfileCanon true 8 10 4 ivs_g10_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_8) (mask := mask_g10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_8_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_9_0 : statsWU 171 48 21 = (91168, 8856386, 2818200, 1031542974) := groupStats_171_48_21
private def ivs_g10_4_9 : List AQInterval := [⟨0, 151, 2, 1153547, 2384579, 13079097500, 12927936362, 0⟩, ⟨0, 159, 2, 2384580, 2956312, 0, 0, 0⟩, ⟨0, 123, 0, 2956313, 4490000, 204257341574, 204280468350, 0⟩]
private def mask_g10_4_9 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91168, 8856386, 2818200, 1031542974)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_9 : checkProfileCanon true 9 10 4 ivs_g10_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_9) (mask := mask_g10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_9_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_10_8 : statsWU 274 78 39 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_39
private def ivs_g10_4_10 : List AQInterval := [⟨8, 237, 3, 1284618, 2912745, 69019480493, 67294392687, 0⟩, ⟨8, 203, 1, 2912746, 4490000, 244562820688, 244410364654, 0⟩]
private def mask_g10_4_10 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_10 : checkProfileCanon true 10 10 4 ivs_g10_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_10) (mask := mask_g10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_10_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_11_8 : statsWU 273 78 39 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_39
private def ivs_g10_4_11 : List AQInterval := [⟨8, 241, 3, 1415689, 3159032, 54259730787, 53387688874, 0⟩, ⟨8, 202, 1, 3159033, 4490000, 225498251620, 225389139543, 0⟩]
private def mask_g10_4_11 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_11 : checkProfileCanon true 11 10 4 ivs_g10_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_11) (mask := mask_g10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_11_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_12_8 : statsWU 272 78 39 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_39
private def ivs_g10_4_12 : List AQInterval := [⟨8, 244, 3, 1546760, 3347705, 40028325408, 39266390274, 0⟩, ⟨8, 190, 0, 3347706, 4490000, 422811581930, 423200656911, 0⟩]
private def mask_g10_4_12 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_12 : checkProfileCanon true 12 10 4 ivs_g10_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_12) (mask := mask_g10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_12_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_13_8 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_39
private def ivs_g10_4_13 : List AQInterval := [⟨8, 247, 3, 1677831, 3515789, 27698166810, 27025364130, 0⟩, ⟨8, 190, 0, 3515790, 4490000, 412303173369, 412265344319, 0⟩]
private def mask_g10_4_13 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_13 : checkProfileCanon true 13 10 4 ivs_g10_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_13) (mask := mask_g10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_13_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_14_8 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_39
private def ivs_g10_4_14 : List AQInterval := [⟨8, 250, 3, 1808902, 3663609, 17154859993, 16359564779, 0⟩, ⟨8, 191, 0, 3663610, 4490000, 414420823394, 414388650947, 0⟩]
private def mask_g10_4_14 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_14 : checkProfileCanon true 14 10 4 ivs_g10_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_14) (mask := mask_g10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_14_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_15_8 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_39
private def ivs_g10_4_15 : List AQInterval := [⟨8, 252, 3, 1939973, 3792506, 3645642196, 2962142648, 0⟩, ⟨8, 204, 1, 3792507, 4490000, 204944747603, 204867267576, 0⟩]
private def mask_g10_4_15 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_15 : checkProfileCanon true 15 10 4 ivs_g10_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_15) (mask := mask_g10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_15_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_16_8 : statsWU 268 78 39 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_39
private def ivs_g10_4_16 : List AQInterval := [⟨8, 256, 3, 2071044, 3886447, 1443988097, 851406123, 0⟩, ⟨8, 206, 1, 3886448, 4490000, 195061775270, 194931575183, 0⟩]
private def mask_g10_4_16 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_16 : checkProfileCanon true 16 10 4 ivs_g10_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_16) (mask := mask_g10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_16_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_17_8 : statsWU 267 78 39 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_39
private def ivs_g10_4_17 : List AQInterval := [⟨8, 259, 3, 2202115, 3872771, 0, 0, 0⟩, ⟨8, 209, 1, 3872772, 4490000, 221235175815, 221022518586, 0⟩]
private def mask_g10_4_17 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_17 : checkProfileCanon true 17 10 4 ivs_g10_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_17) (mask := mask_g10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_17_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_18_8 : statsWU 266 78 39 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_39
private def ivs_g10_4_18 : List AQInterval := [⟨8, 256, 3, 2333186, 3656210, 0, 0, 0⟩, ⟨8, 226, 2, 3656211, 4490000, 0, 0, 0⟩]
private def mask_g10_4_18 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_18 : checkProfileCanon true 18 10 4 ivs_g10_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_18) (mask := mask_g10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_18_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_19_8 : statsWU 265 78 39 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_39
private def ivs_g10_4_19 : List AQInterval := [⟨8, 253, 3, 2464257, 3244953, 0, 0, 0⟩, ⟨8, 228, 2, 3244954, 4490000, 66389797486, 65896463481, 0⟩]
private def mask_g10_4_19 (i : Nat) : Bool := (i == 8)
private def pSt_g10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_19 : checkProfileCanon true 19 10 4 ivs_g10_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_19) (mask := mask_g10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_8.symm)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_19_8.symm)
    (by decide +kernel)

private theorem hst_g10_4_20_13 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) := groupStats_280_83_39
private def ivs_g10_4_20 : List AQInterval := [⟨13, 276, 3, 2595328, 4353645, 3306490984, 2607441869, 0⟩, ⟨13, 225, 1, 4353646, 4490000, 536220322328, 535925163169, 0⟩]
private def mask_g10_4_20 (i : Nat) : Bool := (i == 13)
private def pSt_g10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (431100, 69027600, 23200580, 13178216100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_20 : checkProfileCanon true 20 10 4 ivs_g10_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_20) (mask := mask_g10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_13.symm)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_20_13.symm)
    (by decide +kernel)

private theorem hst_g10_4_21_13 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) := groupStats_279_83_39
private def ivs_g10_4_21 : List AQInterval := [⟨13, 279, 3, 2726399, 4366721, 0, 0, 0⟩, ⟨13, 241, 2, 4366722, 4490000, 38275476446, 38091236214, 0⟩]
private def mask_g10_4_21 (i : Nat) : Bool := (i == 13)
private def pSt_g10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (429300, 68523600, 23101440, 13037096100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_21 : checkProfileCanon true 21 10 4 ivs_g10_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_21) (mask := mask_g10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_13.symm)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_21_13.symm)
    (by decide +kernel)

private theorem hst_g10_4_22_2 : statsWU 188 61 27 = (155330, 16887850, 6091456, 2174207420) := groupStats_188_61_27
private def ivs_g10_4_22 : List AQInterval := [⟨2, 190, 2, 2857470, 3930249, 14482991348, 14236628201, 0⟩, ⟨2, 198, 2, 3930250, 4482549, 0, 0, 0⟩, ⟨2, 166, 1, 4482550, 4490000, 92841595740, 92724534161, 0⟩]
private def mask_g10_4_22 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155330, 16887850, 6091456, 2174207420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_22 : checkProfileCanon true 22 10 4 ivs_g10_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_22) (mask := mask_g10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_22_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_23_13 : statsWU 277 83 39 = (425700, 67521000, 22903160, 12757871100) := groupStats_277_83_39
private def ivs_g10_4_23 : List AQInterval := [⟨13, 273, 3, 2988541, 3890603, 0, 0, 0⟩, ⟨13, 243, 2, 3890604, 4490000, 127102661830, 126526581922, 0⟩]
private def mask_g10_4_23 (i : Nat) : Bool := (i == 13)
private def pSt_g10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (425700, 67521000, 22903160, 12757871100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_23 : checkProfileCanon true 23 10 4 ivs_g10_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_23) (mask := mask_g10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_13.symm)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_23_13.symm)
    (by decide +kernel)

private theorem hst_g10_4_24_12 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) := groupStats_281_90_43
private def ivs_g10_4_24 : List AQInterval := [⟨12, 280, 3, 3119612, 4490000, 0, 0, 0⟩]
private def mask_g10_4_24 (i : Nat) : Bool := (i == 12)
private def pSt_g10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (500544, 81215728, 29177258, 15608641136)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_24 : checkProfileCanon true 24 10 4 ivs_g10_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_24) (mask := mask_g10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_12.symm)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_24_12.symm)
    (by decide +kernel)

private theorem hst_g10_4_25_12 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) := groupStats_280_90_43
private def ivs_g10_4_25 : List AQInterval := [⟨12, 282, 3, 3250683, 4490000, 0, 0, 0⟩]
private def mask_g10_4_25 (i : Nat) : Bool := (i == 12)
private def pSt_g10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (498432, 80622256, 29051000, 15441875504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_25 : checkProfileCanon true 25 10 4 ivs_g10_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_25) (mask := mask_g10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_12.symm)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_25_12.symm)
    (by decide +kernel)

private theorem hst_g10_4_26_12 : statsWU 279 90 43 = (496320, 80030896, 28924742, 15276294704) := groupStats_279_90_43
private def ivs_g10_4_26 : List AQInterval := [⟨12, 284, 3, 3381754, 4490000, 0, 0, 0⟩]
private def mask_g10_4_26 (i : Nat) : Bool := (i == 12)
private def pSt_g10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (496320, 80030896, 28924742, 15276294704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_26 : checkProfileCanon true 26 10 4 ivs_g10_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_26) (mask := mask_g10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_12.symm)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_26_12.symm)
    (by decide +kernel)

private theorem hst_g10_4_27_12 : statsWU 278 90 43 = (494208, 79441648, 28798484, 15111894512) := groupStats_278_90_43
private def ivs_g10_4_27 : List AQInterval := [⟨12, 286, 3, 3512825, 4214755, 0, 0, 0⟩, ⟨12, 252, 2, 4214756, 4490000, 197920835522, 197008206950, 0⟩]
private def mask_g10_4_27 (i : Nat) : Bool := (i == 12)
private def pSt_g10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (494208, 79441648, 28798484, 15111894512)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_27 : checkProfileCanon true 27 10 4 ivs_g10_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_27) (mask := mask_g10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_12.symm)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_27_12.symm)
    (by decide +kernel)

private theorem hst_g10_4_28_9 : statsWU 274 94 45 = (524400, 83724025, 31864430, 15739209925) := groupStats_274_94_45
private def ivs_g10_4_28 : List AQInterval := [⟨9, 286, 3, 3643896, 4490000, 0, 0, 0⟩]
private def mask_g10_4_28 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (524400, 83724025, 31864430, 15739209925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_28 : checkProfileCanon true 28 10 4 ivs_g10_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_28) (mask := mask_g10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_28_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_29_16 : statsWU 321 98 49 = (682500, 125741875, 43437275, 27546841875) := groupStats_321_98_49
private def ivs_g10_4_29 : List AQInterval := [⟨16, 315, 3, 3774967, 4490000, 0, 0, 0⟩]
private def mask_g10_4_29 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (682500, 125741875, 43437275, 27546841875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_29 : checkProfileCanon true 29 10 4 ivs_g10_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_29) (mask := mask_g10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_29_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_30_16 : statsWU 320 98 49 = (680000, 124939375, 43274350, 27289239375) := groupStats_320_98_49
private def ivs_g10_4_30 : List AQInterval := [⟨16, 315, 3, 3906038, 4490000, 0, 0, 0⟩]
private def mask_g10_4_30 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_30 : checkProfileCanon true 30 10 4 ivs_g10_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_30) (mask := mask_g10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_30_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_31_16 : statsWU 319 98 49 = (677500, 124139375, 43111425, 27033239375) := groupStats_319_98_49
private def ivs_g10_4_31 : List AQInterval := [⟨16, 316, 3, 4037109, 4490000, 0, 0, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_31 : checkProfileCanon true 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_31_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_32_16 : statsWU 318 98 49 = (675000, 123341875, 42948500, 26778836875) := groupStats_318_98_49
private def ivs_g10_4_32 : List AQInterval := [⟨16, 317, 3, 4168180, 4490000, 0, 0, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_32 : checkProfileCanon true 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_32_16.symm)
    (by decide +kernel)

theorem groupHi_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g10_4_6, hpr_g10_4_6⟩
  | 7 => exact ⟨ivs_g10_4_7, hpr_g10_4_7⟩
  | 8 => exact ⟨ivs_g10_4_8, hpr_g10_4_8⟩
  | 9 => exact ⟨ivs_g10_4_9, hpr_g10_4_9⟩
  | 10 => exact ⟨ivs_g10_4_10, hpr_g10_4_10⟩
  | 11 => exact ⟨ivs_g10_4_11, hpr_g10_4_11⟩
  | 12 => exact ⟨ivs_g10_4_12, hpr_g10_4_12⟩
  | 13 => exact ⟨ivs_g10_4_13, hpr_g10_4_13⟩
  | 14 => exact ⟨ivs_g10_4_14, hpr_g10_4_14⟩
  | 15 => exact ⟨ivs_g10_4_15, hpr_g10_4_15⟩
  | 16 => exact ⟨ivs_g10_4_16, hpr_g10_4_16⟩
  | 17 => exact ⟨ivs_g10_4_17, hpr_g10_4_17⟩
  | 18 => exact ⟨ivs_g10_4_18, hpr_g10_4_18⟩
  | 19 => exact ⟨ivs_g10_4_19, hpr_g10_4_19⟩
  | 20 => exact ⟨ivs_g10_4_20, hpr_g10_4_20⟩
  | 21 => exact ⟨ivs_g10_4_21, hpr_g10_4_21⟩
  | 22 => exact ⟨ivs_g10_4_22, hpr_g10_4_22⟩
  | 23 => exact ⟨ivs_g10_4_23, hpr_g10_4_23⟩
  | 24 => exact ⟨ivs_g10_4_24, hpr_g10_4_24⟩
  | 25 => exact ⟨ivs_g10_4_25, hpr_g10_4_25⟩
  | 26 => exact ⟨ivs_g10_4_26, hpr_g10_4_26⟩
  | 27 => exact ⟨ivs_g10_4_27, hpr_g10_4_27⟩
  | 28 => exact ⟨ivs_g10_4_28, hpr_g10_4_28⟩
  | 29 => exact ⟨ivs_g10_4_29, hpr_g10_4_29⟩
  | 30 => exact ⟨ivs_g10_4_30, hpr_g10_4_30⟩
  | 31 => exact ⟨ivs_g10_4_31, hpr_g10_4_31⟩
  | 32 => exact ⟨ivs_g10_4_32, hpr_g10_4_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
