import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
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

private abbrev pB_g8_2_0 := baseRank_92_45
private abbrev pT_g8_2_0 := tailRank_92_45
private theorem hpT_g8_2_0 : buildWUTables 92 45 = (pB_g8_2_0, pT_g8_2_0) := rank_eq_92_45
private abbrev pB_g8_2_1 := baseRank_63_29
private abbrev pT_g8_2_1 := tailRank_63_29
private theorem hpT_g8_2_1 : buildWUTables 63 29 = (pB_g8_2_1, pT_g8_2_1) := rank_eq_63_29
private abbrev pB_g8_2_2 := baseRank_85_41
private abbrev pT_g8_2_2 := tailRank_85_41
private theorem hpT_g8_2_2 : buildWUTables 85 41 = (pB_g8_2_2, pT_g8_2_2) := rank_eq_85_41
private abbrev pB_g8_2_8 := baseRank_72_34
private abbrev pT_g8_2_8 := tailRank_72_34
private theorem hpT_g8_2_8 : buildWUTables 72 34 = (pB_g8_2_8, pT_g8_2_8) := rank_eq_72_34
private abbrev pB_g8_2_11 := baseRank_80_41
private abbrev pT_g8_2_11 := tailRank_80_41
private theorem hpT_g8_2_11 : buildWUTables 80 41 = (pB_g8_2_11, pT_g8_2_11) := rank_eq_80_41
private abbrev pB_g8_2_16 := baseRank_76_36
private abbrev pT_g8_2_16 := tailRank_76_36
private theorem hpT_g8_2_16 : buildWUTables 76 36 = (pB_g8_2_16, pT_g8_2_16) := rank_eq_76_36
private abbrev pB_g8_2_21 := baseRank_83_40
private abbrev pT_g8_2_21 := tailRank_83_40
private theorem hpT_g8_2_21 : buildWUTables 83 40 = (pB_g8_2_21, pT_g8_2_21) := rank_eq_83_40
private def pTbl_g8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_2_0, pT_g8_2_0)
  | 1 => (pB_g8_2_1, pT_g8_2_1)
  | 2 => (pB_g8_2_2, pT_g8_2_2)
  | 8 => (pB_g8_2_8, pT_g8_2_8)
  | 11 => (pB_g8_2_11, pT_g8_2_11)
  | 16 => (pB_g8_2_16, pT_g8_2_16)
  | 21 => (pB_g8_2_21, pT_g8_2_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_2_6_2 : statsWU 294 85 41 = (477225, 79994880, 26352620, 16019730720) := groupStats_294_85_41
private def ivs_g8_2_6 : List AQInterval := [⟨2, 258, 5, 769673, 1945423, 6834659651, 5703779937, 0⟩, ⟨2, 230, 2, 1945424, 4232425, 439853285512, 439344573847, 0⟩, ⟨2, 291, 3, 4232426, 6560000, 0, 0, 0⟩]
private def mask_g8_2_6 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477225, 79994880, 26352620, 16019730720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_6 : checkProfileCanon true 6 8 2 ivs_g8_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_6) (mask := mask_g8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_7_2 : statsWU 293 85 41 = (475335, 79439220, 26245891, 15856366680) := groupStats_293_85_41
private def ivs_g8_2_7 : List AQInterval := [⟨2, 259, 5, 900744, 1869806, 0, 0, 0⟩, ⟨2, 264, 4, 1869807, 3217532, 1193924340, 270340746, 0⟩, ⟨2, 236, 2, 3217533, 6560000, 0, 0, 0⟩]
private def mask_g8_2_7 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475335, 79439220, 26245891, 15856366680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_7 : checkProfileCanon true 7 8 2 ivs_g8_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_7) (mask := mask_g8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_7_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_8_2 : statsWU 292 85 41 = (473445, 78885450, 26139162, 15694112070) := groupStats_292_85_41
private def ivs_g8_2_8 : List AQInterval := [⟨2, 254, 5, 1031815, 1537628, 0, 0, 0⟩, ⟨2, 254, 4, 1537629, 2647688, 82152652663, 80842434242, 0⟩, ⟨2, 237, 2, 2647689, 6560000, 0, 0, 0⟩]
private def mask_g8_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (473445, 78885450, 26139162, 15694112070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_8 : checkProfileCanon true 8 8 2 ivs_g8_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_8) (mask := mask_g8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_9_0 : statsWU 296 92 45 = (554208, 94363112, 33080371, 19078200632) := groupStats_296_92_45
private def ivs_g8_2_9 : List AQInterval := [⟨0, 268, 5, 1162886, 2144739, 12349242150, 11002265342, 0⟩, ⟨0, 273, 4, 2144740, 3457501, 22028147807, 20967192322, 0⟩, ⟨0, 295, 3, 3457502, 6560000, 0, 0, 0⟩]
private def mask_g8_2_9 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554208, 94363112, 33080371, 19078200632)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_9 : checkProfileCanon true 9 8 2 ivs_g8_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_9) (mask := mask_g8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_9_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_10_0 : statsWU 295 92 45 = (552000, 93709544, 32945338, 18884744504) := groupStats_295_92_45
private def ivs_g8_2_10 : List AQInterval := [⟨0, 266, 5, 1293957, 1826002, 0, 0, 0⟩, ⟨0, 262, 4, 1826003, 2803502, 134274482829, 132019386481, 0⟩, ⟨0, 217, 1, 2803503, 6560000, 679266105662, 679103994702, 0⟩]
private def mask_g8_2_10 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552000, 93709544, 32945338, 18884744504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_10 : checkProfileCanon true 10 8 2 ivs_g8_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_10) (mask := mask_g8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_10_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_11_11 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private def ivs_g8_2_11 : List AQInterval := [⟨11, 250, 4, 1425028, 2723147, 13076734080, 12288323813, 0⟩, ⟨11, 231, 2, 2723148, 5340547, 161394104336, 160962036782, 0⟩, ⟨11, 297, 3, 5340548, 6560000, 0, 0, 0⟩]
private def mask_g8_2_11 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_11 : checkProfileCanon true 11 8 2 ivs_g8_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_11) (mask := mask_g8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_12_2 : statsWU 288 85 41 = (465885, 76689270, 25712246, 15056112330) := groupStats_288_85_41
private def ivs_g8_2_12 : List AQInterval := [⟨2, 259, 4, 1556099, 2502497, 126855664155, 123099041739, 0⟩, ⟨2, 257, 3, 2502498, 3978674, 154997299525, 153933599234, 0⟩, ⟨2, 242, 2, 3978675, 6560000, 0, 0, 0⟩]
private def mask_g8_2_12 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465885, 76689270, 25712246, 15056112330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_12 : checkProfileCanon true 12 8 2 ivs_g8_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_12) (mask := mask_g8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_12_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_13_2 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) := groupStats_287_85_41
private def ivs_g8_2_13 : List AQInterval := [⟨2, 265, 4, 1687170, 2833390, 80541739026, 78590593032, 0⟩, ⟨2, 266, 3, 2833391, 4565199, 101376885622, 100410266860, 0⟩, ⟨2, 303, 3, 4565200, 6560000, 0, 0, 0⟩]
private def mask_g8_2_13 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463995, 76144950, 25605517, 14899348170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_13 : checkProfileCanon true 13 8 2 ivs_g8_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_13) (mask := mask_g8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_13_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_14_2 : statsWU 286 85 41 = (462105, 75602520, 25498788, 14743670760) := groupStats_286_85_41
private def ivs_g8_2_14 : List AQInterval := [⟨2, 269, 4, 1818241, 3010550, 49637408748, 48017883913, 0⟩, ⟨2, 241, 2, 3010551, 4857925, 360079761400, 359241066646, 0⟩, ⟨2, 305, 3, 4857926, 6560000, 0, 0, 0⟩]
private def mask_g8_2_14 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462105, 75602520, 25498788, 14743670760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_14 : checkProfileCanon true 14 8 2 ivs_g8_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_14) (mask := mask_g8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_14_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_15_2 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) := groupStats_285_85_41
private def ivs_g8_2_15 : List AQInterval := [⟨2, 272, 4, 1949312, 3154552, 17164742791, 15972223914, 0⟩, ⟨2, 243, 2, 3154553, 5088361, 332189714824, 331402706826, 0⟩, ⟨2, 306, 3, 5088362, 6560000, 0, 0, 0⟩]
private def mask_g8_2_15 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460215, 75061980, 25392059, 14589076320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_15 : checkProfileCanon true 15 8 2 ivs_g8_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_15) (mask := mask_g8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_15_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_16_2 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) := groupStats_284_85_41
private def ivs_g8_2_16 : List AQInterval := [⟨2, 276, 4, 2080383, 3262931, 0, 0, 0⟩, ⟨2, 275, 3, 3262932, 5086073, 36364317650, 35607917481, 0⟩, ⟨2, 307, 3, 5086074, 6560000, 0, 0, 0⟩]
private def mask_g8_2_16 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458325, 74523330, 25285330, 14435561070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_16 : checkProfileCanon true 16 8 2 ivs_g8_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_16) (mask := mask_g8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_16_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_17_2 : statsWU 283 85 41 = (456435, 73986570, 25178601, 14283121230) := groupStats_283_85_41
private def ivs_g8_2_17 : List AQInterval := [⟨2, 277, 4, 2211454, 3152965, 0, 0, 0⟩, ⟨2, 272, 3, 3152966, 4840741, 61462170848, 60607346068, 0⟩, ⟨2, 251, 2, 4840742, 6560000, 0, 0, 0⟩]
private def mask_g8_2_17 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456435, 73986570, 25178601, 14283121230)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_17 : checkProfileCanon true 17 8 2 ivs_g8_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_17) (mask := mask_g8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_17_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_18_0 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) := groupStats_287_92_45
private def ivs_g8_2_18 : List AQInterval := [⟨0, 283, 4, 2342525, 3462486, 19923677318, 18451617882, 0⟩, ⟨0, 282, 3, 3462487, 5288178, 69724669290, 68838059714, 0⟩, ⟨0, 307, 3, 5288179, 6560000, 0, 0, 0⟩]
private def mask_g8_2_18 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534336, 88560488, 31865074, 17383701944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_18 : checkProfileCanon true 18 8 2 ivs_g8_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_18) (mask := mask_g8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_18_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_19_0 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) := groupStats_286_92_45
private def ivs_g8_2_19 : List AQInterval := [⟨0, 288, 4, 2473596, 3597271, 2314059077, 1224154430, 0⟩, ⟨0, 284, 3, 3597272, 5446259, 24716824907, 23848344585, 0⟩, ⟨0, 307, 3, 5446260, 6560000, 0, 0, 0⟩]
private def mask_g8_2_19 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532128, 87926792, 31730041, 17201831192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_19 : checkProfileCanon true 19 8 2 ivs_g8_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_19) (mask := mask_g8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_19_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_20_0 : statsWU 285 92 45 = (529920, 87295304, 31595008, 17021225624) := groupStats_285_92_45
private def ivs_g8_2_20 : List AQInterval := [⟨0, 285, 4, 2604667, 3319934, 0, 0, 0⟩, ⟨0, 277, 3, 3319935, 4873890, 108508899000, 107218935441, 0⟩, ⟨0, 308, 3, 4873891, 6560000, 0, 0, 0⟩]
private def mask_g8_2_20 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529920, 87295304, 31595008, 17021225624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_20 : checkProfileCanon true 20 8 2 ivs_g8_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_20) (mask := mask_g8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_20_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_21_0 : statsWU 284 92 45 = (527712, 86666024, 31459975, 16841880824) := groupStats_284_92_45
private theorem hst_g8_2_21_11 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_41
private def ivs_g8_2_21 : List AQInterval := [⟨0, 288, 4, 2735738, 2945164, 0, 0, 0⟩, ⟨11, 256, 3, 2945165, 4247044, 31958007293, 30694365891, 0⟩, ⟨11, 242, 2, 4247045, 6560000, 0, 0, 0⟩]
private def mask_g8_2_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527712, 86666024, 31459975, 16841880824)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_21 : checkProfileCanon true 21 8 2 ivs_g8_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_21) (mask := mask_g8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_21_0.symm | inr hi => subst hi; exact hst_g8_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_22_16 : statsWU 245 76 36 = (315536, 44455685, 15530010, 7440877415) := groupStats_245_76_36
private def ivs_g8_2_22 : List AQInterval := [⟨16, 246, 3, 2866809, 4691774, 39666252617, 38995231474, 0⟩, ⟨16, 225, 2, 4691775, 6560000, 0, 0, 0⟩]
private def mask_g8_2_22 (i : Nat) : Bool := (i == 16)
private def pSt_g8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (315536, 44455685, 15530010, 7440877415)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_22 : checkProfileCanon true 22 8 2 ivs_g8_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_22) (mask := mask_g8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_16.symm)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_22_16.symm)
    (by decide +kernel)

private theorem hst_g8_2_23_11 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_41
private def ivs_g8_2_23 : List AQInterval := [⟨11, 259, 3, 2997880, 4119864, 46397470622, 44309608979, 0⟩, ⟨11, 247, 2, 4119865, 6516072, 81803341486, 81242878476, 0⟩, ⟨11, 258, 2, 6516073, 6560000, 0, 0, 0⟩]
private def mask_g8_2_23 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_23 : checkProfileCanon true 23 8 2 ivs_g8_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_23) (mask := mask_g8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_24_11 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_41
private def ivs_g8_2_24 : List AQInterval := [⟨11, 263, 3, 3128951, 4463456, 21872262593, 20549315723, 0⟩, ⟨11, 243, 2, 4463457, 6560000, 0, 0, 0⟩]
private def mask_g8_2_24 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_24 : checkProfileCanon true 24 8 2 ivs_g8_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_24) (mask := mask_g8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_25_11 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_41
private def ivs_g8_2_25 : List AQInterval := [⟨11, 266, 3, 3260022, 4632025, 8887449105, 8043021354, 0⟩, ⟨11, 244, 2, 4632026, 6560000, 0, 0, 0⟩]
private def mask_g8_2_25 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_25 : checkProfileCanon true 25 8 2 ivs_g8_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_25) (mask := mask_g8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_26_11 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_41
private def ivs_g8_2_26 : List AQInterval := [⟨11, 269, 3, 3391093, 4752877, 0, 0, 0⟩, ⟨11, 244, 2, 4752878, 6560000, 0, 0, 0⟩]
private def mask_g8_2_26 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_26 : checkProfileCanon true 26 8 2 ivs_g8_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_26) (mask := mask_g8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_27_2 : statsWU 273 85 41 = (437535, 68722920, 24111311, 12817038780) := groupStats_273_85_41
private def ivs_g8_2_27 : List AQInterval := [⟨2, 279, 3, 3522164, 4684238, 72515703054, 70441752675, 0⟩, ⟨2, 257, 2, 4684239, 6560000, 41412787267, 40987550245, 0⟩]
private def mask_g8_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437535, 68722920, 24111311, 12817038780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_27 : checkProfileCanon true 27 8 2 ivs_g8_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_27) (mask := mask_g8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_28_2 : statsWU 272 85 41 = (435645, 68206950, 24004582, 12676178970) := groupStats_272_85_41
private def ivs_g8_2_28 : List AQInterval := [⟨2, 283, 3, 3653235, 4968288, 36974158463, 35520546483, 0⟩, ⟨2, 257, 2, 4968289, 6560000, 0, 0, 0⟩]
private def mask_g8_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435645, 68206950, 24004582, 12676178970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_28 : checkProfileCanon true 28 8 2 ivs_g8_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_28) (mask := mask_g8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_28_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_29_2 : statsWU 271 85 41 = (433755, 67692870, 23897853, 12536349210) := groupStats_271_85_41
private def ivs_g8_2_29 : List AQInterval := [⟨2, 286, 3, 3784306, 5136289, 14096994005, 13127008322, 0⟩, ⟨2, 257, 2, 5136290, 6560000, 0, 0, 0⟩]
private def mask_g8_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433755, 67692870, 23897853, 12536349210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_29 : checkProfileCanon true 29 8 2 ivs_g8_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_29) (mask := mask_g8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_30_2 : statsWU 270 85 41 = (431865, 67180680, 23791124, 12397545720) := groupStats_270_85_41
private def ivs_g8_2_30 : List AQInterval := [⟨2, 290, 3, 3915377, 5273535, 6771307645, 6059621671, 0⟩, ⟨2, 258, 2, 5273536, 6560000, 0, 0, 0⟩]
private def mask_g8_2_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431865, 67180680, 23791124, 12397545720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_30 : checkProfileCanon true 30 8 2 ivs_g8_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_30) (mask := mask_g8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_31_2 : statsWU 269 85 41 = (429975, 66670380, 23684395, 12259764720) := groupStats_269_85_41
private def ivs_g8_2_31 : List AQInterval := [⟨2, 293, 3, 4046448, 5338704, 0, 0, 0⟩, ⟨2, 258, 2, 5338705, 6560000, 0, 0, 0⟩]
private def mask_g8_2_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429975, 66670380, 23684395, 12259764720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_31 : checkProfileCanon true 31 8 2 ivs_g8_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_31) (mask := mask_g8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_32_2 : statsWU 268 85 41 = (428085, 66161970, 23577666, 12123002430) := groupStats_268_85_41
private def ivs_g8_2_32 : List AQInterval := [⟨2, 295, 3, 4177519, 5215444, 0, 0, 0⟩, ⟨2, 259, 2, 5215445, 6560000, 0, 0, 0⟩]
private def mask_g8_2_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428085, 66161970, 23577666, 12123002430)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_32 : checkProfileCanon true 32 8 2 ivs_g8_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_32) (mask := mask_g8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_32_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_33_1 : statsWU 177 63 29 = (153825, 15943375, 6231670, 1941127475) := groupStats_177_63_29
private def ivs_g8_2_33 : List AQInterval := [⟨1, 207, 2, 4308590, 5351987, 0, 0, 0⟩, ⟨1, 171, 1, 5351988, 6560000, 91845542353, 90206803495, 0⟩]
private def mask_g8_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_g8_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (153825, 15943375, 6231670, 1941127475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_33 : checkProfileCanon true 33 8 2 ivs_g8_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_33) (mask := mask_g8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_1.symm)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_33_1.symm)
    (by decide +kernel)

private theorem hst_g8_2_34_0 : statsWU 271 92 45 = (499008, 78686312, 29704546, 14623119032) := groupStats_271_92_45
private def ivs_g8_2_34 : List AQInterval := [⟨0, 308, 3, 4439661, 5910271, 0, 0, 0⟩, ⟨0, 267, 2, 5910272, 6560000, 0, 0, 0⟩]
private def mask_g8_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499008, 78686312, 29704546, 14623119032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_34 : checkProfileCanon true 34 8 2 ivs_g8_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_34) (mask := mask_g8_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_35_0 : statsWU 270 92 45 = (496800, 78087944, 29569513, 14460961304) := groupStats_270_92_45
private def ivs_g8_2_35 : List AQInterval := [⟨0, 307, 3, 4570732, 5712568, 0, 0, 0⟩, ⟨0, 264, 2, 5712569, 6560000, 0, 0, 0⟩]
private def mask_g8_2_35 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496800, 78087944, 29569513, 14460961304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_35 : checkProfileCanon true 35 8 2 ivs_g8_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_35) (mask := mask_g8_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_35_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_36_0 : statsWU 269 92 45 = (494592, 77491784, 29434480, 14299998104) := groupStats_269_92_45
private def ivs_g8_2_36 : List AQInterval := [⟨0, 303, 3, 4701803, 5199764, 0, 0, 0⟩, ⟨0, 264, 2, 5199765, 6560000, 83625271718, 83137052534, 0⟩]
private def mask_g8_2_36 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494592, 77491784, 29434480, 14299998104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_36 : checkProfileCanon true 36 8 2 ivs_g8_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_36) (mask := mask_g8_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_36_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_37_8 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) := groupStats_180_72_34
private def ivs_g8_2_37 : List AQInterval := [⟨8, 207, 2, 4832874, 6560000, 0, 0, 0⟩]
private def mask_g8_2_37 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197925, 21219835, 9142595, 2644281185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_37 : checkProfileCanon true 37 8 2 ivs_g8_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_37) (mask := mask_g8_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_37_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_38_8 : statsWU 179 72 34 = (196560, 20974135, 9077390, 2600055185) := groupStats_179_72_34
private def ivs_g8_2_38 : List AQInterval := [⟨8, 216, 2, 4963945, 6406369, 0, 0, 0⟩, ⟨8, 172, 1, 6406370, 6560000, 0, 0, 0⟩]
private def mask_g8_2_38 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196560, 20974135, 9077390, 2600055185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_38 : checkProfileCanon true 38 8 2 ivs_g8_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_38) (mask := mask_g8_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_38_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_39_21 : statsWU 235 83 40 = (350878, 48237156, 18802682, 7790192454) := groupStats_235_83_40
private def ivs_g8_2_39 : List AQInterval := [⟨21, 255, 2, 5095016, 6287490, 72004364489, 70719269856, 0⟩, ⟨21, 253, 2, 6287491, 6560000, 0, 0, 0⟩]
private def mask_g8_2_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (350878, 48237156, 18802682, 7790192454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_39 : checkProfileCanon true 39 8 2 ivs_g8_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_39) (mask := mask_g8_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_40_21 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) := groupStats_234_83_40
private def ivs_g8_2_40 : List AQInterval := [⟨21, 256, 2, 5226087, 6560000, 38477362065, 37893747130, 0⟩]
private def mask_g8_2_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (349074, 47813216, 18703216, 7690566554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_40 : checkProfileCanon true 40 8 2 ivs_g8_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_40) (mask := mask_g8_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_41_21 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) := groupStats_233_83_40
private def ivs_g8_2_41 : List AQInterval := [⟨21, 255, 2, 5357158, 6560000, 12716091989, 12346799028, 0⟩]
private def mask_g8_2_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347270, 47391080, 18603750, 7591786730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_41 : checkProfileCanon true 41 8 2 ivs_g8_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_41) (mask := mask_g8_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_41_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_42_11 : statsWU 242 80 41 = (341243, 47879923, 17673460, 7937488685) := groupStats_242_80_41
private def ivs_g8_2_42 : List AQInterval := [⟨11, 260, 2, 5488229, 6560000, 32643681510, 31702079648, 0⟩]
private def mask_g8_2_42 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (341243, 47879923, 17673460, 7937488685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_42 : checkProfileCanon true 42 8 2 ivs_g8_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_42) (mask := mask_g8_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_42_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_43_11 : statsWU 241 80 41 = (339562, 47473121, 17584080, 7839042601) := groupStats_241_80_41
private def ivs_g8_2_43 : List AQInterval := [⟨11, 259, 2, 5619300, 6560000, 19115938171, 18667533209, 0⟩]
private def mask_g8_2_43 (i : Nat) : Bool := (i == 11)
private def pSt_g8_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339562, 47473121, 17584080, 7839042601)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_43 : checkProfileCanon true 43 8 2 ivs_g8_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_43) (mask := mask_g8_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_43_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_44_0 : statsWU 261 92 45 = (476928, 72801992, 28354216, 13054765592) := groupStats_261_92_45
private def ivs_g8_2_44 : List AQInterval := [⟨0, 273, 2, 5750371, 6560000, 121083274255, 120079882765, 0⟩]
private def mask_g8_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (476928, 72801992, 28354216, 13054765592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_44 : checkProfileCanon true 44 8 2 ivs_g8_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_44) (mask := mask_g8_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_45_2 : statsWU 255 85 41 = (403515, 59724630, 22190189, 10436075370) := groupStats_255_85_41
private def ivs_g8_2_45 : List AQInterval := [⟨2, 274, 2, 5881442, 6560000, 87028587071, 84365892413, 0⟩]
private def mask_g8_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403515, 59724630, 22190189, 10436075370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_45 : checkProfileCanon true 45 8 2 ivs_g8_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_45) (mask := mask_g8_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_46_2 : statsWU 254 85 41 = (401625, 59242680, 22083460, 10313178120) := groupStats_254_85_41
private def ivs_g8_2_46 : List AQInterval := [⟨2, 272, 2, 6012513, 6560000, 63046303936, 62278022145, 0⟩]
private def mask_g8_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (401625, 59242680, 22083460, 10313178120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_46 : checkProfileCanon true 46 8 2 ivs_g8_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_46) (mask := mask_g8_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g8_2_6, hpr_g8_2_6⟩
  | 7 => exact ⟨ivs_g8_2_7, hpr_g8_2_7⟩
  | 8 => exact ⟨ivs_g8_2_8, hpr_g8_2_8⟩
  | 9 => exact ⟨ivs_g8_2_9, hpr_g8_2_9⟩
  | 10 => exact ⟨ivs_g8_2_10, hpr_g8_2_10⟩
  | 11 => exact ⟨ivs_g8_2_11, hpr_g8_2_11⟩
  | 12 => exact ⟨ivs_g8_2_12, hpr_g8_2_12⟩
  | 13 => exact ⟨ivs_g8_2_13, hpr_g8_2_13⟩
  | 14 => exact ⟨ivs_g8_2_14, hpr_g8_2_14⟩
  | 15 => exact ⟨ivs_g8_2_15, hpr_g8_2_15⟩
  | 16 => exact ⟨ivs_g8_2_16, hpr_g8_2_16⟩
  | 17 => exact ⟨ivs_g8_2_17, hpr_g8_2_17⟩
  | 18 => exact ⟨ivs_g8_2_18, hpr_g8_2_18⟩
  | 19 => exact ⟨ivs_g8_2_19, hpr_g8_2_19⟩
  | 20 => exact ⟨ivs_g8_2_20, hpr_g8_2_20⟩
  | 21 => exact ⟨ivs_g8_2_21, hpr_g8_2_21⟩
  | 22 => exact ⟨ivs_g8_2_22, hpr_g8_2_22⟩
  | 23 => exact ⟨ivs_g8_2_23, hpr_g8_2_23⟩
  | 24 => exact ⟨ivs_g8_2_24, hpr_g8_2_24⟩
  | 25 => exact ⟨ivs_g8_2_25, hpr_g8_2_25⟩
  | 26 => exact ⟨ivs_g8_2_26, hpr_g8_2_26⟩
  | 27 => exact ⟨ivs_g8_2_27, hpr_g8_2_27⟩
  | 28 => exact ⟨ivs_g8_2_28, hpr_g8_2_28⟩
  | 29 => exact ⟨ivs_g8_2_29, hpr_g8_2_29⟩
  | 30 => exact ⟨ivs_g8_2_30, hpr_g8_2_30⟩
  | 31 => exact ⟨ivs_g8_2_31, hpr_g8_2_31⟩
  | 32 => exact ⟨ivs_g8_2_32, hpr_g8_2_32⟩
  | 33 => exact ⟨ivs_g8_2_33, hpr_g8_2_33⟩
  | 34 => exact ⟨ivs_g8_2_34, hpr_g8_2_34⟩
  | 35 => exact ⟨ivs_g8_2_35, hpr_g8_2_35⟩
  | 36 => exact ⟨ivs_g8_2_36, hpr_g8_2_36⟩
  | 37 => exact ⟨ivs_g8_2_37, hpr_g8_2_37⟩
  | 38 => exact ⟨ivs_g8_2_38, hpr_g8_2_38⟩
  | 39 => exact ⟨ivs_g8_2_39, hpr_g8_2_39⟩
  | 40 => exact ⟨ivs_g8_2_40, hpr_g8_2_40⟩
  | 41 => exact ⟨ivs_g8_2_41, hpr_g8_2_41⟩
  | 42 => exact ⟨ivs_g8_2_42, hpr_g8_2_42⟩
  | 43 => exact ⟨ivs_g8_2_43, hpr_g8_2_43⟩
  | 44 => exact ⟨ivs_g8_2_44, hpr_g8_2_44⟩
  | 45 => exact ⟨ivs_g8_2_45, hpr_g8_2_45⟩
  | 46 => exact ⟨ivs_g8_2_46, hpr_g8_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
