import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g9_4_0 := baseRank_62_28
private abbrev pT_g9_4_0 := tailRank_62_28
private theorem hpT_g9_4_0 : buildWUTables 62 28 = (pB_g9_4_0, pT_g9_4_0) := rank_eq_62_28
private abbrev pB_g9_4_5 := baseRank_79_39
private abbrev pT_g9_4_5 := tailRank_79_39
private theorem hpT_g9_4_5 : buildWUTables 79 39 = (pB_g9_4_5, pT_g9_4_5) := rank_eq_79_39
private abbrev pB_g9_4_13 := baseRank_71_32
private abbrev pT_g9_4_13 := tailRank_71_32
private theorem hpT_g9_4_13 : buildWUTables 71 32 = (pB_g9_4_13, pT_g9_4_13) := rank_eq_71_32
private abbrev pB_g9_4_14 := baseRank_70_32
private abbrev pT_g9_4_14 := tailRank_70_32
private theorem hpT_g9_4_14 : buildWUTables 70 32 = (pB_g9_4_14, pT_g9_4_14) := rank_eq_70_32
private abbrev pB_g9_4_19 := baseRank_75_34
private abbrev pT_g9_4_19 := tailRank_75_34
private theorem hpT_g9_4_19 : buildWUTables 75 34 = (pB_g9_4_19, pT_g9_4_19) := rank_eq_75_34
private abbrev pB_g9_4_20 := baseRank_74_34
private abbrev pT_g9_4_20 := tailRank_74_34
private theorem hpT_g9_4_20 : buildWUTables 74 34 = (pB_g9_4_20, pT_g9_4_20) := rank_eq_74_34
private abbrev pB_g9_4_36 := baseRank_91_43
private abbrev pT_g9_4_36 := tailRank_91_43
private theorem hpT_g9_4_36 : buildWUTables 91 43 = (pB_g9_4_36, pT_g9_4_36) := rank_eq_91_43
private abbrev pB_g9_4_51 := baseRank_84_39
private abbrev pT_g9_4_51 := tailRank_84_39
private theorem hpT_g9_4_51 : buildWUTables 84 39 = (pB_g9_4_51, pT_g9_4_51) := rank_eq_84_39
private abbrev pB_g9_4_58 := baseRank_82_38
private abbrev pT_g9_4_58 := tailRank_82_38
private theorem hpT_g9_4_58 : buildWUTables 82 38 = (pB_g9_4_58, pT_g9_4_58) := rank_eq_82_38
private def pTbl_g9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_4_0, pT_g9_4_0)
  | 5 => (pB_g9_4_5, pT_g9_4_5)
  | 13 => (pB_g9_4_13, pT_g9_4_13)
  | 14 => (pB_g9_4_14, pT_g9_4_14)
  | 19 => (pB_g9_4_19, pT_g9_4_19)
  | 20 => (pB_g9_4_20, pT_g9_4_20)
  | 36 => (pB_g9_4_36, pT_g9_4_36)
  | 51 => (pB_g9_4_51, pT_g9_4_51)
  | 58 => (pB_g9_4_58, pT_g9_4_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_4_5_14 : statsWU 269 70 32 = (302445, 45831786, 13738747, 8369891244) := groupStats_269_70_32
private def ivs_g9_4_5 : List AQInterval := [⟨14, 219, 4, 634772, 1045114, 0, 0, 0⟩, ⟨14, 215, 3, 1045115, 3008062, 70028634585, 68770322407, 0⟩, ⟨14, 218, 2, 3008063, 6950000, 0, 0, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (302445, 45831786, 13738747, 8369891244)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_5 : checkProfileCanon true 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_5_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_6_51 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) := groupStats_294_84_39
private def ivs_g9_4_6 : List AQInterval := [⟨51, 247, 4, 765843, 2031932, 74763281697, 73012336789, 0⟩, ⟨51, 233, 2, 2031933, 4268338, 282801477548, 282051156694, 0⟩, ⟨51, 244, 2, 4268339, 6950000, 0, 0, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (465520, 77922620, 25363020, 15598286740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_6 : checkProfileCanon true 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_6_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_7_51 : statsWU 293 84 39 = (463680, 77381660, 25260520, 15439244500) := groupStats_293_84_39
private def ivs_g9_4_7 : List AQInterval := [⟨51, 251, 4, 896914, 2215440, 51667553164, 50175726000, 0⟩, ⟨51, 236, 2, 2215441, 4606822, 258400631321, 257774677376, 0⟩, ⟨51, 248, 2, 4606823, 6950000, 0, 0, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (463680, 77381660, 25260520, 15439244500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_7 : checkProfileCanon true 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_7_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_8_51 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) := groupStats_292_84_39
private def ivs_g9_4_8 : List AQInterval := [⟨51, 255, 4, 1027985, 2374198, 32512508903, 31151668304, 0⟩, ⟨51, 238, 2, 2374199, 4797633, 241991146238, 241369173119, 0⟩, ⟨51, 250, 2, 4797634, 6950000, 0, 0, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (461840, 76842540, 25158020, 15281282340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_8 : checkProfileCanon true 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_9_51 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) := groupStats_291_84_39
private def ivs_g9_4_9 : List AQInterval := [⟨51, 258, 4, 1159056, 2502313, 11810645865, 10455195706, 0⟩, ⟨51, 239, 2, 2502314, 4864676, 230885125536, 230274634292, 0⟩, ⟨51, 251, 2, 4864677, 6950000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (460000, 76305260, 25055520, 15124396580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_9 : checkProfileCanon true 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_10_14 : statsWU 264 70 32 = (296010, 44113641, 13440482, 7911133659) := groupStats_264_70_32
private def ivs_g9_4_10 : List AQInterval := [⟨14, 226, 3, 1290127, 3277994, 58147739665, 56706924298, 0⟩, ⟨14, 224, 2, 3277995, 6950000, 0, 0, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (296010, 44113641, 13440482, 7911133659)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_10 : checkProfileCanon true 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_10_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_11_14 : statsWU 263 70 32 = (294723, 43773873, 13380829, 7821434907) := groupStats_263_70_32
private def ivs_g9_4_11 : List AQInterval := [⟨14, 230, 3, 1421198, 3527342, 43987879259, 42927940598, 0⟩, ⟨14, 225, 2, 3527343, 6950000, 0, 0, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (294723, 43773873, 13380829, 7821434907)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_11 : checkProfileCanon true 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_11_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_12_14 : statsWU 262 70 32 = (293436, 43435392, 13321176, 7732414404) := groupStats_262_70_32
private def ivs_g9_4_12 : List AQInterval := [⟨14, 233, 3, 1552269, 3703227, 31582025923, 30644792012, 0⟩, ⟨14, 226, 2, 3703228, 6950000, 0, 0, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (293436, 43435392, 13321176, 7732414404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_12 : checkProfileCanon true 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_12_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_13_14 : statsWU 261 70 32 = (292149, 43098198, 13261523, 7644069576) := groupStats_261_70_32
private def ivs_g9_4_13 : List AQInterval := [⟨14, 235, 3, 1683340, 3841477, 18130384774, 17347843980, 0⟩, ⟨14, 227, 2, 3841478, 6950000, 0, 0, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (292149, 43098198, 13261523, 7644069576)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_13 : checkProfileCanon true 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_13_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_14_14 : statsWU 260 70 32 = (290862, 42762291, 13201870, 7556397849) := groupStats_260_70_32
private def ivs_g9_4_14 : List AQInterval := [⟨14, 238, 3, 1814411, 3958123, 10295649947, 9640115817, 0⟩, ⟨14, 227, 2, 3958124, 6950000, 0, 0, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290862, 42762291, 13201870, 7556397849)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_14 : checkProfileCanon true 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_14_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_15_14 : statsWU 259 70 32 = (289575, 42427671, 13142217, 7469396649) := groupStats_259_70_32
private def ivs_g9_4_15 : List AQInterval := [⟨14, 241, 3, 1945482, 4056566, 3317199202, 2758552517, 0⟩, ⟨14, 228, 2, 4056567, 6950000, 0, 0, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (289575, 42427671, 13142217, 7469396649)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_15 : checkProfileCanon true 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_15_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_16_14 : statsWU 258 70 32 = (288288, 42094338, 13082564, 7383063402) := groupStats_258_70_32
private def ivs_g9_4_16 : List AQInterval := [⟨14, 244, 3, 2076553, 4063589, 0, 0, 0⟩, ⟨14, 229, 2, 4063590, 6950000, 0, 0, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (288288, 42094338, 13082564, 7383063402)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_16 : checkProfileCanon true 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_17_14 : statsWU 257 70 32 = (287001, 41762292, 13022911, 7297395534) := groupStats_257_70_32
private def ivs_g9_4_17 : List AQInterval := [⟨14, 239, 3, 2207624, 3415463, 0, 0, 0⟩, ⟨14, 233, 2, 3415464, 6899961, 45614311365, 45173983171, 0⟩, ⟨14, 255, 2, 6899962, 6950000, 0, 0, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 14)
private def pSt_g9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287001, 41762292, 13022911, 7297395534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_17 : checkProfileCanon true 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_17_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_18_5 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_39
private theorem hst_g9_4_18_19 : statsWU 249 75 34 = (312375, 44564765, 15141280, 7572019735) := groupStats_249_75_34
private def ivs_g9_4_18 : List AQInterval := [⟨19, 239, 3, 2338695, 4240138, 853023422, 31651221, 0⟩, ⟨5, 247, 2, 4240139, 6950000, 0, 0, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373100, 56766960, 19139620, 10297058980)
  | 19 => (312375, 44564765, 15141280, 7572019735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_18 : checkProfileCanon true 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_19.symm)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_18_5.symm | inr hi => subst hi; exact hst_g9_4_18_19.symm)
    (by decide +kernel)

private theorem hst_g9_4_19_5 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_39
private def ivs_g9_4_19 : List AQInterval := [⟨5, 254, 3, 2469766, 3789903, 38045701264, 37118357873, 0⟩, ⟨5, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨5, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 5)
private def pSt_g9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_19 : checkProfileCanon true 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_5.symm)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_19_5.symm)
    (by decide +kernel)

private theorem hst_g9_4_20_5 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_39
private def ivs_g9_4_20 : List AQInterval := [⟨5, 257, 3, 2600837, 3964107, 22367421649, 21482370197, 0⟩, ⟨5, 248, 2, 3964108, 6584266, 67594315481, 67019349449, 0⟩, ⟨5, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 5)
private def pSt_g9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_20 : checkProfileCanon true 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_5.symm)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_20_5.symm)
    (by decide +kernel)

private theorem hst_g9_4_21_5 : statsWU 263 79 39 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_39
private def ivs_g9_4_21 : List AQInterval := [⟨5, 259, 3, 2731908, 4103007, 5354991910, 4628573843, 0⟩, ⟨5, 250, 2, 4103008, 6764991, 56066138187, 55498177455, 0⟩, ⟨5, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 5)
private def pSt_g9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_21 : checkProfileCanon true 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_5.symm)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_21_5.symm)
    (by decide +kernel)

private theorem hst_g9_4_22_5 : statsWU 262 79 39 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_39
private def ivs_g9_4_22 : List AQInterval := [⟨5, 262, 3, 2862979, 4143038, 0, 0, 0⟩, ⟨5, 250, 2, 4143039, 6738654, 53681996409, 53109937442, 0⟩, ⟨5, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 5)
private def pSt_g9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_22 : checkProfileCanon true 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_5.symm)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_22_5.symm)
    (by decide +kernel)

private theorem hst_g9_4_23_51 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) := groupStats_277_84_39
private def ivs_g9_4_23 : List AQInterval := [⟨51, 273, 3, 2994050, 4240162, 31392916561, 30322270763, 0⟩, ⟨51, 261, 2, 4240163, 6558415, 106540863975, 105751912021, 0⟩, ⟨51, 270, 2, 6558416, 6950000, 0, 0, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (434240, 68976540, 23620520, 13038957140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_23 : checkProfileCanon true 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_23_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_24_51 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) := groupStats_276_84_39
private def ivs_g9_4_24 : List AQInterval := [⟨51, 277, 3, 3125121, 4417163, 19470715427, 18099119663, 0⟩, ⟨51, 264, 2, 4417164, 6855090, 88176747199, 87384847876, 0⟩, ⟨51, 273, 2, 6855091, 6950000, 0, 0, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432400, 68466860, 23518020, 12897775780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_24 : checkProfileCanon true 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_25_51 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) := groupStats_275_84_39
private def ivs_g9_4_25 : List AQInterval := [⟨51, 279, 3, 3256192, 4551991, 0, 0, 0⟩, ⟨51, 263, 2, 4551992, 6950000, 37451160639, 36875024179, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430560, 67959020, 23415520, 12757611940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_25 : checkProfileCanon true 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_26_51 : statsWU 274 84 39 = (428720, 67453020, 23313020, 12618461940) := groupStats_274_84_39
private def ivs_g9_4_26 : List AQInterval := [⟨51, 283, 3, 3387263, 4563163, 0, 0, 0⟩, ⟨51, 266, 2, 4563164, 6950000, 84207379261, 83409618030, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428720, 67453020, 23313020, 12618461940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_26 : checkProfileCanon true 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_26_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_27_36 : statsWU 278 91 43 = (503426, 81039728, 29637322, 15423401994) := groupStats_278_91_43
private def ivs_g9_4_27 : List AQInterval := [⟨36, 288, 3, 3518334, 4872283, 28512724363, 27273483458, 0⟩, ⟨36, 264, 2, 4872284, 6950000, 0, 0, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 36)
private def pSt_g9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503426, 81039728, 29637322, 15423401994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_27 : checkProfileCanon true 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_27_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_28_36 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) := groupStats_277_91_43
private def ivs_g9_4_28 : List AQInterval := [⟨36, 290, 3, 3649405, 5035853, 2389329249, 1388918412, 0⟩, ⟨36, 265, 2, 5035854, 6950000, 0, 0, 0⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 36)
private def pSt_g9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501270, 80440360, 29507060, 15256777690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_28 : checkProfileCanon true 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_28_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_29_36 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) := groupStats_276_91_43
private def ivs_g9_4_29 : List AQInterval := [⟨36, 294, 3, 3780476, 5108216, 0, 0, 0⟩, ⟨36, 265, 2, 5108217, 6950000, 0, 0, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 36)
private def pSt_g9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499114, 79843148, 29376798, 15091349966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_29 : checkProfileCanon true 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_29_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_30_36 : statsWU 275 91 43 = (496958, 79248092, 29246536, 14927114510) := groupStats_275_91_43
private def ivs_g9_4_30 : List AQInterval := [⟨36, 292, 3, 3911547, 4851966, 0, 0, 0⟩, ⟨36, 267, 2, 4851967, 6950000, 47363555644, 46709622201, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 36)
private def pSt_g9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (496958, 79248092, 29246536, 14927114510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_30 : checkProfileCanon true 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_30_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_31_5 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_39
private theorem hst_g9_4_31_13 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) := groupStats_186_71_32
private theorem hst_g9_4_31_36 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) := groupStats_274_91_43
private def ivs_g9_4_31 : List AQInterval := [⟨36, 293, 3, 4042618, 4287376, 0, 0, 0⟩, ⟨13, 209, 2, 4287377, 6746072, 0, 0, 0⟩, ⟨5, 261, 2, 6746073, 6950000, 0, 0, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 13 => (199980, 22000000, 9096824, 2825004820)
  | 36 => (494802, 78655192, 29116274, 14764067010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_31 : checkProfileCanon true 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_31_13.symm | inr hi => subst hi; exact hst_g9_4_31_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_32_5 : statsWU 252 79 39 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_39
private theorem hst_g9_4_32_13 : statsWU 185 71 32 = (198660, 21754480, 9034828, 2779338100) := groupStats_185_71_32
private def ivs_g9_4_32 : List AQInterval := [⟨13, 208, 2, 4173689, 6500141, 471055781, 208372686, 0⟩, ⟨5, 258, 2, 6500142, 6950000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 13 => (198660, 21754480, 9034828, 2779338100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_32 : checkProfileCanon true 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_13.symm)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_32_5.symm | inr hi => subst hi; exact hst_g9_4_32_13.symm)
    (by decide +kernel)

private theorem hst_g9_4_33_5 : statsWU 251 79 39 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_39
private theorem hst_g9_4_33_20 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) := groupStats_190_74_34
private def ivs_g9_4_33 : List AQInterval := [⟨20, 215, 2, 4304760, 6942609, 1602410195, 1304109935, 0⟩, ⟨5, 263, 2, 6942610, 6950000, 0, 0, 0⟩]
private def mask_g9_4_33 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 20 => (220990, 24908730, 10486630, 3270904560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_33 : checkProfileCanon true 33 9 4 ivs_g9_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_33) (mask := mask_g9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_20.symm)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_33_5.symm | inr hi => subst hi; exact hst_g9_4_33_20.symm)
    (by decide +kernel)

private theorem hst_g9_4_34_20 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) := groupStats_189_74_34
private def ivs_g9_4_34 : List AQInterval := [⟨20, 218, 2, 4435831, 6950000, 0, 0, 0⟩]
private def mask_g9_4_34 (i : Nat) : Bool := (i == 20)
private def pSt_g9_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (219555, 24636080, 10416280, 3219101060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_34 : checkProfileCanon true 34 9 4 ivs_g9_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_34) (mask := mask_g9_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_20.symm)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_34_20.symm)
    (by decide +kernel)

private theorem hst_g9_4_35_5 : statsWU 249 79 39 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_39
private theorem hst_g9_4_35_20 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) := groupStats_188_74_34
private def ivs_g9_4_35 : List AQInterval := [⟨20, 218, 2, 4566902, 6628388, 0, 0, 0⟩, ⟨5, 260, 2, 6628389, 6950000, 0, 0, 0⟩]
private def mask_g9_4_35 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345220, 49573920, 17675920, 8440585540)
  | 20 => (218120, 24364865, 10345930, 3167841425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_35 : checkProfileCanon true 35 9 4 ivs_g9_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_35) (mask := mask_g9_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_20.symm)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_35_5.symm | inr hi => subst hi; exact hst_g9_4_35_20.symm)
    (by decide +kernel)

private theorem hst_g9_4_36_5 : statsWU 248 79 39 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_39
private theorem hst_g9_4_36_20 : statsWU 187 74 34 = (216685, 24095085, 10275580, 3117122785) := groupStats_187_74_34
private def ivs_g9_4_36 : List AQInterval := [⟨20, 219, 2, 4697973, 4965336, 0, 0, 0⟩, ⟨5, 258, 2, 4965337, 6730994, 43224148253, 42537398931, 0⟩, ⟨5, 261, 2, 6730995, 6950000, 0, 0, 0⟩]
private def mask_g9_4_36 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (216685, 24095085, 10275580, 3117122785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_36 : checkProfileCanon true 36 9 4 ivs_g9_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_36) (mask := mask_g9_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_20.symm)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_36_5.symm | inr hi => subst hi; exact hst_g9_4_36_20.symm)
    (by decide +kernel)

private theorem hst_g9_4_37_5 : statsWU 247 79 39 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_39
private theorem hst_g9_4_37_20 : statsWU 186 74 34 = (215250, 23826740, 10205230, 3066942270) := groupStats_186_74_34
private theorem hst_g9_4_37_58 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) := groupStats_237_82_38
private def ivs_g9_4_37 : List AQInterval := [⟨20, 221, 2, 4829044, 4896234, 0, 0, 0⟩, ⟨58, 253, 2, 4896235, 5981945, 60766692118, 59597758385, 0⟩, ⟨5, 258, 2, 5981946, 6950000, 0, 0, 0⟩]
private def mask_g9_4_37 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 20 => (215250, 23826740, 10205230, 3066942270)
  | 58 => (345735, 47798010, 18279430, 7777061370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_37 : checkProfileCanon true 37 9 4 ivs_g9_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_37) (mask := mask_g9_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_37_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_37_20.symm | inr hi => subst hi; exact hst_g9_4_37_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_38_5 : statsWU 246 79 39 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_39
private theorem hst_g9_4_38_58 : statsWU 236 82 38 = (343980, 47382075, 18184010, 7678484775) := groupStats_236_82_38
private def ivs_g9_4_38 : List AQInterval := [⟨58, 255, 2, 4960115, 6115906, 56507345227, 54454425769, 0⟩, ⟨5, 259, 2, 6115907, 6950000, 0, 0, 0⟩]
private def mask_g9_4_38 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 58 => (343980, 47382075, 18184010, 7678484775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_38 : checkProfileCanon true 38 9 4 ivs_g9_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_38) (mask := mask_g9_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_38_5.symm | inr hi => subst hi; exact hst_g9_4_38_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_39_5 : statsWU 245 79 39 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_39
private theorem hst_g9_4_39_58 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) := groupStats_235_82_38
private def ivs_g9_4_39 : List AQInterval := [⟨58, 259, 2, 5091186, 6487341, 40489531610, 39800394908, 0⟩, ⟨5, 260, 2, 6487342, 6950000, 0, 0, 0⟩]
private def mask_g9_4_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (342225, 46967895, 18088590, 7580738295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_39 : checkProfileCanon true 39 9 4 ivs_g9_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_39) (mask := mask_g9_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_39_5.symm | inr hi => subst hi; exact hst_g9_4_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_40_5 : statsWU 244 79 39 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_39
private theorem hst_g9_4_40_58 : statsWU 234 82 38 = (340470, 46555470, 17993170, 7483818420) := groupStats_234_82_38
private def ivs_g9_4_40 : List AQInterval := [⟨58, 262, 2, 5222257, 6732760, 29007839967, 28428274118, 0⟩, ⟨5, 261, 2, 6732761, 6950000, 0, 0, 0⟩]
private def mask_g9_4_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337020, 47548520, 17245420, 7940295340)
  | 58 => (340470, 46555470, 17993170, 7483818420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_40 : checkProfileCanon true 40 9 4 ivs_g9_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_40) (mask := mask_g9_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_40_5.symm | inr hi => subst hi; exact hst_g9_4_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_41_5 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_39
private theorem hst_g9_4_41_58 : statsWU 233 82 38 = (338715, 46144800, 17897750, 7387721640) := groupStats_233_82_38
private def ivs_g9_4_41 : List AQInterval := [⟨58, 265, 2, 5353328, 6933786, 21805423360, 21024056005, 0⟩, ⟨5, 263, 2, 6933787, 6950000, 0, 0, 0⟩]
private def mask_g9_4_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | 58 => (338715, 46144800, 17897750, 7387721640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_41 : checkProfileCanon true 41 9 4 ivs_g9_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_41) (mask := mask_g9_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_41_5.symm | inr hi => subst hi; exact hst_g9_4_41_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_42_5 : statsWU 242 79 39 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_39
private def ivs_g9_4_42 : List AQInterval := [⟨5, 263, 2, 5484399, 6950000, 8371238900, 7924101262, 0⟩]
private def mask_g9_4_42 (i : Nat) : Bool := (i == 5)
private def pSt_g9_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_42 : checkProfileCanon true 42 9 4 ivs_g9_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_42) (mask := mask_g9_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_5.symm)
    (by intro i hi; unfold mask_g9_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_42_5.symm)
    (by decide +kernel)

private theorem hst_g9_4_43_36 : statsWU 262 91 43 = (468930, 71708560, 27553130, 12898588010) := groupStats_262_91_43
private def ivs_g9_4_43 : List AQInterval := [⟨36, 278, 2, 5615470, 6950000, 86880294778, 85106160098, 0⟩]
private def mask_g9_4_43 (i : Nat) : Bool := (i == 36)
private def pSt_g9_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (468930, 71708560, 27553130, 12898588010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_43 : checkProfileCanon true 43 9 4 ivs_g9_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_43) (mask := mask_g9_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_43_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_44_51 : statsWU 256 84 39 = (395600, 58659660, 21468020, 10282933380) := groupStats_256_84_39
private def ivs_g9_4_44 : List AQInterval := [⟨51, 277, 2, 5746541, 6950000, 38555409964, 37658753246, 0⟩]
private def mask_g9_4_44 (i : Nat) : Bool := (i == 51)
private def pSt_g9_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (395600, 58659660, 21468020, 10282933380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_44 : checkProfileCanon true 44 9 4 ivs_g9_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_44) (mask := mask_g9_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_44_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_45_0 : statsWU 146 62 28 = (117740, 10332700, 4652760, 1048860400) := groupStats_146_62_28
private def ivs_g9_4_45 : List AQInterval := [⟨0, 165, 1, 5877612, 6950000, 19285901537, 19172869041, 0⟩]
private def mask_g9_4_45 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117740, 10332700, 4652760, 1048860400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_45 : checkProfileCanon true 45 9 4 ivs_g9_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_45) (mask := mask_g9_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_45_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_46_0 : statsWU 145 62 28 = (116725, 10184510, 4611145, 1027224660) := groupStats_145_62_28
private def ivs_g9_4_46 : List AQInterval := [⟨0, 163, 1, 6008683, 6950000, 15461664433, 15392002370, 0⟩]
private def mask_g9_4_46 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116725, 10184510, 4611145, 1027224660)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_46 : checkProfileCanon true 46 9 4 ivs_g9_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_46) (mask := mask_g9_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_46_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_47_0 : statsWU 144 62 28 = (115710, 10037335, 4569530, 1005884285) := groupStats_144_62_28
private def ivs_g9_4_47 : List AQInterval := [⟨0, 163, 1, 6139754, 6950000, 4587455165, 4542497895, 0⟩]
private def mask_g9_4_47 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (115710, 10037335, 4569530, 1005884285)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_47 : checkProfileCanon true 47 9 4 ivs_g9_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_47) (mask := mask_g9_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_47_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_48_0 : statsWU 143 62 28 = (114695, 9891175, 4527915, 984837245) := groupStats_143_62_28
private def ivs_g9_4_48 : List AQInterval := [⟨0, 163, 1, 6270825, 6950000, 0, 0, 0⟩]
private def mask_g9_4_48 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114695, 9891175, 4527915, 984837245)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_48 : checkProfileCanon true 48 9 4 ivs_g9_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_48) (mask := mask_g9_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_48_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_49_0 : statsWU 142 62 28 = (113680, 9746030, 4486300, 964081510) := groupStats_142_62_28
private def ivs_g9_4_49 : List AQInterval := [⟨0, 162, 1, 6401896, 6950000, 0, 0, 0⟩]
private def mask_g9_4_49 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113680, 9746030, 4486300, 964081510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_49 : checkProfileCanon true 49 9 4 ivs_g9_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_49) (mask := mask_g9_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_49_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_50_0 : statsWU 141 62 28 = (112665, 9601900, 4444685, 943615050) := groupStats_141_62_28
private def ivs_g9_4_50 : List AQInterval := [⟨0, 163, 1, 6532967, 6950000, 0, 0, 0⟩]
private def mask_g9_4_50 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112665, 9601900, 4444685, 943615050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_50 : checkProfileCanon true 50 9 4 ivs_g9_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_50) (mask := mask_g9_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_50_0.symm)
    (by decide +kernel)

theorem groupHi_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g9_4_5, hpr_g9_4_5⟩
  | 6 => exact ⟨ivs_g9_4_6, hpr_g9_4_6⟩
  | 7 => exact ⟨ivs_g9_4_7, hpr_g9_4_7⟩
  | 8 => exact ⟨ivs_g9_4_8, hpr_g9_4_8⟩
  | 9 => exact ⟨ivs_g9_4_9, hpr_g9_4_9⟩
  | 10 => exact ⟨ivs_g9_4_10, hpr_g9_4_10⟩
  | 11 => exact ⟨ivs_g9_4_11, hpr_g9_4_11⟩
  | 12 => exact ⟨ivs_g9_4_12, hpr_g9_4_12⟩
  | 13 => exact ⟨ivs_g9_4_13, hpr_g9_4_13⟩
  | 14 => exact ⟨ivs_g9_4_14, hpr_g9_4_14⟩
  | 15 => exact ⟨ivs_g9_4_15, hpr_g9_4_15⟩
  | 16 => exact ⟨ivs_g9_4_16, hpr_g9_4_16⟩
  | 17 => exact ⟨ivs_g9_4_17, hpr_g9_4_17⟩
  | 18 => exact ⟨ivs_g9_4_18, hpr_g9_4_18⟩
  | 19 => exact ⟨ivs_g9_4_19, hpr_g9_4_19⟩
  | 20 => exact ⟨ivs_g9_4_20, hpr_g9_4_20⟩
  | 21 => exact ⟨ivs_g9_4_21, hpr_g9_4_21⟩
  | 22 => exact ⟨ivs_g9_4_22, hpr_g9_4_22⟩
  | 23 => exact ⟨ivs_g9_4_23, hpr_g9_4_23⟩
  | 24 => exact ⟨ivs_g9_4_24, hpr_g9_4_24⟩
  | 25 => exact ⟨ivs_g9_4_25, hpr_g9_4_25⟩
  | 26 => exact ⟨ivs_g9_4_26, hpr_g9_4_26⟩
  | 27 => exact ⟨ivs_g9_4_27, hpr_g9_4_27⟩
  | 28 => exact ⟨ivs_g9_4_28, hpr_g9_4_28⟩
  | 29 => exact ⟨ivs_g9_4_29, hpr_g9_4_29⟩
  | 30 => exact ⟨ivs_g9_4_30, hpr_g9_4_30⟩
  | 31 => exact ⟨ivs_g9_4_31, hpr_g9_4_31⟩
  | 32 => exact ⟨ivs_g9_4_32, hpr_g9_4_32⟩
  | 33 => exact ⟨ivs_g9_4_33, hpr_g9_4_33⟩
  | 34 => exact ⟨ivs_g9_4_34, hpr_g9_4_34⟩
  | 35 => exact ⟨ivs_g9_4_35, hpr_g9_4_35⟩
  | 36 => exact ⟨ivs_g9_4_36, hpr_g9_4_36⟩
  | 37 => exact ⟨ivs_g9_4_37, hpr_g9_4_37⟩
  | 38 => exact ⟨ivs_g9_4_38, hpr_g9_4_38⟩
  | 39 => exact ⟨ivs_g9_4_39, hpr_g9_4_39⟩
  | 40 => exact ⟨ivs_g9_4_40, hpr_g9_4_40⟩
  | 41 => exact ⟨ivs_g9_4_41, hpr_g9_4_41⟩
  | 42 => exact ⟨ivs_g9_4_42, hpr_g9_4_42⟩
  | 43 => exact ⟨ivs_g9_4_43, hpr_g9_4_43⟩
  | 44 => exact ⟨ivs_g9_4_44, hpr_g9_4_44⟩
  | 45 => exact ⟨ivs_g9_4_45, hpr_g9_4_45⟩
  | 46 => exact ⟨ivs_g9_4_46, hpr_g9_4_46⟩
  | 47 => exact ⟨ivs_g9_4_47, hpr_g9_4_47⟩
  | 48 => exact ⟨ivs_g9_4_48, hpr_g9_4_48⟩
  | 49 => exact ⟨ivs_g9_4_49, hpr_g9_4_49⟩
  | 50 => exact ⟨ivs_g9_4_50, hpr_g9_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
