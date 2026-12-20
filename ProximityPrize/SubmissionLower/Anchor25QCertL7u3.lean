import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g7_3_0 := baseRank_64_29
private abbrev pT_g7_3_0 := tailRank_64_29
private theorem hpT_g7_3_0 : buildWUTables 64 29 = (pB_g7_3_0, pT_g7_3_0) := rank_eq_64_29
private abbrev pB_g7_3_1 := baseRank_66_33
private abbrev pT_g7_3_1 := tailRank_66_33
private theorem hpT_g7_3_1 : buildWUTables 66 33 = (pB_g7_3_1, pT_g7_3_1) := rank_eq_66_33
private abbrev pB_g7_3_5 := baseRank_81_40
private abbrev pT_g7_3_5 := tailRank_81_40
private theorem hpT_g7_3_5 : buildWUTables 81 40 = (pB_g7_3_5, pT_g7_3_5) := rank_eq_81_40
private abbrev pB_g7_3_6 := baseRank_70_35
private abbrev pT_g7_3_6 := tailRank_70_35
private theorem hpT_g7_3_6 : buildWUTables 70 35 = (pB_g7_3_6, pT_g7_3_6) := rank_eq_70_35
private abbrev pB_g7_3_7 := baseRank_61_28
private abbrev pT_g7_3_7 := tailRank_61_28
private theorem hpT_g7_3_7 : buildWUTables 61 28 = (pB_g7_3_7, pT_g7_3_7) := rank_eq_61_28
private abbrev pB_g7_3_11 := baseRank_111_54
private abbrev pT_g7_3_11 := tailRank_111_54
private theorem hpT_g7_3_11 : buildWUTables 111 54 = (pB_g7_3_11, pT_g7_3_11) := rank_eq_111_54
private abbrev pB_g7_3_12 := baseRank_111_54
private abbrev pT_g7_3_12 := tailRank_111_54
private theorem hpT_g7_3_12 : buildWUTables 111 54 = (pB_g7_3_12, pT_g7_3_12) := rank_eq_111_54
private abbrev pB_g7_3_13 := baseRank_73_33
private abbrev pT_g7_3_13 := tailRank_73_33
private theorem hpT_g7_3_13 : buildWUTables 73 33 = (pB_g7_3_13, pT_g7_3_13) := rank_eq_73_33
private abbrev pB_g7_3_14 := baseRank_72_33
private abbrev pT_g7_3_14 := tailRank_72_33
private theorem hpT_g7_3_14 : buildWUTables 72 33 = (pB_g7_3_14, pT_g7_3_14) := rank_eq_72_33
private abbrev pB_g7_3_15 := baseRank_58_26
private abbrev pT_g7_3_15 := tailRank_58_26
private theorem hpT_g7_3_15 : buildWUTables 58 26 = (pB_g7_3_15, pT_g7_3_15) := rank_eq_58_26
private abbrev pB_g7_3_16 := baseRank_53_24
private abbrev pT_g7_3_16 := tailRank_53_24
private theorem hpT_g7_3_16 : buildWUTables 53 24 = (pB_g7_3_16, pT_g7_3_16) := rank_eq_53_24
private abbrev pB_g7_3_17 := baseRank_62_28
private abbrev pT_g7_3_17 := tailRank_62_28
private theorem hpT_g7_3_17 : buildWUTables 62 28 = (pB_g7_3_17, pT_g7_3_17) := rank_eq_62_28
private abbrev pB_g7_3_18 := baseRank_59_27
private abbrev pT_g7_3_18 := tailRank_59_27
private theorem hpT_g7_3_18 : buildWUTables 59 27 = (pB_g7_3_18, pT_g7_3_18) := rank_eq_59_27
private abbrev pB_g7_3_19 := baseRank_77_35
private abbrev pT_g7_3_19 := tailRank_77_35
private theorem hpT_g7_3_19 : buildWUTables 77 35 = (pB_g7_3_19, pT_g7_3_19) := rank_eq_77_35
private abbrev pB_g7_3_20 := baseRank_76_35
private abbrev pT_g7_3_20 := tailRank_76_35
private theorem hpT_g7_3_20 : buildWUTables 76 35 = (pB_g7_3_20, pT_g7_3_20) := rank_eq_76_35
private abbrev pB_g7_3_36 := baseRank_93_44
private abbrev pT_g7_3_36 := tailRank_93_44
private theorem hpT_g7_3_36 : buildWUTables 93 44 = (pB_g7_3_36, pT_g7_3_36) := rank_eq_93_44
private abbrev pB_g7_3_40 := baseRank_67_31
private abbrev pT_g7_3_40 := tailRank_67_31
private theorem hpT_g7_3_40 : buildWUTables 67 31 = (pB_g7_3_40, pT_g7_3_40) := rank_eq_67_31
private abbrev pB_g7_3_51 := baseRank_86_40
private abbrev pT_g7_3_51 := tailRank_86_40
private theorem hpT_g7_3_51 : buildWUTables 86 40 = (pB_g7_3_51, pT_g7_3_51) := rank_eq_86_40
private abbrev pB_g7_3_54 := baseRank_84_40
private abbrev pT_g7_3_54 := tailRank_84_40
private theorem hpT_g7_3_54 : buildWUTables 84 40 = (pB_g7_3_54, pT_g7_3_54) := rank_eq_84_40
private abbrev pB_g7_3_55 := baseRank_64_28
private abbrev pT_g7_3_55 := tailRank_64_28
private theorem hpT_g7_3_55 : buildWUTables 64 28 = (pB_g7_3_55, pT_g7_3_55) := rank_eq_64_28
private abbrev pB_g7_3_58 := baseRank_84_39
private abbrev pT_g7_3_58 := tailRank_84_39
private theorem hpT_g7_3_58 : buildWUTables 84 39 = (pB_g7_3_58, pT_g7_3_58) := rank_eq_84_39
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 1 => (pB_g7_3_1, pT_g7_3_1)
  | 5 => (pB_g7_3_5, pT_g7_3_5)
  | 6 => (pB_g7_3_6, pT_g7_3_6)
  | 7 => (pB_g7_3_7, pT_g7_3_7)
  | 11 => (pB_g7_3_11, pT_g7_3_11)
  | 12 => (pB_g7_3_12, pT_g7_3_12)
  | 13 => (pB_g7_3_13, pT_g7_3_13)
  | 14 => (pB_g7_3_14, pT_g7_3_14)
  | 15 => (pB_g7_3_15, pT_g7_3_15)
  | 16 => (pB_g7_3_16, pT_g7_3_16)
  | 17 => (pB_g7_3_17, pT_g7_3_17)
  | 18 => (pB_g7_3_18, pT_g7_3_18)
  | 19 => (pB_g7_3_19, pT_g7_3_19)
  | 20 => (pB_g7_3_20, pT_g7_3_20)
  | 36 => (pB_g7_3_36, pT_g7_3_36)
  | 40 => (pB_g7_3_40, pT_g7_3_40)
  | 51 => (pB_g7_3_51, pT_g7_3_51)
  | 54 => (pB_g7_3_54, pT_g7_3_54)
  | 55 => (pB_g7_3_55, pT_g7_3_55)
  | 58 => (pB_g7_3_58, pT_g7_3_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_14 : statsWU 270 72 33 = (319600, 48742740, 14928805, 8941235340) := groupStats_270_72_33
private def ivs_g7_3_4 : List AQInterval := [⟨14, 232, 5, 513877, 1128348, 0, 0, 0⟩, ⟨14, 228, 4, 1128349, 1458080, 54800413875, 53061770488, 0⟩, ⟨14, 237, 4, 1458081, 1873700, 24049557665, 23026582038, 0⟩, ⟨14, 222, 2, 1873701, 3318057, 218195298529, 217787485558, 0⟩, ⟨14, 229, 2, 3318058, 6000000, 0, 0, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (319600, 48742740, 14928805, 8941235340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_4 : checkProfileCanon false 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_4_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_5_14 : statsWU 269 72 33 = (318240, 48375540, 14863950, 8842091340) := groupStats_269_72_33
private def ivs_g7_3_5 : List AQInterval := [⟨14, 231, 5, 644948, 1113201, 0, 0, 0⟩, ⟨14, 227, 4, 1113202, 1408006, 52695443327, 51069234522, 0⟩, ⟨14, 235, 4, 1408007, 1801407, 17682154189, 16728840746, 0⟩, ⟨14, 245, 4, 1801408, 2190942, 0, 0, 0⟩, ⟨14, 231, 2, 2190943, 6000000, 0, 0, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (318240, 48375540, 14863950, 8842091340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_5 : checkProfileCanon false 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_5_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_6_14 : statsWU 268 72 33 = (316880, 48009700, 14799095, 8743680380) := groupStats_268_72_33
private def ivs_g7_3_6 : List AQInterval := [⟨14, 231, 5, 776019, 1095585, 0, 0, 0⟩, ⟨14, 226, 4, 1095586, 1346472, 54641244847, 53118217033, 0⟩, ⟨14, 234, 4, 1346473, 1710112, 39867949348, 38146201243, 0⟩, ⟨14, 242, 4, 1710113, 2083848, 0, 0, 0⟩, ⟨14, 236, 3, 2083849, 2512740, 97845315813, 96788551363, 0⟩, ⟨14, 232, 2, 2512741, 6000000, 0, 0, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 14)
private def pSt_g7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (316880, 48009700, 14799095, 8743680380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_6 : checkProfileCanon false 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_14.symm)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_6_14.symm)
    (by decide +kernel)

private theorem hst_g7_3_7_5 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_40
private theorem hst_g7_3_7_36 : statsWU 298 93 44 = (568125, 97435500, 34235550, 19835706000) := groupStats_298_93_44
private theorem hst_g7_3_7_51 : statsWU 293 86 40 = (483677, 80945562, 26965823, 16164069108) := groupStats_293_86_40
private def ivs_g7_3_7 : List AQInterval := [⟨5, 245, 5, 907090, 1406397, 17291476259, 15696760109, 0⟩, ⟨51, 263, 5, 1406398, 1687973, 0, 0, 0⟩, ⟨36, 273, 5, 1687974, 1902838, 8746414392, 7050156123, 0⟩, ⟨5, 253, 4, 1902839, 2169254, 55451284672, 52837520089, 0⟩, ⟨5, 260, 4, 2169255, 2508001, 15396333384, 14419704255, 0⟩, ⟨5, 238, 2, 2508002, 6000000, 0, 0, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (408975, 64677746, 21522417, 12209407630)
  | 36 => (568125, 97435500, 34235550, 19835706000)
  | 51 => (483677, 80945562, 26965823, 16164069108)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_7 : checkProfileCanon false 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_7_36.symm | inr hi => subst hi; exact hst_g7_3_7_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_8_5 : statsWU 276 81 40 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_40
private theorem hst_g7_3_8_36 : statsWU 297 93 44 = (565875, 96765000, 34096605, 19635897000) := groupStats_297_93_44
private theorem hst_g7_3_8_51 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) := groupStats_292_86_40
private def ivs_g7_3_8 : List AQInterval := [⟨5, 250, 5, 1038161, 1520885, 5168276043, 3988169283, 0⟩, ⟨51, 267, 5, 1520886, 1784945, 7218700650, 5774337683, 0⟩, ⟨36, 276, 5, 1784946, 2004193, 0, 0, 0⟩, ⟨5, 255, 4, 2004194, 2298121, 21952259251, 20604334963, 0⟩, ⟨5, 263, 4, 2298122, 2634070, 0, 0, 0⟩, ⟨5, 222, 1, 2634071, 6000000, 441531738563, 441144856965, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 64200752, 21429716, 12077280292)
  | 36 => (565875, 96765000, 34096605, 19635897000)
  | 51 => (481750, 80380951, 26855902, 15998638085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_8 : checkProfileCanon false 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_8_36.symm | inr hi => subst hi; exact hst_g7_3_8_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_9_1 : statsWU 260 66 33 = (263568, 38501447, 11331826, 6791284695) := groupStats_260_66_33
private theorem hst_g7_3_9_5 : statsWU 275 81 40 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_40
private theorem hst_g7_3_9_7 : statsWU 208 61 28 = (176001, 20906158, 6943412, 2965216534) := groupStats_208_61_28
private theorem hst_g7_3_9_14 : statsWU 265 72 33 = (312800, 46920340, 14604530, 8452818540) := groupStats_265_72_33
private theorem hst_g7_3_9_17 : statsWU 230 62 28 = (203000, 26404210, 8148420, 4128465810) := groupStats_230_62_28
private def ivs_g7_3_9 : List AQInterval := [⟨1, 234, 4, 1169232, 1750996, 2212026045, 1601200846, 0⟩, ⟨14, 243, 4, 1750997, 2092059, 0, 0, 0⟩, ⟨7, 196, 3, 2092060, 2463140, 3488847587, 3163962163, 0⟩, ⟨17, 219, 3, 2463141, 2879406, 0, 0, 0⟩, ⟨5, 241, 2, 2879407, 6000000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 7) || ((i == 14) || ((i == 17)))))
private def pSt_g7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (263568, 38501447, 11331826, 6791284695)
  | 5 => (405531, 63725480, 21337015, 11946105220)
  | 7 => (176001, 20906158, 6943412, 2965216534)
  | 14 => (312800, 46920340, 14604530, 8452818540)
  | 17 => (203000, 26404210, 8148420, 4128465810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_9 : checkProfileCanon false 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_14.symm | inr hi => subst hi; exact hpT_g7_3_17.symm)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_9_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_9_14.symm | inr hi => subst hi; exact hst_g7_3_9_17.symm)
    (by decide +kernel)

private theorem hst_g7_3_10_5 : statsWU 274 81 40 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_40
private theorem hst_g7_3_10_6 : statsWU 259 70 35 = (291600, 42725340, 13281030, 7521697260) := groupStats_259_70_35
private theorem hst_g7_3_10_7 : statsWU 207 61 28 = (175015, 20701070, 6903595, 2922558230) := groupStats_207_61_28
private theorem hst_g7_3_10_15 : statsWU 213 58 26 = (164835, 19877616, 6182172, 2879615772) := groupStats_213_58_26
private theorem hst_g7_3_10_20 : statsWU 213 76 35 = (266112, 33204402, 13016388, 4863783078) := groupStats_213_76_35
private theorem hst_g7_3_10_40 : statsWU 245 67 31 = (251600, 34917344, 10933088, 5817635504) := groupStats_245_67_31
private def ivs_g7_3_10 : List AQInterval := [⟨6, 235, 4, 1300303, 1847587, 15544504936, 14842966546, 0⟩, ⟨15, 196, 3, 1847588, 2153630, 13252299304, 12806369358, 0⟩, ⟨7, 197, 3, 2153631, 2499017, 2347554940, 2022834036, 0⟩, ⟨40, 230, 3, 2499018, 2877380, 26805705058, 26073213922, 0⟩, ⟨20, 196, 2, 2877381, 3734980, 133938409277, 133623875771, 0⟩, ⟨5, 243, 2, 3734981, 6000000, 0, 0, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 15) || ((i == 20) || ((i == 40))))))
private def pSt_g7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403809, 63251930, 21244314, 11815878970)
  | 6 => (291600, 42725340, 13281030, 7521697260)
  | 7 => (175015, 20701070, 6903595, 2922558230)
  | 15 => (164835, 19877616, 6182172, 2879615772)
  | 20 => (266112, 33204402, 13016388, 4863783078)
  | 40 => (251600, 34917344, 10933088, 5817635504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_10 : checkProfileCanon false 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_20.symm | inr hi => subst hi; exact hpT_g7_3_40.symm)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_10_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_10_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_10_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_10_20.symm | inr hi => subst hi; exact hst_g7_3_10_40.symm)
    (by decide +kernel)

private theorem hst_g7_3_11_5 : statsWU 273 81 40 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_40
private theorem hst_g7_3_11_6 : statsWU 258 70 35 = (290304, 42389676, 13220760, 7434760284) := groupStats_258_70_35
private theorem hst_g7_3_11_15 : statsWU 212 58 26 = (163944, 19687833, 6148026, 2839191993) := groupStats_212_58_26
private theorem hst_g7_3_11_17 : statsWU 228 62 28 = (200970, 25938325, 8065190, 4021544695) := groupStats_228_62_28
private theorem hst_g7_3_11_18 : statsWU 180 59 27 = (139986, 14591500, 5321750, 1799564998) := groupStats_180_59_27
private theorem hst_g7_3_11_40 : statsWU 244 67 31 = (250416, 34627264, 10880528, 5746565904) := groupStats_244_67_31
private def ivs_g7_3_11 : List AQInterval := [⟨6, 238, 4, 1431374, 1955961, 4131875570, 3267860562, 0⟩, ⟨15, 197, 3, 1955962, 2242785, 0, 0, 0⟩, ⟨17, 214, 3, 2242786, 2591648, 8376360831, 7906537443, 0⟩, ⟨40, 231, 3, 2591649, 2959664, 12275979499, 11727314474, 0⟩, ⟨18, 174, 2, 2959665, 3615335, 27372429884, 27196406399, 0⟩, ⟨5, 244, 2, 3615336, 6000000, 0, 0, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 15) || ((i == 17) || ((i == 18) || ((i == 40))))))
private def pSt_g7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (402087, 62780102, 21151613, 11686598098)
  | 6 => (290304, 42389676, 13220760, 7434760284)
  | 15 => (163944, 19687833, 6148026, 2839191993)
  | 17 => (200970, 25938325, 8065190, 4021544695)
  | 18 => (139986, 14591500, 5321750, 1799564998)
  | 40 => (250416, 34627264, 10880528, 5746565904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_11 : checkProfileCanon false 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_18.symm | inr hi => subst hi; exact hpT_g7_3_40.symm)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_11_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_11_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_11_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_11_18.symm | inr hi => subst hi; exact hst_g7_3_11_40.symm)
    (by decide +kernel)

private theorem hst_g7_3_12_5 : statsWU 272 81 40 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_40
private theorem hst_g7_3_12_13 : statsWU 205 73 33 = (236283, 28366506, 11084289, 3998969194) := groupStats_205_73_33
private theorem hst_g7_3_12_14 : statsWU 262 72 33 = (308720, 45843220, 14409965, 8168456140) := groupStats_262_72_33
private theorem hst_g7_3_12_15 : statsWU 211 58 26 = (163053, 19498941, 6113880, 2799146889) := groupStats_211_58_26
private theorem hst_g7_3_12_17 : statsWU 227 62 28 = (199955, 25706905, 8023575, 3968780935) := groupStats_227_62_28
private theorem hst_g7_3_12_18 : statsWU 179 59 27 = (139062, 14425180, 5285672, 1769627398) := groupStats_179_59_27
private def ivs_g7_3_12 : List AQInterval := [⟨14, 244, 4, 1562445, 2050498, 12438929764, 11699639465, 0⟩, ⟨15, 199, 3, 2050499, 2321709, 0, 0, 0⟩, ⟨17, 215, 3, 2321710, 2640062, 2835395000, 2468653910, 0⟩, ⟨13, 205, 3, 2640063, 3011869, 8874019875, 8460648924, 0⟩, ⟨18, 174, 2, 3011870, 3563404, 27309389270, 27089093193, 0⟩, ⟨5, 245, 2, 3563405, 6000000, 0, 0, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 14) || ((i == 15) || ((i == 17) || ((i == 18))))))
private def pSt_g7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (400365, 62309996, 21058912, 11558259160)
  | 13 => (236283, 28366506, 11084289, 3998969194)
  | 14 => (308720, 45843220, 14409965, 8168456140)
  | 15 => (163053, 19498941, 6113880, 2799146889)
  | 17 => (199955, 25706905, 8023575, 3968780935)
  | 18 => (139062, 14425180, 5285672, 1769627398)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_12 : checkProfileCanon false 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_15.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_17.symm | inr hi => subst hi; exact hpT_g7_3_18.symm)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_12_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_12_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_12_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_12_17.symm | inr hi => subst hi; exact hst_g7_3_12_18.symm)
    (by decide +kernel)

private theorem hst_g7_3_13_5 : statsWU 271 81 40 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_40
private theorem hst_g7_3_13_13 : statsWU 204 73 33 = (234889, 28080736, 11016952, 3940386344) := groupStats_204_73_33
private theorem hst_g7_3_13_14 : statsWU 261 72 33 = (307360, 45486900, 14345110, 8075100300) := groupStats_261_72_33
private theorem hst_g7_3_13_16 : statsWU 178 53 24 = (114375, 11647250, 3911750, 1414974500) := groupStats_178_53_24
private theorem hst_g7_3_13_17 : statsWU 226 62 28 = (198940, 25476500, 7981960, 3916479000) := groupStats_226_62_28
private def ivs_g7_3_13 : List AQInterval := [⟨14, 247, 4, 1693516, 2156681, 0, 0, 0⟩, ⟨5, 258, 4, 2156682, 2402692, 5535255737, 4565553174, 0⟩, ⟨17, 217, 3, 2402693, 2687374, 10276766076, 9915330204, 0⟩, ⟨13, 206, 3, 2687375, 3047842, 10155348427, 9743222710, 0⟩, ⟨16, 175, 2, 3047843, 3545842, 15024144939, 14780781054, 0⟩, ⟨5, 247, 2, 3545843, 6000000, 0, 0, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 14) || ((i == 16) || ((i == 17)))))
private def pSt_g7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (398643, 61841612, 20966211, 11430858712)
  | 13 => (234889, 28080736, 11016952, 3940386344)
  | 14 => (307360, 45486900, 14345110, 8075100300)
  | 16 => (114375, 11647250, 3911750, 1414974500)
  | 17 => (198940, 25476500, 7981960, 3916479000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_13 : checkProfileCanon false 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_16.symm | inr hi => subst hi; exact hpT_g7_3_17.symm)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_13_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_13_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_13_16.symm | inr hi => subst hi; exact hst_g7_3_13_17.symm)
    (by decide +kernel)

private theorem hst_g7_3_14_5 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_40
private theorem hst_g7_3_14_13 : statsWU 203 73 33 = (233495, 27796360, 10949615, 3882373640) := groupStats_203_73_33
private theorem hst_g7_3_14_19 : statsWU 253 77 35 = (333594, 48418602, 16601382, 8362139136) := groupStats_253_77_35
private theorem hst_g7_3_14_20 : statsWU 209 76 35 = (260064, 31925250, 12711804, 4593234870) := groupStats_209_76_35
private theorem hst_g7_3_14_51 : statsWU 286 86 40 = (470188, 77033752, 26196376, 15029590252) := groupStats_286_86_40
private def ivs_g7_3_14 : List AQInterval := [⟨19, 242, 4, 1824587, 2164761, 18668409951, 17525968543, 0⟩, ⟨5, 259, 4, 2164762, 2422263, 17809460187, 16833902474, 0⟩, ⟨51, 276, 4, 2422264, 2678000, 32860611726, 30931134777, 0⟩, ⟨13, 205, 3, 2678001, 2985036, 6691600434, 6283428170, 0⟩, ⟨20, 216, 3, 2985037, 3432704, 0, 0, 0⟩, ⟨20, 203, 2, 3432705, 4304601, 98641532289, 98213740163, 0⟩, ⟨5, 248, 2, 4304602, 6000000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 20) || ((i == 51)))))
private def pSt_g7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396921, 61374950, 20873510, 11304393310)
  | 13 => (233495, 27796360, 10949615, 3882373640)
  | 19 => (333594, 48418602, 16601382, 8362139136)
  | 20 => (260064, 31925250, 12711804, 4593234870)
  | 51 => (470188, 77033752, 26196376, 15029590252)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_14 : checkProfileCanon false 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_20.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_14_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_14_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_14_20.symm | inr hi => subst hi; exact hst_g7_3_14_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_15_0 : statsWU 176 64 29 = (156600, 16187670, 6432665, 1961928810) := groupStats_176_64_29
private theorem hst_g7_3_15_5 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private theorem hst_g7_3_15_18 : statsWU 176 59 27 = (136290, 13931764, 5177438, 1681797502) := groupStats_176_59_27
private theorem hst_g7_3_15_19 : statsWU 252 77 35 = (332046, 48026958, 16522464, 8263053204) := groupStats_252_77_35
private theorem hst_g7_3_15_20 : statsWU 208 76 35 = (258552, 31609242, 12635658, 4527189198) := groupStats_208_76_35
private theorem hst_g7_3_15_51 : statsWU 285 86 40 = (468261, 76482630, 26086455, 14871969360) := groupStats_285_86_40
private def ivs_g7_3_15 : List AQInterval := [⟨19, 246, 4, 1955658, 2304546, 4663390899, 3844742370, 0⟩, ⟨5, 262, 4, 2304547, 2550275, 0, 0, 0⟩, ⟨51, 279, 4, 2550276, 2820983, 8647339946, 7493393380, 0⟩, ⟨20, 212, 3, 2820984, 3185749, 5346044660, 4894327380, 0⟩, ⟨18, 176, 2, 3185750, 3717373, 20669873732, 20407494373, 0⟩, ⟨0, 161, 1, 3717374, 5857994, 112183901904, 112077405664, 0⟩, ⟨5, 251, 2, 5857995, 6000000, 0, 0, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 18) || ((i == 19) || ((i == 20) || ((i == 51))))))
private def pSt_g7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156600, 16187670, 6432665, 1961928810)
  | 5 => (395199, 60910010, 20780809, 11178859510)
  | 18 => (136290, 13931764, 5177438, 1681797502)
  | 19 => (332046, 48026958, 16522464, 8263053204)
  | 20 => (258552, 31609242, 12635658, 4527189198)
  | 51 => (468261, 76482630, 26086455, 14871969360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_15 : checkProfileCanon false 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_20.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_15_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_15_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_15_20.symm | inr hi => subst hi; exact hst_g7_3_15_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_16_0 : statsWU 175 64 29 = (155520, 15997590, 6386940, 1928474730) := groupStats_175_64_29
private theorem hst_g7_3_16_5 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private theorem hst_g7_3_16_20 : statsWU 207 76 35 = (257040, 31294746, 12559512, 4461774030) := groupStats_207_76_35
private theorem hst_g7_3_16_51 : statsWU 284 86 40 = (466334, 75933435, 25976534, 14715448785) := groupStats_284_86_40
private def ivs_g7_3_16 : List AQInterval := [⟨5, 260, 4, 2086729, 2424748, 22972019314, 21102517439, 0⟩, ⟨51, 276, 4, 2424749, 2645797, 43370485455, 41414249053, 0⟩, ⟨51, 281, 4, 2645798, 2902444, 0, 0, 0⟩, ⟨20, 214, 3, 2902445, 3283201, 5286651212, 4838988582, 0⟩, ⟨0, 177, 2, 3283202, 3863410, 25268269348, 24874396725, 0⟩, ⟨0, 162, 1, 3863411, 5964479, 109322156672, 109213936834, 0⟩, ⟨5, 252, 2, 5964480, 6000000, 0, 0, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 51))))
private def pSt_g7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155520, 15997590, 6386940, 1928474730)
  | 5 => (393477, 60446792, 20688108, 11054253868)
  | 20 => (257040, 31294746, 12559512, 4461774030)
  | 51 => (466334, 75933435, 25976534, 14715448785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_16 : checkProfileCanon false 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_20.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_16_20.symm | inr hi => subst hi; exact hst_g7_3_16_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_17_0 : statsWU 174 64 29 = (154440, 15808590, 6341215, 1895399730) := groupStats_174_64_29
private theorem hst_g7_3_17_5 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private theorem hst_g7_3_17_20 : statsWU 206 76 35 = (255528, 30981762, 12483366, 4396986342) := groupStats_206_76_35
private theorem hst_g7_3_17_36 : statsWU 288 93 44 = (545625, 90831750, 32846100, 17897319750) := groupStats_288_93_44
private theorem hst_g7_3_17_51 : statsWU 283 86 40 = (464407, 75386167, 25866613, 14560024673) := groupStats_283_86_40
private def ivs_g7_3_17 : List AQInterval := [⟨5, 264, 4, 2217800, 2567165, 9324105386, 8357548363, 0⟩, ⟨51, 279, 4, 2567166, 2811527, 4362810170, 3204746871, 0⟩, ⟨36, 288, 4, 2811528, 3095182, 3224881798, 1907224826, 0⟩, ⟨20, 218, 3, 3095183, 3493238, 0, 0, 0⟩, ⟨0, 181, 2, 3493239, 4256519, 14382811592, 14151188084, 0⟩, ⟨5, 253, 2, 4256520, 6000000, 0, 0, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154440, 15808590, 6341215, 1895399730)
  | 5 => (391755, 59985296, 20595407, 10930572940)
  | 20 => (255528, 30981762, 12483366, 4396986342)
  | 36 => (545625, 90831750, 32846100, 17897319750)
  | 51 => (464407, 75386167, 25866613, 14560024673)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_17 : checkProfileCanon false 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_17_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_17_36.symm | inr hi => subst hi; exact hst_g7_3_17_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_18_0 : statsWU 173 64 29 = (153360, 15620670, 6295490, 1862701650) := groupStats_173_64_29
private theorem hst_g7_3_18_5 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_40
private theorem hst_g7_3_18_19 : statsWU 249 77 35 = (327402, 46861314, 16285710, 7970473464) := groupStats_249_77_35
private theorem hst_g7_3_18_36 : statsWU 287 93 44 = (543375, 90183750, 32707155, 17710695750) := groupStats_287_93_44
private theorem hst_g7_3_18_51 : statsWU 282 86 40 = (462480, 74840826, 25756692, 14405693170) := groupStats_282_86_40
private def ivs_g7_3_18 : List AQInterval := [⟨5, 267, 4, 2348871, 2636132, 0, 0, 0⟩, ⟨51, 281, 4, 2636133, 2888215, 0, 0, 0⟩, ⟨36, 291, 4, 2888216, 3196599, 20395311063, 19045735502, 0⟩, ⟨19, 250, 3, 3196600, 3583731, 24341215960, 23560021649, 0⟩, ⟨0, 182, 2, 3583732, 4376072, 6443100448, 6221827577, 0⟩, ⟨36, 270, 2, 4376073, 6000000, 125030009381, 124310496672, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 36) || ((i == 51)))))
private def pSt_g7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153360, 15620670, 6295490, 1862701650)
  | 5 => (390033, 59525522, 20502706, 10807813282)
  | 19 => (327402, 46861314, 16285710, 7970473464)
  | 36 => (543375, 90183750, 32707155, 17710695750)
  | 51 => (462480, 74840826, 25756692, 14405693170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_18 : checkProfileCanon false 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_18_36.symm | inr hi => subst hi; exact hst_g7_3_18_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_19_0 : statsWU 172 64 29 = (152280, 15433830, 6249765, 1830378330) := groupStats_172_64_29
private theorem hst_g7_3_19_5 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_40
private theorem hst_g7_3_19_13 : statsWU 198 73 33 = (226525, 26395390, 10612930, 3600764730) := groupStats_198_73_33
private theorem hst_g7_3_19_20 : statsWU 204 76 35 = (252504, 30360330, 12331074, 4269281310) := groupStats_204_76_35
private theorem hst_g7_3_19_36 : statsWU 286 93 44 = (541125, 89538000, 32568210, 17525365500) := groupStats_286_93_44
private theorem hst_g7_3_19_51 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) := groupStats_281_86_40
private def ivs_g7_3_19 : List AQInterval := [⟨51, 280, 4, 2479942, 2808192, 22049731614, 20904531415, 0⟩, ⟨36, 288, 4, 2808193, 3078813, 11639563283, 10320433612, 0⟩, ⟨20, 217, 3, 3078814, 3408138, 0, 0, 0⟩, ⟨0, 179, 2, 3408139, 3998223, 23432933116, 23122066144, 0⟩, ⟨13, 206, 2, 3998224, 4964868, 33841113755, 33453355350, 0⟩, ⟨5, 256, 2, 4964869, 6000000, 0, 0, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51))))))
private def pSt_g7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152280, 15433830, 6249765, 1830378330)
  | 5 => (388311, 59067470, 20410005, 10685971450)
  | 13 => (226525, 26395390, 10612930, 3600764730)
  | 20 => (252504, 30360330, 12331074, 4269281310)
  | 36 => (541125, 89538000, 32568210, 17525365500)
  | 51 => (460553, 74297412, 25646771, 14252450422)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_19 : checkProfileCanon false 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_19_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_19_36.symm | inr hi => subst hi; exact hst_g7_3_19_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_20_0 : statsWU 171 64 29 = (151200, 15248070, 6204040, 1798427610) := groupStats_171_64_29
private theorem hst_g7_3_20_5 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_40
private theorem hst_g7_3_20_13 : statsWU 197 73 33 = (225131, 26119378, 10545593, 3546114354) := groupStats_197_73_33
private theorem hst_g7_3_20_19 : statsWU 247 77 35 = (324306, 46091958, 16127874, 7779287724) := groupStats_247_77_35
private theorem hst_g7_3_20_36 : statsWU 285 93 44 = (538875, 88894500, 32429265, 17341324500) := groupStats_285_93_44
private theorem hst_g7_3_20_51 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) := groupStats_280_86_40
private def ivs_g7_3_20 : List AQInterval := [⟨51, 284, 4, 2611013, 2951770, 7634230790, 5617443582, 0⟩, ⟨36, 293, 4, 2951771, 3248017, 22077763249, 20691258907, 0⟩, ⟨19, 251, 3, 3248018, 3599893, 29093028175, 28249233259, 0⟩, ⟨0, 182, 2, 3599894, 4341898, 8012084251, 7789632361, 0⟩, ⟨13, 212, 2, 4341899, 5482191, 17530805459, 17196345678, 0⟩, ⟨5, 257, 2, 5482192, 6000000, 0, 0, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 51))))))
private def pSt_g7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151200, 15248070, 6204040, 1798427610)
  | 5 => (386589, 58611140, 20317304, 10565044000)
  | 13 => (225131, 26119378, 10545593, 3546114354)
  | 19 => (324306, 46091958, 16127874, 7779287724)
  | 36 => (538875, 88894500, 32429265, 17341324500)
  | 51 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_20 : checkProfileCanon false 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_51.symm)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_20_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_20_36.symm | inr hi => subst hi; exact hst_g7_3_20_51.symm)
    (by decide +kernel)

private theorem hst_g7_3_21_0 : statsWU 170 64 29 = (150120, 15063390, 6158315, 1766847330) := groupStats_170_64_29
private theorem hst_g7_3_21_18 : statsWU 170 59 27 = (130746, 12969880, 4960970, 1514894458) := groupStats_170_59_27
private theorem hst_g7_3_21_36 : statsWU 284 93 44 = (536625, 88253250, 32290320, 17158568250) := groupStats_284_93_44
private def ivs_g7_3_21 : List AQInterval := [⟨36, 290, 4, 2742084, 3080706, 46663553363, 44693889969, 0⟩, ⟨36, 296, 4, 3080707, 3378572, 0, 0, 0⟩, ⟨18, 178, 2, 3378573, 3790715, 18574788121, 17588527428, 0⟩, ⟨0, 185, 2, 3790716, 4604884, 0, 0, 0⟩, ⟨0, 162, 1, 4604885, 6000000, 70759535438, 70665149345, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 0) || ((i == 18) || ((i == 36)))
private def pSt_g7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150120, 15063390, 6158315, 1766847330)
  | 18 => (130746, 12969880, 4960970, 1514894458)
  | 36 => (536625, 88253250, 32290320, 17158568250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_21 : checkProfileCanon false 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_18.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_21_18.symm | inr hi => subst hi; exact hst_g7_3_21_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_22_0 : statsWU 169 64 29 = (149040, 14879790, 6112590, 1735635330) := groupStats_169_64_29
private theorem hst_g7_3_22_5 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_40
private theorem hst_g7_3_22_13 : statsWU 195 73 33 = (222343, 25571536, 10410919, 3438462704) := groupStats_195_73_33
private theorem hst_g7_3_22_19 : statsWU 245 77 35 = (321210, 45328794, 15970038, 7591167024) := groupStats_245_77_35
private theorem hst_g7_3_22_36 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) := groupStats_283_93_44
private def ivs_g7_3_22 : List AQInterval := [⟨36, 295, 4, 2873155, 3280466, 25367940195, 24025234470, 0⟩, ⟨19, 251, 3, 3280467, 3569049, 28704598800, 27799080561, 0⟩, ⟨0, 181, 2, 3569050, 4206098, 12078291138, 11836556002, 0⟩, ⟨13, 209, 2, 4206099, 5234879, 20369816430, 20052266031, 0⟩, ⟨5, 260, 2, 5234880, 6000000, 0, 0, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149040, 14879790, 6112590, 1735635330)
  | 5 => (383145, 57703646, 20131902, 10325918470)
  | 13 => (222343, 25571536, 10410919, 3438462704)
  | 19 => (321210, 45328794, 15970038, 7591167024)
  | 36 => (534375, 87614250, 32151375, 16977092250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_22 : checkProfileCanon false 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_22_19.symm | inr hi => subst hi; exact hst_g7_3_22_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_23_0 : statsWU 168 64 29 = (147960, 14697270, 6066865, 1704789450) := groupStats_168_64_29
private theorem hst_g7_3_23_5 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_40
private theorem hst_g7_3_23_13 : statsWU 194 73 33 = (220949, 25299706, 10343582, 3385455854) := groupStats_194_73_33
private theorem hst_g7_3_23_19 : statsWU 244 77 35 = (319662, 44949534, 15891120, 7498248324) := groupStats_244_77_35
private theorem hst_g7_3_23_36 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) := groupStats_282_93_44
private def ivs_g7_3_23 : List AQInterval := [⟨36, 298, 4, 3004226, 3417991, 0, 0, 0⟩, ⟨19, 254, 3, 3417992, 3756500, 16125918144, 15505669484, 0⟩, ⟨0, 184, 2, 3756501, 4501132, 1254343809, 1064731340, 0⟩, ⟨13, 214, 2, 4501133, 5643446, 8303609554, 7973514001, 0⟩, ⟨5, 262, 2, 5643447, 6000000, 0, 0, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147960, 14697270, 6066865, 1704789450)
  | 5 => (381423, 57252482, 20039201, 10207713502)
  | 13 => (220949, 25299706, 10343582, 3385455854)
  | 19 => (319662, 44949534, 15891120, 7498248324)
  | 36 => (532125, 86977500, 32012430, 16796892000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_23 : checkProfileCanon false 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_23_19.symm | inr hi => subst hi; exact hst_g7_3_23_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_24_0 : statsWU 167 64 29 = (146880, 14515830, 6021140, 1674307530) := groupStats_167_64_29
private theorem hst_g7_3_24_5 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_40
private theorem hst_g7_3_24_13 : statsWU 193 73 33 = (219555, 25029270, 10276245, 3332991270) := groupStats_193_73_33
private theorem hst_g7_3_24_19 : statsWU 243 77 35 = (318114, 44571822, 15812202, 7406086596) := groupStats_243_77_35
private theorem hst_g7_3_24_36 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) := groupStats_281_93_44
private def ivs_g7_3_24 : List AQInterval := [⟨36, 300, 4, 3135297, 3436592, 0, 0, 0⟩, ⟨19, 254, 3, 3436593, 3746584, 13850495563, 13229537823, 0⟩, ⟨0, 184, 2, 3746585, 4440347, 7416952131, 7173511788, 0⟩, ⟨13, 212, 2, 4440348, 5540820, 0, 0, 0⟩, ⟨5, 263, 2, 5540821, 6000000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146880, 14515830, 6021140, 1674307530)
  | 5 => (379701, 56803040, 19946500, 10090409140)
  | 13 => (219555, 25029270, 10276245, 3332991270)
  | 19 => (318114, 44571822, 15812202, 7406086596)
  | 36 => (529875, 86343000, 31873485, 16617963000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_24 : checkProfileCanon false 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_24_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_24_19.symm | inr hi => subst hi; exact hst_g7_3_24_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_25_0 : statsWU 166 64 29 = (145800, 14335470, 5975415, 1644187410) := groupStats_166_64_29
private theorem hst_g7_3_25_5 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_40
private theorem hst_g7_3_25_13 : statsWU 192 73 33 = (218161, 24760228, 10208908, 3281066164) := groupStats_192_73_33
private theorem hst_g7_3_25_19 : statsWU 242 77 35 = (316566, 44195658, 15733284, 7314678744) := groupStats_242_77_35
private theorem hst_g7_3_25_36 : statsWU 280 93 44 = (527625, 85710750, 31734540, 16440300750) := groupStats_280_93_44
private def ivs_g7_3_25 : List AQInterval := [⟨36, 300, 4, 3266368, 3400644, 0, 0, 0⟩, ⟨19, 252, 3, 3400645, 3617526, 11237648376, 10626835178, 0⟩, ⟨0, 181, 2, 3617527, 4141173, 13521102116, 13266353395, 0⟩, ⟨13, 207, 2, 4141174, 5039680, 22712458311, 22340105983, 0⟩, ⟨36, 313, 3, 5039681, 5601642, 0, 0, 0⟩, ⟨5, 265, 2, 5601643, 6000000, 14876737161, 14424243733, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145800, 14335470, 5975415, 1644187410)
  | 5 => (377979, 56355320, 19853799, 9974001940)
  | 13 => (218161, 24760228, 10208908, 3281066164)
  | 19 => (316566, 44195658, 15733284, 7314678744)
  | 36 => (527625, 85710750, 31734540, 16440300750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_25 : checkProfileCanon false 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_19.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_25_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_25_19.symm | inr hi => subst hi; exact hst_g7_3_25_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_26_5 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_40
private theorem hst_g7_3_26_11 : statsWU 277 111 54 = (709775, 117151155, 50690860, 22452264725) := groupStats_277_111_54
private theorem hst_g7_3_26_12 : statsWU 249 111 54 = (620455, 93615335, 44098120, 16244748025) := groupStats_249_111_54
private theorem hst_g7_3_26_36 : statsWU 279 93 44 = (525375, 85080750, 31595595, 16263900750) := groupStats_279_93_44
private def ivs_g7_3_26 : List AQInterval := [⟨11, 310, 4, 3397439, 4073430, 17133160784, 15481950134, 0⟩, ⟨12, 276, 3, 4073431, 5029240, 33538288706, 32524819414, 0⟩, ⟨36, 313, 3, 5029241, 5596145, 0, 0, 0⟩, ⟨5, 267, 2, 5596146, 6000000, 44853627726, 44378503001, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 5) || ((i == 11) || ((i == 12) || ((i == 36))))
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376257, 55909322, 19761098, 9858488458)
  | 11 => (709775, 117151155, 50690860, 22452264725)
  | 12 => (620455, 93615335, 44098120, 16244748025)
  | 36 => (525375, 85080750, 31595595, 16263900750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon false 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_12.symm | inr hi => subst hi; exact hpT_g7_3_36.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_26_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_26_12.symm | inr hi => subst hi; exact hst_g7_3_26_36.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_0 : statsWU 164 64 29 = (143640, 13977990, 5883965, 1585023930) := groupStats_164_64_29
private theorem hst_g7_3_27_5 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_40
private theorem hst_g7_3_27_13 : statsWU 190 73 33 = (215373, 24226326, 10074234, 3178823234) := groupStats_190_73_33
private theorem hst_g7_3_27_54 : statsWU 247 84 40 = (380070, 54635370, 20629970, 9256345320) := groupStats_247_84_40
private def ivs_g7_3_27 : List AQInterval := [⟨54, 261, 3, 3528510, 3842238, 44501492246, 42148254430, 0⟩, ⟨0, 185, 2, 3842239, 4513626, 1399750929, 1211789281, 0⟩, ⟨13, 213, 2, 4513627, 5584142, 0, 0, 0⟩, ⟨5, 268, 2, 5584143, 6000000, 61595584198, 61031093042, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 54))))
private def pSt_g7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143640, 13977990, 5883965, 1585023930)
  | 5 => (374535, 55465046, 19668397, 9743865250)
  | 13 => (215373, 24226326, 10074234, 3178823234)
  | 54 => (380070, 54635370, 20629970, 9256345320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_27 : checkProfileCanon false 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => subst hi; exact hpT_g7_3_54.symm)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_27_13.symm | inr hi => subst hi; exact hst_g7_3_27_54.symm)
    (by decide +kernel)

private theorem hst_g7_3_28_5 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_40
private theorem hst_g7_3_28_13 : statsWU 189 73 33 = (213979, 23961466, 10006897, 3128499834) := groupStats_189_73_33
private theorem hst_g7_3_28_36 : statsWU 277 93 44 = (520875, 83827500, 31317705, 15914869500) := groupStats_277_93_44
private theorem hst_g7_3_28_54 : statsWU 246 84 40 = (378225, 54179655, 20527060, 9143783715) := groupStats_246_84_40
private def ivs_g7_3_28 : List AQInterval := [⟨54, 266, 3, 3659581, 4137316, 30657162284, 29479978929, 0⟩, ⟨13, 207, 2, 4137317, 4927159, 35527680927, 34957153847, 0⟩, ⟨36, 311, 3, 4927160, 5510811, 0, 0, 0⟩, ⟨36, 320, 3, 5510812, 5773168, 0, 0, 0⟩, ⟨5, 268, 2, 5773169, 6000000, 39221593506, 38672151293, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36) || ((i == 54))))
private def pSt_g7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372813, 55022492, 19575696, 9630128872)
  | 13 => (213979, 23961466, 10006897, 3128499834)
  | 36 => (520875, 83827500, 31317705, 15914869500)
  | 54 => (378225, 54179655, 20527060, 9143783715)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_28 : checkProfileCanon false 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_54.symm)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_28_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_28_36.symm | inr hi => subst hi; exact hst_g7_3_28_54.symm)
    (by decide +kernel)

private theorem hst_g7_3_29_5 : statsWU 255 81 40 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_40
private theorem hst_g7_3_29_36 : statsWU 276 93 44 = (518625, 83204250, 31178760, 15742229250) := groupStats_276_93_44
private theorem hst_g7_3_29_55 : statsWU 181 64 28 = (160950, 17042459, 6597268, 2121083867) := groupStats_181_64_28
private def ivs_g7_3_29 : List AQInterval := [⟨5, 272, 3, 3790652, 4004432, 21553712821, 20547814914, 0⟩, ⟨55, 199, 2, 4004433, 4353185, 17775119990, 17337727738, 0⟩, ⟨55, 205, 2, 4353186, 4931197, 0, 0, 0⟩, ⟨36, 311, 3, 4931198, 5505038, 0, 0, 0⟩, ⟨36, 320, 3, 5505039, 5760329, 0, 0, 0⟩, ⟨5, 268, 2, 5760330, 6000000, 46985110759, 46359110464, 0⟩]
private def mask_g7_3_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371091, 54581660, 19482995, 9517275880)
  | 36 => (518625, 83204250, 31178760, 15742229250)
  | 55 => (160950, 17042459, 6597268, 2121083867)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_29 : checkProfileCanon false 29 7 3 ivs_g7_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_29) (mask := mask_g7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_55.symm)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_29_36.symm | inr hi => subst hi; exact hst_g7_3_29_55.symm)
    (by decide +kernel)

private theorem hst_g7_3_30_5 : statsWU 254 81 40 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_40
private theorem hst_g7_3_30_36 : statsWU 275 93 44 = (516375, 82583250, 31039815, 15570833250) := groupStats_275_93_44
private theorem hst_g7_3_30_55 : statsWU 180 64 28 = (159877, 16848246, 6551970, 2085931314) := groupStats_180_64_28
private def ivs_g7_3_30 : List AQInterval := [⟨5, 275, 3, 3921723, 4189836, 5457680992, 4728430156, 0⟩, ⟨55, 202, 2, 4189837, 4680860, 4321731354, 4101317623, 0⟩, ⟨36, 306, 3, 4680861, 5289999, 0, 0, 0⟩, ⟨36, 317, 3, 5290000, 5696751, 0, 0, 0⟩, ⟨5, 269, 2, 5696752, 6000000, 60081758829, 59211518184, 0⟩]
private def mask_g7_3_30 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369369, 54142550, 19390294, 9405302830)
  | 36 => (516375, 82583250, 31039815, 15570833250)
  | 55 => (159877, 16848246, 6551970, 2085931314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_30 : checkProfileCanon false 30 7 3 ivs_g7_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_30) (mask := mask_g7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_55.symm)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_30_36.symm | inr hi => subst hi; exact hst_g7_3_30_55.symm)
    (by decide +kernel)

private theorem hst_g7_3_31_5 : statsWU 253 81 40 = (367647, 53705162, 19297593, 9294206278) := groupStats_253_81_40
private theorem hst_g7_3_31_36 : statsWU 274 93 44 = (514125, 81964500, 30900870, 15400677000) := groupStats_274_93_44
private theorem hst_g7_3_31_55 : statsWU 179 64 28 = (158804, 16655106, 6506672, 2051166114) := groupStats_179_64_28
private def ivs_g7_3_31 : List AQInterval := [⟨55, 200, 2, 4052794, 4420607, 16854115363, 16253306192, 0⟩, ⟨36, 301, 3, 4420608, 4984348, 31797821167, 30553864588, 0⟩, ⟨36, 312, 3, 4984349, 5529208, 0, 0, 0⟩, ⟨36, 320, 3, 5529209, 5729014, 0, 0, 0⟩, ⟨5, 269, 2, 5729015, 6000000, 54756464829, 53818470136, 0⟩]
private def mask_g7_3_31 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367647, 53705162, 19297593, 9294206278)
  | 36 => (514125, 81964500, 30900870, 15400677000)
  | 55 => (158804, 16655106, 6506672, 2051166114)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_31 : checkProfileCanon false 31 7 3 ivs_g7_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_31) (mask := mask_g7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_55.symm)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_31_36.symm | inr hi => subst hi; exact hst_g7_3_31_55.symm)
    (by decide +kernel)

private theorem hst_g7_3_32_5 : statsWU 252 81 40 = (365925, 53269496, 19204892, 9183982780) := groupStats_252_81_40
private theorem hst_g7_3_32_36 : statsWU 273 93 44 = (511875, 81348000, 30761925, 15231756000) := groupStats_273_93_44
private theorem hst_g7_3_32_55 : statsWU 178 64 28 = (157731, 16463039, 6461374, 2016786121) := groupStats_178_64_28
private def ivs_g7_3_32 : List AQInterval := [⟨55, 203, 2, 4183865, 4700561, 8969564065, 8637358127, 0⟩, ⟨36, 307, 3, 4700562, 5295622, 12147441147, 11116103709, 0⟩, ⟨36, 317, 3, 5295623, 5675212, 0, 0, 0⟩, ⟨5, 269, 2, 5675213, 5991158, 79101402496, 76562152689, 0⟩, ⟨5, 269, 2, 5991159, 6000000, 26701003220, 26141837376, 0⟩]
private def mask_g7_3_32 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (365925, 53269496, 19204892, 9183982780)
  | 36 => (511875, 81348000, 30761925, 15231756000)
  | 55 => (157731, 16463039, 6461374, 2016786121)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_32 : checkProfileCanon false 32 7 3 ivs_g7_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_32) (mask := mask_g7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_55.symm)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_32_36.symm | inr hi => subst hi; exact hst_g7_3_32_55.symm)
    (by decide +kernel)

private theorem hst_g7_3_33_5 : statsWU 251 81 40 = (364203, 52835552, 19112191, 9074628892) := groupStats_251_81_40
private theorem hst_g7_3_33_36 : statsWU 272 93 44 = (509625, 80733750, 30622980, 15064065750) := groupStats_272_93_44
private theorem hst_g7_3_33_55 : statsWU 177 64 28 = (156658, 16272045, 6416076, 1982789189) := groupStats_177_64_28
private def ivs_g7_3_33 : List AQInterval := [⟨55, 206, 2, 4314936, 4904728, 5888289741, 5587954888, 0⟩, ⟨36, 311, 3, 4904729, 5477962, 1579792893, 543658999, 0⟩, ⟨36, 319, 3, 5477963, 5694780, 0, 0, 0⟩, ⟨5, 269, 2, 5694781, 5969193, 79613559304, 75881794045, 0⟩, ⟨5, 269, 2, 5969194, 6000000, 30166162364, 29611954896, 0⟩]
private def mask_g7_3_33 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364203, 52835552, 19112191, 9074628892)
  | 36 => (509625, 80733750, 30622980, 15064065750)
  | 55 => (156658, 16272045, 6416076, 1982789189)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_33 : checkProfileCanon false 33 7 3 ivs_g7_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_33) (mask := mask_g7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_55.symm)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_33_36.symm | inr hi => subst hi; exact hst_g7_3_33_55.symm)
    (by decide +kernel)

private theorem hst_g7_3_34_13 : statsWU 183 73 33 = (205615, 22401580, 9602875, 2837556700) := groupStats_183_73_33
private theorem hst_g7_3_34_58 : statsWU 240 84 39 = (366160, 51343820, 19828020, 8464321540) := groupStats_240_84_39
private def ivs_g7_3_34 : List AQInterval := [⟨13, 214, 2, 4446007, 5492682, 13261824491, 12936195765, 0⟩, ⟨58, 260, 2, 5492683, 6000000, 44266775143, 43663384087, 0⟩]
private def mask_g7_3_34 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g7_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (205615, 22401580, 9602875, 2837556700)
  | 58 => (366160, 51343820, 19828020, 8464321540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_34 : checkProfileCanon false 34 7 3 ivs_g7_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_34) (mask := mask_g7_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_13.symm | inr hi => subst hi; exact hpT_g7_3_58.symm)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_34_13.symm | inr hi => subst hi; exact hst_g7_3_34_58.symm)
    (by decide +kernel)

private theorem hst_g7_3_35_0 : statsWU 156 64 29 = (135000, 12591270, 5518165, 1362410010) := groupStats_156_64_29
private theorem hst_g7_3_35_13 : statsWU 182 73 33 = (204221, 22146478, 9535538, 2790873034) := groupStats_182_73_33
private def ivs_g7_3_35 : List AQInterval := [⟨13, 217, 2, 4577078, 5695341, 8693680574, 8350285224, 0⟩, ⟨0, 165, 1, 5695342, 6000000, 39127720217, 38931316525, 0⟩]
private def mask_g7_3_35 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g7_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135000, 12591270, 5518165, 1362410010)
  | 13 => (204221, 22146478, 9535538, 2790873034)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_35 : checkProfileCanon false 35 7 3 ivs_g7_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_35) (mask := mask_g7_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_35_0.symm | inr hi => subst hi; exact hst_g7_3_35_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_36_36 : statsWU 269 93 44 = (502875, 78904500, 30206145, 14568334500) := groupStats_269_93_44
private theorem hst_g7_3_36_58 : statsWU 238 84 39 = (362480, 50462460, 19623020, 8253234900) := groupStats_238_84_39
private def ivs_g7_3_36 : List AQInterval := [⟨36, 310, 3, 4708149, 5420232, 0, 0, 0⟩, ⟨58, 260, 2, 5420233, 6000000, 63640041394, 62896825743, 0⟩]
private def mask_g7_3_36 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502875, 78904500, 30206145, 14568334500)
  | 58 => (362480, 50462460, 19623020, 8253234900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_36 : checkProfileCanon false 36 7 3 ivs_g7_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_36) (mask := mask_g7_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_58.symm)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_36_36.symm | inr hi => subst hi; exact hst_g7_3_36_58.symm)
    (by decide +kernel)

private theorem hst_g7_3_37_36 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) := groupStats_268_93_44
private theorem hst_g7_3_37_58 : statsWU 237 84 39 = (360640, 50024540, 19520520, 8149009940) := groupStats_237_84_39
private def ivs_g7_3_37 : List AQInterval := [⟨36, 314, 3, 4839220, 5521636, 4451498986, 3460566183, 0⟩, ⟨58, 260, 2, 5521637, 6000000, 41708914428, 41097680599, 0⟩]
private def mask_g7_3_37 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500625, 78299250, 30067200, 14405522250)
  | 58 => (360640, 50024540, 19520520, 8149009940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_37 : checkProfileCanon false 37 7 3 ivs_g7_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_37) (mask := mask_g7_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_58.symm)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_37_36.symm | inr hi => subst hi; exact hst_g7_3_37_58.symm)
    (by decide +kernel)

private theorem hst_g7_3_38_36 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) := groupStats_267_93_44
private theorem hst_g7_3_38_58 : statsWU 236 84 39 = (358800, 49588460, 19418020, 8045658980) := groupStats_236_84_39
private def ivs_g7_3_38 : List AQInterval := [⟨36, 316, 3, 4970291, 5556403, 0, 0, 0⟩, ⟨58, 260, 2, 5556404, 6000000, 35708335493, 35086465265, 0⟩]
private def mask_g7_3_38 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498375, 77696250, 29928255, 14243918250)
  | 58 => (358800, 49588460, 19418020, 8045658980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_38 : checkProfileCanon false 38 7 3 ivs_g7_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_38) (mask := mask_g7_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_36.symm | inr hi => subst hi; exact hpT_g7_3_58.symm)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_38_36.symm | inr hi => subst hi; exact hst_g7_3_38_58.symm)
    (by decide +kernel)

private theorem hst_g7_3_39_13 : statsWU 178 73 33 = (198645, 21140010, 9266190, 2609198590) := groupStats_178_73_33
private def ivs_g7_3_39 : List AQInterval := [⟨13, 224, 2, 5101362, 6000000, 0, 0, 0⟩]
private def mask_g7_3_39 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (198645, 21140010, 9266190, 2609198590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_39 : checkProfileCanon false 39 7 3 ivs_g7_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_39) (mask := mask_g7_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_39_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_40_13 : statsWU 177 73 33 = (197251, 20891878, 9198853, 2565031094) := groupStats_177_73_33
private def ivs_g7_3_40 : List AQInterval := [⟨13, 224, 2, 5232433, 6000000, 0, 0, 0⟩]
private def mask_g7_3_40 (i : Nat) : Bool := (i == 13)
private def pSt_g7_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (197251, 20891878, 9198853, 2565031094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_40 : checkProfileCanon false 40 7 3 ivs_g7_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_40) (mask := mask_g7_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_40_13.symm)
    (by decide +kernel)

private theorem hst_g7_3_41_5 : statsWU 243 81 40 = (350427, 49425992, 18370583, 8230690468) := groupStats_243_81_40
private theorem hst_g7_3_41_13 : statsWU 176 73 33 = (195857, 20645140, 9131516, 2521358468) := groupStats_176_73_33
private def ivs_g7_3_41 : List AQInterval := [⟨13, 226, 2, 5363504, 5993182, 0, 0, 0⟩, ⟨5, 270, 2, 5993183, 6000000, 47524828816, 46233529582, 0⟩]
private def mask_g7_3_41 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g7_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350427, 49425992, 18370583, 8230690468)
  | 13 => (195857, 20645140, 9131516, 2521358468)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_41 : checkProfileCanon false 41 7 3 ivs_g7_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_41) (mask := mask_g7_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_5.symm | inr hi => subst hi; exact hpT_g7_3_13.symm)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_41_5.symm | inr hi => subst hi; exact hst_g7_3_41_13.symm)
    (by decide +kernel)

theorem groupLo_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, hpr_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, hpr_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, hpr_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, hpr_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, hpr_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, hpr_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, hpr_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, hpr_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, hpr_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, hpr_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, hpr_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, hpr_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, hpr_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, hpr_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, hpr_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, hpr_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, hpr_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, hpr_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, hpr_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, hpr_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, hpr_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, hpr_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, hpr_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, hpr_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, hpr_g7_3_28⟩
  | 29 => exact ⟨ivs_g7_3_29, hpr_g7_3_29⟩
  | 30 => exact ⟨ivs_g7_3_30, hpr_g7_3_30⟩
  | 31 => exact ⟨ivs_g7_3_31, hpr_g7_3_31⟩
  | 32 => exact ⟨ivs_g7_3_32, hpr_g7_3_32⟩
  | 33 => exact ⟨ivs_g7_3_33, hpr_g7_3_33⟩
  | 34 => exact ⟨ivs_g7_3_34, hpr_g7_3_34⟩
  | 35 => exact ⟨ivs_g7_3_35, hpr_g7_3_35⟩
  | 36 => exact ⟨ivs_g7_3_36, hpr_g7_3_36⟩
  | 37 => exact ⟨ivs_g7_3_37, hpr_g7_3_37⟩
  | 38 => exact ⟨ivs_g7_3_38, hpr_g7_3_38⟩
  | 39 => exact ⟨ivs_g7_3_39, hpr_g7_3_39⟩
  | 40 => exact ⟨ivs_g7_3_40, hpr_g7_3_40⟩
  | 41 => exact ⟨ivs_g7_3_41, hpr_g7_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
