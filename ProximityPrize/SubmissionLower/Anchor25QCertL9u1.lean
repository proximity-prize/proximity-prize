import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g9_1_0 := baseRank_62_31
private abbrev pT_g9_1_0 := tailRank_62_31
private theorem hpT_g9_1_0 : buildWUTables 62 31 = (pB_g9_1_0, pT_g9_1_0) := rank_eq_62_31
private abbrev pB_g9_1_5 := baseRank_79_42
private abbrev pT_g9_1_5 := tailRank_79_42
private theorem hpT_g9_1_5 : buildWUTables 79 42 = (pB_g9_1_5, pT_g9_1_5) := rank_eq_79_42
private abbrev pB_g9_1_6 := baseRank_68_37
private abbrev pT_g9_1_6 := tailRank_68_37
private theorem hpT_g9_1_6 : buildWUTables 68 37 = (pB_g9_1_6, pT_g9_1_6) := rank_eq_68_37
private abbrev pB_g9_1_7 := baseRank_59_30
private abbrev pT_g9_1_7 := tailRank_59_30
private theorem hpT_g9_1_7 : buildWUTables 59 30 = (pB_g9_1_7, pT_g9_1_7) := rank_eq_59_30
private abbrev pB_g9_1_13 := baseRank_71_35
private abbrev pT_g9_1_13 := tailRank_71_35
private theorem hpT_g9_1_13 : buildWUTables 71 35 = (pB_g9_1_13, pT_g9_1_13) := rank_eq_71_35
private abbrev pB_g9_1_14 := baseRank_70_35
private abbrev pT_g9_1_14 := tailRank_70_35
private theorem hpT_g9_1_14 : buildWUTables 70 35 = (pB_g9_1_14, pT_g9_1_14) := rank_eq_70_35
private abbrev pB_g9_1_19 := baseRank_75_37
private abbrev pT_g9_1_19 := tailRank_75_37
private theorem hpT_g9_1_19 : buildWUTables 75 37 = (pB_g9_1_19, pT_g9_1_19) := rank_eq_75_37
private abbrev pB_g9_1_20 := baseRank_74_37
private abbrev pT_g9_1_20 := tailRank_74_37
private theorem hpT_g9_1_20 : buildWUTables 74 37 = (pB_g9_1_20, pT_g9_1_20) := rank_eq_74_37
private abbrev pB_g9_1_36 := baseRank_91_46
private abbrev pT_g9_1_36 := tailRank_91_46
private theorem hpT_g9_1_36 : buildWUTables 91 46 = (pB_g9_1_36, pT_g9_1_36) := rank_eq_91_46
private abbrev pB_g9_1_39 := baseRank_54_27
private abbrev pT_g9_1_39 := tailRank_54_27
private theorem hpT_g9_1_39 : buildWUTables 54 27 = (pB_g9_1_39, pT_g9_1_39) := rank_eq_54_27
private abbrev pB_g9_1_51 := baseRank_84_42
private abbrev pT_g9_1_51 := tailRank_84_42
private theorem hpT_g9_1_51 : buildWUTables 84 42 = (pB_g9_1_51, pT_g9_1_51) := rank_eq_84_42
private abbrev pB_g9_1_54 := baseRank_82_42
private abbrev pT_g9_1_54 := tailRank_82_42
private theorem hpT_g9_1_54 : buildWUTables 82 42 = (pB_g9_1_54, pT_g9_1_54) := rank_eq_82_42
private abbrev pB_g9_1_58 := baseRank_82_41
private abbrev pT_g9_1_58 := tailRank_82_41
private theorem hpT_g9_1_58 : buildWUTables 82 41 = (pB_g9_1_58, pT_g9_1_58) := rank_eq_82_41
private def pTbl_g9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_1_0, pT_g9_1_0)
  | 5 => (pB_g9_1_5, pT_g9_1_5)
  | 6 => (pB_g9_1_6, pT_g9_1_6)
  | 7 => (pB_g9_1_7, pT_g9_1_7)
  | 13 => (pB_g9_1_13, pT_g9_1_13)
  | 14 => (pB_g9_1_14, pT_g9_1_14)
  | 19 => (pB_g9_1_19, pT_g9_1_19)
  | 20 => (pB_g9_1_20, pT_g9_1_20)
  | 36 => (pB_g9_1_36, pT_g9_1_36)
  | 39 => (pB_g9_1_39, pT_g9_1_39)
  | 51 => (pB_g9_1_51, pT_g9_1_51)
  | 54 => (pB_g9_1_54, pT_g9_1_54)
  | 58 => (pB_g9_1_58, pT_g9_1_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_1_8_5 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_42
private theorem hst_g9_1_8_36 : statsWU 297 91 46 = (545905, 93096801, 32248392, 18874827525) := groupStats_297_91_46
private theorem hst_g9_1_8_51 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) := groupStats_292_84_42
private def ivs_g9_1_8 : List AQInterval := [⟨51, 255, 4, 1032959, 1700187, 59481225515, 57676314965, 0⟩, ⟨51, 264, 4, 1700188, 2093251, 6380280202, 5234937816, 0⟩, ⟨36, 274, 4, 2093252, 2391307, 0, 0, 0⟩, ⟨5, 251, 3, 2391308, 2864714, 31176030789, 30310369233, 0⟩, ⟨51, 270, 3, 2864715, 3446939, 12018062192, 11151238575, 0⟩, ⟨5, 249, 2, 3446940, 6000000, 0, 0, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389500, 61219560, 20000620, 11506075180)
  | 36 => (545905, 93096801, 32248392, 18874827525)
  | 51 => (464099, 77219787, 25344501, 15356142843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon false 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_8_36.symm | inr hi => subst hi; exact hst_g9_1_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_5 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_42
private theorem hst_g9_1_9_36 : statsWU 296 91 46 = (543743, 92454687, 32117591, 18684119667) := groupStats_296_91_46
private theorem hst_g9_1_9_51 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) := groupStats_291_84_42
private def ivs_g9_1_9 : List AQInterval := [⟨51, 259, 4, 1164030, 1857336, 41573955389, 39975437595, 0⟩, ⟨36, 268, 4, 1857337, 2167475, 2452132957, 1138506402, 0⟩, ⟨5, 246, 3, 2167476, 2503805, 63463882600, 61979709914, 0⟩, ⟨5, 253, 3, 2503806, 2992575, 16704874360, 15980866642, 0⟩, ⟨51, 273, 3, 2992576, 3533544, 26149531017, 25285678026, 0⟩, ⟨5, 251, 2, 3533545, 6000000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (387860, 60766920, 19914520, 11381146540)
  | 36 => (543743, 92454687, 32117591, 18684119667)
  | 51 => (462250, 76679879, 25241258, 15198489707)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon false 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_9_36.symm | inr hi => subst hi; exact hst_g9_1_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_5 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_42
private theorem hst_g9_1_10_36 : statsWU 295 91 46 = (541581, 91814735, 31986790, 18494693875) := groupStats_295_91_46
private theorem hst_g9_1_10_51 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) := groupStats_290_84_42
private def ivs_g9_1_10 : List AQInterval := [⟨51, 263, 4, 1295101, 1993544, 26811152017, 25489407947, 0⟩, ⟨36, 272, 4, 1993545, 2309296, 4721543099, 3372974009, 0⟩, ⟨5, 249, 3, 2309297, 2713697, 43702974914, 42561228951, 0⟩, ⟨5, 257, 3, 2713698, 3213604, 0, 0, 0⟩, ⟨5, 244, 2, 3213605, 4001143, 172158398676, 171632406131, 0⟩, ⟨5, 252, 2, 4001144, 6000000, 0, 0, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386220, 60315920, 19828420, 11257121540)
  | 36 => (541581, 91814735, 31986790, 18494693875)
  | 51 => (460401, 76141820, 25138015, 15041914538)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon false 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_10_36.symm | inr hi => subst hi; exact hst_g9_1_10_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_5 : statsWU 273 79 42 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_42
private theorem hst_g9_1_11_36 : statsWU 294 91 46 = (539419, 91176945, 31855989, 18306545825) := groupStats_294_91_46
private theorem hst_g9_1_11_51 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) := groupStats_289_84_42
private def ivs_g9_1_11 : List AQInterval := [⟨51, 266, 4, 1426172, 2117472, 6761130593, 5643949396, 0⟩, ⟨36, 275, 4, 2117473, 2392696, 6685819958, 5167172231, 0⟩, ⟨5, 251, 3, 2392697, 2811885, 43119545333, 41662086988, 0⟩, ⟨5, 259, 3, 2811886, 3297381, 0, 0, 0⟩, ⟨36, 282, 3, 3297382, 3844588, 47978245939, 46971144053, 0⟩, ⟨5, 253, 2, 3844589, 6000000, 0, 0, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384580, 59866560, 19742320, 11133996900)
  | 36 => (539419, 91176945, 31855989, 18306545825)
  | 51 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon false 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_11_36.symm | inr hi => subst hi; exact hst_g9_1_11_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_5 : statsWU 272 79 42 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_42
private theorem hst_g9_1_12_36 : statsWU 293 91 46 = (537257, 90541317, 31725188, 18119671193) := groupStats_293_91_46
private theorem hst_g9_1_12_51 : statsWU 288 84 42 = (456703, 75071249, 24931529, 14731983309) := groupStats_288_84_42
private def ivs_g9_1_12 : List AQInterval := [⟨51, 268, 4, 1557243, 2153697, 0, 0, 0⟩, ⟨36, 275, 4, 2153698, 2395419, 0, 0, 0⟩, ⟨5, 251, 3, 2395420, 2792542, 47091755646, 45615454158, 0⟩, ⟨5, 259, 3, 2792543, 3252813, 13814061649, 12495936074, 0⟩, ⟨51, 278, 3, 3252814, 3776597, 11411832836, 10381633522, 0⟩, ⟨5, 255, 2, 3776598, 6000000, 0, 0, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382940, 59418840, 19656220, 11011769340)
  | 36 => (537257, 90541317, 31725188, 18119671193)
  | 51 => (456703, 75071249, 24931529, 14731983309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon false 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_12_36.symm | inr hi => subst hi; exact hst_g9_1_12_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_5 : statsWU 271 79 42 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_42
private theorem hst_g9_1_13_6 : statsWU 256 68 37 = (273175, 39485425, 12089805, 6867169925) := groupStats_256_68_37
private theorem hst_g9_1_13_7 : statsWU 204 59 30 = (163215, 18983315, 6248515, 2639442455) := groupStats_204_59_30
private theorem hst_g9_1_13_14 : statsWU 261 70 35 = (294192, 43400556, 13401570, 7697591676) := groupStats_261_70_35
private theorem hst_g9_1_13_39 : statsWU 204 54 27 = (139552, 16067100, 4899132, 2227399468) := groupStats_204_54_27
private def ivs_g9_1_13 : List AQInterval := [⟨6, 235, 3, 1688314, 2452945, 5939363241, 5316592774, 0⟩, ⟨14, 246, 3, 2452946, 2908585, 0, 0, 0⟩, ⟨39, 193, 2, 2908586, 3463984, 5392158068, 5172438484, 0⟩, ⟨7, 201, 2, 3463985, 4167848, 1146508043, 929436641, 0⟩, ⟨5, 256, 2, 4167849, 6000000, 0, 0, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 39)))))
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (381300, 58972760, 19570120, 10890435580)
  | 6 => (273175, 39485425, 12089805, 6867169925)
  | 7 => (163215, 18983315, 6248515, 2639442455)
  | 14 => (294192, 43400556, 13401570, 7697591676)
  | 39 => (139552, 16067100, 4899132, 2227399468)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon false 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_14.symm | inr hi => subst hi; exact hpT_g9_1_39.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_13_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_13_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_13_14.symm | inr hi => subst hi; exact hst_g9_1_13_39.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_5 : statsWU 270 79 42 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_42
private theorem hst_g9_1_14_36 : statsWU 291 91 46 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_46
private theorem hst_g9_1_14_51 : statsWU 286 84 42 = (453005, 74008074, 24725043, 14426319572) := groupStats_286_84_42
private def ivs_g9_1_14 : List AQInterval := [⟨36, 275, 4, 1819385, 2355365, 12644715753, 11323727802, 0⟩, ⟨5, 249, 3, 2355366, 2695013, 37277270676, 36009454447, 0⟩, ⟨5, 256, 3, 2695014, 3139676, 0, 0, 0⟩, ⟨51, 275, 3, 3139677, 3606977, 15153521043, 14117585284, 0⟩, ⟨36, 288, 3, 3606978, 4181481, 14118369580, 13121784028, 0⟩, ⟨5, 258, 2, 4181482, 6000000, 0, 0, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379660, 58528320, 19484020, 10769992340)
  | 36 => (532933, 89276547, 31463586, 17749724887)
  | 51 => (453005, 74008074, 24725043, 14426319572)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon false 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_14_36.symm | inr hi => subst hi; exact hst_g9_1_14_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_5 : statsWU 269 79 42 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_42
private theorem hst_g9_1_15_36 : statsWU 290 91 46 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_46
private theorem hst_g9_1_15_51 : statsWU 285 84 42 = (451156, 73479260, 24621800, 14275078768) := groupStats_285_84_42
private def ivs_g9_1_15 : List AQInterval := [⟨36, 278, 4, 1950456, 2423813, 0, 0, 0⟩, ⟨5, 251, 3, 2423814, 2784427, 41790564203, 40056442357, 0⟩, ⟨5, 258, 3, 2784428, 3226968, 629495857, 0, 0⟩, ⟨51, 277, 3, 3226969, 3706568, 12982903636, 11843822085, 0⟩, ⟨36, 290, 3, 3706569, 4277076, 9105166056, 8096710438, 0⟩, ⟨5, 259, 2, 4277077, 6000000, 0, 0, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378020, 58085520, 19397920, 10650436340)
  | 36 => (530771, 88647405, 31332785, 17566644565)
  | 51 => (451156, 73479260, 24621800, 14275078768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon false 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_15_36.symm | inr hi => subst hi; exact hst_g9_1_15_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_5 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_42
private theorem hst_g9_1_16_7 : statsWU 201 59 30 = (160425, 18416945, 6139240, 2524467485) := groupStats_201_59_30
private theorem hst_g9_1_16_13 : statsWU 201 71 35 = (221778, 26077452, 10164936, 3603120162) := groupStats_201_71_35
private theorem hst_g9_1_16_14 : statsWU 258 70 35 = (290304, 42389676, 13220760, 7434760284) := groupStats_258_70_35
private def ivs_g9_1_16 : List AQInterval := [⟨14, 243, 3, 2081527, 2744510, 6714229876, 6030527981, 0⟩, ⟨5, 257, 3, 2744511, 3172224, 1910312417, 1186110158, 0⟩, ⟨7, 196, 2, 3172225, 3702612, 13148986804, 12877174996, 0⟩, ⟨13, 202, 2, 3702613, 4401199, 20768324407, 20359219805, 0⟩, ⟨5, 229, 1, 4401200, 6000000, 299958623555, 299646255301, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14))))
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376380, 57644360, 19311820, 10531764300)
  | 7 => (160425, 18416945, 6139240, 2524467485)
  | 13 => (221778, 26077452, 10164936, 3603120162)
  | 14 => (290304, 42389676, 13220760, 7434760284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon false 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_16_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_16_13.symm | inr hi => subst hi; exact hst_g9_1_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_5 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_42
private theorem hst_g9_1_17_7 : statsWU 200 59 30 = (159495, 18230015, 6102815, 2486894555) := groupStats_200_59_30
private theorem hst_g9_1_17_13 : statsWU 200 71 35 = (220446, 25809720, 10102110, 3549306030) := groupStats_200_71_35
private theorem hst_g9_1_17_14 : statsWU 257 70 35 = (289008, 42055308, 13160490, 7348493340) := groupStats_257_70_35
private theorem hst_g9_1_17_36 : statsWU 288 91 46 = (526447, 87395607, 31071183, 17204247963) := groupStats_288_91_46
private def ivs_g9_1_17 : List AQInterval := [⟨14, 246, 3, 2212598, 2848796, 2157769015, 1605158320, 0⟩, ⟨5, 259, 3, 2848797, 3256686, 0, 0, 0⟩, ⟨7, 197, 2, 3256687, 3785315, 9533892479, 9232027957, 0⟩, ⟨13, 203, 2, 3785316, 4511689, 12762188596, 12438001886, 0⟩, ⟨36, 275, 2, 4511690, 5973958, 112408410398, 111684548957, 0⟩, ⟨5, 262, 2, 5973959, 6000000, 0, 0, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14) || ((i == 36)))))
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374740, 57204840, 19225720, 10413972940)
  | 7 => (159495, 18230015, 6102815, 2486894555)
  | 13 => (220446, 25809720, 10102110, 3549306030)
  | 14 => (289008, 42055308, 13160490, 7348493340)
  | 36 => (526447, 87395607, 31071183, 17204247963)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon false 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_14.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_17_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_17_14.symm | inr hi => subst hi; exact hst_g9_1_17_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_0 : statsWU 173 62 31 = (146432, 14848768, 5854288, 1767673600) := groupStats_173_62_31
private theorem hst_g9_1_18_5 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_42
private theorem hst_g9_1_18_7 : statsWU 199 59 30 = (158565, 18044015, 6066390, 2449694555) := groupStats_199_59_30
private theorem hst_g9_1_18_13 : statsWU 199 71 35 = (219114, 25543320, 10039284, 3496026030) := groupStats_199_71_35
private theorem hst_g9_1_18_14 : statsWU 256 70 35 = (287712, 41722236, 13100220, 7262893836) := groupStats_256_70_35
private def ivs_g9_1_18 : List AQInterval := [⟨14, 248, 3, 2343669, 2884080, 0, 0, 0⟩, ⟨5, 260, 3, 2884081, 3282424, 3622595858, 2887736778, 0⟩, ⟨7, 197, 2, 3282425, 3792098, 7099887145, 6780968770, 0⟩, ⟨13, 203, 2, 3792099, 4491959, 14208017910, 13882871224, 0⟩, ⟨0, 164, 1, 4491960, 6000000, 66554399487, 66455244582, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 7) || ((i == 13) || ((i == 14)))))
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146432, 14848768, 5854288, 1767673600)
  | 5 => (373100, 56766960, 19139620, 10297058980)
  | 7 => (158565, 18044015, 6066390, 2449694555)
  | 13 => (219114, 25543320, 10039284, 3496026030)
  | 14 => (287712, 41722236, 13100220, 7262893836)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon false 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_18_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_18_13.symm | inr hi => subst hi; exact hst_g9_1_18_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_5 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_42
private theorem hst_g9_1_19_7 : statsWU 198 59 30 = (157635, 17858945, 6029965, 2412865625) := groupStats_198_59_30
private theorem hst_g9_1_19_13 : statsWU 198 71 35 = (217782, 25278252, 9976458, 3443277498) := groupStats_198_71_35
private theorem hst_g9_1_19_19 : statsWU 248 75 37 = (313443, 44561023, 15253979, 7542056327) := groupStats_248_75_37
private theorem hst_g9_1_19_54 : statsWU 255 82 42 = (379260, 55871319, 20152853, 9747228519) := groupStats_255_82_42
private def ivs_g9_1_19 : List AQInterval := [⟨19, 244, 3, 2474740, 2984760, 18856870495, 18075727278, 0⟩, ⟨54, 253, 3, 2984761, 3332365, 0, 0, 0⟩, ⟨7, 197, 2, 3332366, 3803012, 2500073603, 2284620689, 0⟩, ⟨13, 203, 2, 3803013, 4475568, 14806387571, 14479994979, 0⟩, ⟨13, 214, 2, 4475569, 5311631, 0, 0, 0⟩, ⟨5, 264, 2, 5311632, 6000000, 0, 0, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 19) || ((i == 54)))))
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371460, 56330720, 19053520, 10181019140)
  | 7 => (157635, 17858945, 6029965, 2412865625)
  | 13 => (217782, 25278252, 9976458, 3443277498)
  | 19 => (313443, 44561023, 15253979, 7542056327)
  | 54 => (379260, 55871319, 20152853, 9747228519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon false 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_19.symm | inr hi => subst hi; exact hpT_g9_1_54.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_19_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_19_19.symm | inr hi => subst hi; exact hst_g9_1_19_54.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_5 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_42
private theorem hst_g9_1_20_7 : statsWU 197 59 30 = (156705, 17674805, 5993540, 2376405905) := groupStats_197_59_30
private theorem hst_g9_1_20_20 : statsWU 203 74 37 = (241148, 28764119, 11510219, 4020283359) := groupStats_203_74_37
private theorem hst_g9_1_20_36 : statsWU 285 91 46 = (519961, 85534125, 30678780, 16669998305) := groupStats_285_91_46
private theorem hst_g9_1_20_51 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) := groupStats_280_84_42
private def ivs_g9_1_20 : List AQInterval := [⟨5, 259, 3, 2605811, 3145822, 24346955933, 23460068164, 0⟩, ⟨51, 275, 3, 3145823, 3531574, 33279923407, 31142074128, 0⟩, ⟨7, 200, 2, 3531575, 4013501, 0, 0, 0⟩, ⟨20, 211, 2, 4013502, 4815187, 19188850251, 18819257149, 0⟩, ⟨36, 278, 2, 4815188, 5649192, 178420632194, 177517374981, 0⟩, ⟨5, 265, 2, 5649193, 6000000, 0, 0, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | 7 => (156705, 17674805, 5993540, 2376405905)
  | 20 => (241148, 28764119, 11510219, 4020283359)
  | 36 => (519961, 85534125, 30678780, 16669998305)
  | 51 => (441911, 70862925, 24105585, 13534637473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon false 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_20_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_20_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_20_36.symm | inr hi => subst hi; exact hst_g9_1_20_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_5 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_42
private theorem hst_g9_1_21_20 : statsWU 202 74 37 = (239704, 28470987, 11439216, 3960777563) := groupStats_202_74_37
private theorem hst_g9_1_21_36 : statsWU 284 91 46 = (517799, 84917955, 30547979, 16494389855) := groupStats_284_91_46
private theorem hst_g9_1_21_51 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_42
private def ivs_g9_1_21 : List AQInterval := [⟨5, 261, 3, 2736882, 3281383, 6973159467, 6247644087, 0⟩, ⟨51, 277, 3, 3281384, 3680322, 5453701924, 4602498377, 0⟩, ⟨36, 289, 3, 3680323, 4165416, 23969757889, 22197847211, 0⟩, ⟨20, 213, 2, 4165417, 5040282, 3087369428, 2725098747, 0⟩, ⟨36, 281, 2, 5040283, 6000000, 133185272241, 132491290253, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | 20 => (239704, 28470987, 11439216, 3960777563)
  | 36 => (517799, 84917955, 30547979, 16494389855)
  | 51 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon false 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_21_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_21_36.symm | inr hi => subst hi; exact hst_g9_1_21_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_5 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_42
private theorem hst_g9_1_22_13 : statsWU 195 71 35 = (213786, 24491040, 9787980, 3288194070) := groupStats_195_71_35
private theorem hst_g9_1_22_20 : statsWU 201 74 37 = (238260, 28179299, 11368213, 3901856587) := groupStats_201_74_37
private theorem hst_g9_1_22_36 : statsWU 283 91 46 = (515637, 84303947, 30417178, 16320011583) := groupStats_283_91_46
private theorem hst_g9_1_22_51 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) := groupStats_278_84_42
private def ivs_g9_1_22 : List AQInterval := [⟨5, 264, 3, 2867953, 3376094, 502542839, 0, 0⟩, ⟨51, 279, 3, 3376095, 3776606, 1767443330, 906135811, 0⟩, ⟨13, 202, 2, 3776607, 4271134, 26676085624, 26213158389, 0⟩, ⟨20, 215, 2, 4271135, 5167223, 3771268796, 3462692283, 0⟩, ⟨36, 281, 2, 5167224, 6000000, 109251073597, 108572104380, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | 13 => (213786, 24491040, 9787980, 3288194070)
  | 20 => (238260, 28179299, 11368213, 3901856587)
  | 36 => (515637, 84303947, 30417178, 16320011583)
  | 51 => (438213, 69829334, 23899099, 13245747864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon false 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_22_36.symm | inr hi => subst hi; exact hst_g9_1_22_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_13 : statsWU 194 71 35 = (212454, 24231300, 9725154, 3237544770) := groupStats_194_71_35
private theorem hst_g9_1_23_36 : statsWU 282 91 46 = (513475, 83692101, 30286377, 16146859165) := groupStats_282_91_46
private theorem hst_g9_1_23_51 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private theorem hst_g9_1_23_54 : statsWU 251 82 42 = (372204, 54082623, 19768273, 9293785263) := groupStats_251_82_42
private def ivs_g9_1_23 : List AQInterval := [⟨54, 258, 3, 2999024, 3461205, 4675105547, 3935598948, 0⟩, ⟨51, 281, 3, 3461206, 3856191, 3083625099, 2206151306, 0⟩, ⟨13, 203, 2, 3856192, 4406733, 16447928365, 16114386617, 0⟩, ⟨13, 213, 2, 4406734, 5207339, 0, 0, 0⟩, ⟨36, 282, 2, 5207340, 6000000, 128703295026, 127910266959, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 13) || ((i == 36) || ((i == 51) || ((i == 54))))
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (212454, 24231300, 9725154, 3237544770)
  | 36 => (513475, 83692101, 30286377, 16146859165)
  | 51 => (436364, 69315312, 23795856, 13102849748)
  | 54 => (372204, 54082623, 19768273, 9293785263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon false 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_51.symm | inr hi => subst hi; exact hpT_g9_1_54.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_23_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_23_51.symm | inr hi => subst hi; exact hst_g9_1_23_54.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_5 : statsWU 260 79 42 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_42
private theorem hst_g9_1_24_13 : statsWU 193 71 35 = (211122, 23972892, 9662328, 3187413618) := groupStats_193_71_35
private theorem hst_g9_1_24_36 : statsWU 281 91 46 = (511313, 83082417, 30155576, 15974928277) := groupStats_281_91_46
private theorem hst_g9_1_24_51 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g9_1_24 : List AQInterval := [⟨51, 277, 3, 3130095, 3599873, 31294377995, 30125932295, 0⟩, ⟨36, 287, 3, 3599874, 4040399, 29191536975, 27821032488, 0⟩, ⟨13, 206, 2, 4040400, 4716814, 1774775940, 1501700710, 0⟩, ⟨13, 217, 2, 4716815, 5396637, 0, 0, 0⟩, ⟨5, 268, 2, 5396638, 6000000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36) || ((i == 51))))
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363260, 54174120, 18623020, 9613816940)
  | 13 => (211122, 23972892, 9662328, 3187413618)
  | 36 => (511313, 83082417, 30155576, 15974928277)
  | 51 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon false 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_24_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_24_36.symm | inr hi => subst hi; exact hst_g9_1_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_5 : statsWU 259 79 42 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_42
private theorem hst_g9_1_25_20 : statsWU 198 74 37 = (233928, 27312899, 11155204, 3728573699) := groupStats_198_74_37
private theorem hst_g9_1_25_36 : statsWU 280 91 46 = (509151, 82474895, 30024775, 15804214595) := groupStats_280_91_46
private theorem hst_g9_1_25_51 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private def ivs_g9_1_25 : List AQInterval := [⟨51, 280, 3, 3261166, 3759745, 17154818531, 15946147170, 0⟩, ⟨36, 290, 3, 3759746, 4229739, 3570506366, 2553379728, 0⟩, ⟨20, 213, 2, 4229740, 5009290, 0, 0, 0⟩, ⟨5, 265, 2, 5009291, 5557719, 60138095691, 59197531860, 0⟩, ⟨5, 268, 2, 5557720, 6000000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (361620, 53747720, 18536920, 9502952940)
  | 20 => (233928, 27312899, 11155204, 3728573699)
  | 36 => (509151, 82474895, 30024775, 15804214595)
  | 51 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon false 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_25_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_25_36.symm | inr hi => subst hi; exact hst_g9_1_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_5 : statsWU 258 79 42 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_42
private theorem hst_g9_1_26_20 : statsWU 197 74 37 = (232484, 27026987, 11084201, 3671963123) := groupStats_197_74_37
private theorem hst_g9_1_26_36 : statsWU 279 91 46 = (506989, 81869535, 29893974, 15634713795) := groupStats_279_91_46
private theorem hst_g9_1_26_51 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private def ivs_g9_1_26 : List AQInterval := [⟨51, 283, 3, 3392237, 3897398, 6146071417, 5288714197, 0⟩, ⟨36, 293, 3, 3897399, 4362471, 0, 0, 0⟩, ⟨20, 216, 2, 4362472, 5160066, 7831372910, 7381921801, 0⟩, ⟨5, 267, 2, 5160067, 5818501, 37277164599, 36401922490, 0⟩, ⟨5, 268, 2, 5818502, 6000000, 0, 0, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359980, 53322960, 18450820, 9392940100)
  | 20 => (232484, 27026987, 11084201, 3671963123)
  | 36 => (506989, 81869535, 29893974, 15634713795)
  | 51 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon false 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_26_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_26_36.symm | inr hi => subst hi; exact hst_g9_1_26_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_5 : statsWU 257 79 42 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_42
private theorem hst_g9_1_27_13 : statsWU 190 71 35 = (207126, 23205660, 9473850, 3040102410) := groupStats_190_71_35
private theorem hst_g9_1_27_20 : statsWU 196 74 37 = (231040, 26742519, 11013198, 3615922927) := groupStats_196_74_37
private theorem hst_g9_1_27_36 : statsWU 278 91 46 = (504827, 81266337, 29763173, 15466421553) := groupStats_278_91_46
private def ivs_g9_1_27 : List AQInterval := [⟨36, 289, 3, 3523308, 4075449, 39464884433, 38217866986, 0⟩, ⟨13, 206, 2, 4075450, 4646988, 5468939177, 5197824019, 0⟩, ⟨20, 220, 2, 4646989, 5443746, 0, 0, 0⟩, ⟨5, 268, 2, 5443747, 6000000, 0, 0, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36))))
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358340, 52899840, 18364720, 9283775140)
  | 13 => (207126, 23205660, 9473850, 3040102410)
  | 20 => (231040, 26742519, 11013198, 3615922927)
  | 36 => (504827, 81266337, 29763173, 15466421553)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon false 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_27_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_27_20.symm | inr hi => subst hi; exact hst_g9_1_27_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_5 : statsWU 256 79 42 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_42
private theorem hst_g9_1_28_20 : statsWU 195 74 37 = (229596, 26459495, 10942195, 3560450223) := groupStats_195_74_37
private theorem hst_g9_1_28_36 : statsWU 277 91 46 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_46
private theorem hst_g9_1_28_58 : statsWU 246 82 41 = (363384, 51886443, 19287548, 8746918803) := groupStats_246_82_41
private def ivs_g9_1_28 : List AQInterval := [⟨36, 292, 3, 3654379, 4254970, 18430369822, 17427209537, 0⟩, ⟨20, 213, 2, 4254971, 4954267, 2575511930, 2276374797, 0⟩, ⟨58, 257, 2, 4954268, 5524003, 61019139830, 60180659175, 0⟩, ⟨5, 268, 2, 5524004, 6000000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 58))))
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356700, 52478360, 18278620, 9175454780)
  | 20 => (229596, 26459495, 10942195, 3560450223)
  | 36 => (502665, 80665301, 29632372, 15299333545)
  | 58 => (363384, 51886443, 19287548, 8746918803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon false 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_36.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_28_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_28_36.symm | inr hi => subst hi; exact hst_g9_1_28_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_29_5 : statsWU 255 79 42 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_42
private theorem hst_g9_1_29_20 : statsWU 194 74 37 = (228152, 26177915, 10871192, 3505542123) := groupStats_194_74_37
private theorem hst_g9_1_29_36 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_46
private def ivs_g9_1_29 : List AQInterval := [⟨36, 295, 3, 3785450, 4406196, 2656399246, 1653159757, 0⟩, ⟨20, 216, 2, 4406197, 5155469, 1983223024, 1679376782, 0⟩, ⟨5, 266, 2, 5155470, 5728861, 33891267804, 33149951380, 0⟩, ⟨5, 269, 2, 5728862, 6000000, 0, 0, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (355060, 52058520, 18192520, 9067975740)
  | 20 => (228152, 26177915, 10871192, 3505542123)
  | 36 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_29 : checkProfileCanon false 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_29_20.symm | inr hi => subst hi; exact hst_g9_1_29_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_30_5 : statsWU 254 79 42 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_42
private theorem hst_g9_1_30_20 : statsWU 193 74 37 = (226708, 25897779, 10800189, 3451195739) := groupStats_193_74_37
private theorem hst_g9_1_30_36 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_46
private def ivs_g9_1_30 : List AQInterval := [⟨36, 298, 3, 3916521, 4476480, 0, 0, 0⟩, ⟨20, 217, 2, 4476481, 5214490, 0, 0, 0⟩, ⟨5, 267, 2, 5214491, 5814272, 30623961292, 29978492525, 0⟩, ⟨5, 269, 2, 5814273, 6000000, 0, 0, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353420, 51640320, 18106420, 8961334740)
  | 20 => (226708, 25897779, 10800189, 3451195739)
  | 36 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_30 : checkProfileCanon false 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_30_20.symm | inr hi => subst hi; exact hst_g9_1_30_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_31_5 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_42
private theorem hst_g9_1_31_20 : statsWU 192 74 37 = (225264, 25619087, 10729186, 3397408183) := groupStats_192_74_37
private theorem hst_g9_1_31_36 : statsWU 274 91 46 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_46
private def ivs_g9_1_31 : List AQInterval := [⟨36, 298, 3, 4047592, 4455226, 0, 0, 0⟩, ⟨20, 217, 2, 4455227, 5179937, 2922997639, 2621167338, 0⟩, ⟨5, 267, 2, 5179938, 5719377, 47706053663, 46787908391, 0⟩, ⟨5, 269, 2, 5719378, 6000000, 0, 0, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 20 => (225264, 25619087, 10729186, 3397408183)
  | 36 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_31 : checkProfileCanon false 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_31_20.symm | inr hi => subst hi; exact hst_g9_1_31_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_32_5 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_42
private theorem hst_g9_1_32_13 : statsWU 185 71 35 = (200466, 21953580, 9159720, 2804698050) := groupStats_185_71_35
private theorem hst_g9_1_32_20 : statsWU 191 74 37 = (223820, 25341839, 10658183, 3344176567) := groupStats_191_74_37
private def ivs_g9_1_32 : List AQInterval := [⟨13, 209, 2, 4178663, 4747188, 5928438771, 5663738602, 0⟩, ⟨20, 221, 2, 4747189, 5407853, 0, 0, 0⟩, ⟨5, 269, 2, 5407854, 6000000, 7167751319, 6601286850, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20)))
private def pSt_g9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 13 => (200466, 21953580, 9159720, 2804698050)
  | 20 => (223820, 25341839, 10658183, 3344176567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_32 : checkProfileCanon false 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => subst hi; exact hpT_g9_1_20.symm)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_32_13.symm | inr hi => subst hi; exact hst_g9_1_32_20.symm)
    (by decide +kernel)

private theorem hst_g9_1_33_5 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_42
private theorem hst_g9_1_33_20 : statsWU 190 74 37 = (222376, 25066035, 10587180, 3291498003) := groupStats_190_74_37
private theorem hst_g9_1_33_58 : statsWU 241 82 41 = (354564, 49734363, 18806823, 8221793643) := groupStats_241_82_41
private def ivs_g9_1_33 : List AQInterval := [⟨20, 216, 2, 4309734, 5032367, 7842762218, 7433991116, 0⟩, ⟨58, 258, 2, 5032368, 5612450, 54150402753, 53137377795, 0⟩, ⟨5, 269, 2, 5612451, 6000000, 0, 0, 0⟩]
private def mask_g9_1_33 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 20 => (222376, 25066035, 10587180, 3291498003)
  | 58 => (354564, 49734363, 18806823, 8221793643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_33 : checkProfileCanon false 33 9 1 ivs_g9_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_33) (mask := mask_g9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_33_20.symm | inr hi => subst hi; exact hst_g9_1_33_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_34_5 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_42
private theorem hst_g9_1_34_20 : statsWU 189 74 37 = (220932, 24791675, 10516177, 3239369603) := groupStats_189_74_37
private def ivs_g9_1_34 : List AQInterval := [⟨20, 219, 2, 4440805, 5249902, 420737335, 117579797, 0⟩, ⟨5, 267, 2, 5249903, 5772936, 31317656754, 30652888097, 0⟩, ⟨5, 269, 2, 5772937, 6000000, 0, 0, 0⟩]
private def mask_g9_1_34 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346860, 49983920, 17762020, 8543085540)
  | 20 => (220932, 24791675, 10516177, 3239369603)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_34 : checkProfileCanon false 34 9 1 ivs_g9_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_34) (mask := mask_g9_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_20.symm)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_34_5.symm | inr hi => subst hi; exact hst_g9_1_34_20.symm)
    (by decide +kernel)

private theorem hst_g9_1_35_5 : statsWU 249 79 42 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_42
private theorem hst_g9_1_35_20 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) := groupStats_188_74_37
private def ivs_g9_1_35 : List AQInterval := [⟨20, 222, 2, 4571876, 5360724, 0, 0, 0⟩, ⟨5, 269, 2, 5360725, 5927471, 27761671813, 26981904292, 0⟩, ⟨5, 269, 2, 5927472, 6000000, 0, 0, 0⟩]
private def mask_g9_1_35 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345220, 49573920, 17675920, 8440585540)
  | 20 => (219488, 24518759, 10445174, 3187788479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_35 : checkProfileCanon false 35 9 1 ivs_g9_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_35) (mask := mask_g9_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_20.symm)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_35_5.symm | inr hi => subst hi; exact hst_g9_1_35_20.symm)
    (by decide +kernel)

private theorem hst_g9_1_36_5 : statsWU 248 79 42 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_42
private theorem hst_g9_1_36_20 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) := groupStats_187_74_37
private def ivs_g9_1_36 : List AQInterval := [⟨20, 223, 2, 4702947, 5331499, 0, 0, 0⟩, ⟨5, 268, 2, 5331500, 5847755, 26399056096, 25662837553, 0⟩, ⟨5, 269, 2, 5847756, 6000000, 0, 0, 0⟩]
private def mask_g9_1_36 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (218044, 24247287, 10374171, 3136751743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_36 : checkProfileCanon false 36 9 1 ivs_g9_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_36) (mask := mask_g9_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_20.symm)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_36_5.symm | inr hi => subst hi; exact hst_g9_1_36_20.symm)
    (by decide +kernel)

private theorem hst_g9_1_37_5 : statsWU 247 79 42 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_42
private theorem hst_g9_1_37_20 : statsWU 186 74 37 = (216600, 23977259, 10303168, 3086256507) := groupStats_186_74_37
private theorem hst_g9_1_37_58 : statsWU 237 82 41 = (347508, 48044451, 18422243, 7817050899) := groupStats_237_82_41
private def ivs_g9_1_37 : List AQInterval := [⟨20, 222, 2, 4834018, 5228393, 0, 0, 0⟩, ⟨58, 261, 2, 5228394, 5918585, 33719051473, 33057103785, 0⟩, ⟨5, 269, 2, 5918586, 6000000, 0, 0, 0⟩]
private def mask_g9_1_37 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 20 => (216600, 23977259, 10303168, 3086256507)
  | 58 => (347508, 48044451, 18422243, 7817050899)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_37 : checkProfileCanon false 37 9 1 ivs_g9_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_37) (mask := mask_g9_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_37_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_37_20.symm | inr hi => subst hi; exact hst_g9_1_37_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_38_5 : statsWU 246 79 42 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_42
private theorem hst_g9_1_38_54 : statsWU 236 82 42 = (345744, 47626383, 18326098, 7717968783) := groupStats_236_82_42
private def ivs_g9_1_38 : List AQInterval := [⟨54, 256, 2, 4965089, 5446825, 56879110654, 54783179135, 0⟩, ⟨5, 270, 2, 5446826, 5998053, 22892490896, 22307612782, 0⟩, ⟨5, 270, 2, 5998054, 6000000, 0, 0, 0⟩]
private def mask_g9_1_38 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g9_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 54 => (345744, 47626383, 18326098, 7717968783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_38 : checkProfileCanon false 38 9 1 ivs_g9_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_38) (mask := mask_g9_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_54.symm)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_38_5.symm | inr hi => subst hi; exact hst_g9_1_38_54.symm)
    (by decide +kernel)

private theorem hst_g9_1_39_5 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_42
private theorem hst_g9_1_39_58 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) := groupStats_235_82_41
private def ivs_g9_1_39 : List AQInterval := [⟨58, 259, 2, 5096160, 5684832, 49162555565, 48467989703, 0⟩, ⟨5, 270, 2, 5684833, 6000000, 0, 0, 0⟩]
private def mask_g9_1_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (343980, 47210079, 18229953, 7619721039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_39 : checkProfileCanon false 39 9 1 ivs_g9_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_39) (mask := mask_g9_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_39_5.symm | inr hi => subst hi; exact hst_g9_1_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_40_5 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_42
private theorem hst_g9_1_40_58 : statsWU 234 82 41 = (342216, 46795539, 18133808, 7522304139) := groupStats_234_82_41
private def ivs_g9_1_40 : List AQInterval := [⟨58, 262, 2, 5227231, 5958001, 37771305430, 37106049620, 0⟩, ⟨5, 270, 2, 5958002, 6000000, 0, 0, 0⟩]
private def mask_g9_1_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337020, 47548520, 17245420, 7940295340)
  | 58 => (342216, 46795539, 18133808, 7522304139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_40 : checkProfileCanon false 40 9 1 ivs_g9_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_40) (mask := mask_g9_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_40_5.symm | inr hi => subst hi; exact hst_g9_1_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_41_5 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_42
private def ivs_g9_1_41 : List AQInterval := [⟨5, 268, 2, 5358302, 5698457, 41286344369, 33921917060, 0⟩, ⟨5, 270, 2, 5698458, 6000000, 0, 0, 0⟩]
private def mask_g9_1_41 (i : Nat) : Bool := (i == 5)
private def pSt_g9_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_41 : checkProfileCanon false 41 9 1 ivs_g9_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_41) (mask := mask_g9_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_5.symm)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_41_5.symm)
    (by decide +kernel)

theorem groupLo_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g9_1_8, hpr_g9_1_8⟩
  | 9 => exact ⟨ivs_g9_1_9, hpr_g9_1_9⟩
  | 10 => exact ⟨ivs_g9_1_10, hpr_g9_1_10⟩
  | 11 => exact ⟨ivs_g9_1_11, hpr_g9_1_11⟩
  | 12 => exact ⟨ivs_g9_1_12, hpr_g9_1_12⟩
  | 13 => exact ⟨ivs_g9_1_13, hpr_g9_1_13⟩
  | 14 => exact ⟨ivs_g9_1_14, hpr_g9_1_14⟩
  | 15 => exact ⟨ivs_g9_1_15, hpr_g9_1_15⟩
  | 16 => exact ⟨ivs_g9_1_16, hpr_g9_1_16⟩
  | 17 => exact ⟨ivs_g9_1_17, hpr_g9_1_17⟩
  | 18 => exact ⟨ivs_g9_1_18, hpr_g9_1_18⟩
  | 19 => exact ⟨ivs_g9_1_19, hpr_g9_1_19⟩
  | 20 => exact ⟨ivs_g9_1_20, hpr_g9_1_20⟩
  | 21 => exact ⟨ivs_g9_1_21, hpr_g9_1_21⟩
  | 22 => exact ⟨ivs_g9_1_22, hpr_g9_1_22⟩
  | 23 => exact ⟨ivs_g9_1_23, hpr_g9_1_23⟩
  | 24 => exact ⟨ivs_g9_1_24, hpr_g9_1_24⟩
  | 25 => exact ⟨ivs_g9_1_25, hpr_g9_1_25⟩
  | 26 => exact ⟨ivs_g9_1_26, hpr_g9_1_26⟩
  | 27 => exact ⟨ivs_g9_1_27, hpr_g9_1_27⟩
  | 28 => exact ⟨ivs_g9_1_28, hpr_g9_1_28⟩
  | 29 => exact ⟨ivs_g9_1_29, hpr_g9_1_29⟩
  | 30 => exact ⟨ivs_g9_1_30, hpr_g9_1_30⟩
  | 31 => exact ⟨ivs_g9_1_31, hpr_g9_1_31⟩
  | 32 => exact ⟨ivs_g9_1_32, hpr_g9_1_32⟩
  | 33 => exact ⟨ivs_g9_1_33, hpr_g9_1_33⟩
  | 34 => exact ⟨ivs_g9_1_34, hpr_g9_1_34⟩
  | 35 => exact ⟨ivs_g9_1_35, hpr_g9_1_35⟩
  | 36 => exact ⟨ivs_g9_1_36, hpr_g9_1_36⟩
  | 37 => exact ⟨ivs_g9_1_37, hpr_g9_1_37⟩
  | 38 => exact ⟨ivs_g9_1_38, hpr_g9_1_38⟩
  | 39 => exact ⟨ivs_g9_1_39, hpr_g9_1_39⟩
  | 40 => exact ⟨ivs_g9_1_40, hpr_g9_1_40⟩
  | 41 => exact ⟨ivs_g9_1_41, hpr_g9_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
