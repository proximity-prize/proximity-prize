import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g7_1_0 := baseRank_64_31
private abbrev pT_g7_1_0 := tailRank_64_31
private theorem hpT_g7_1_0 : buildWUTables 64 31 = (pB_g7_1_0, pT_g7_1_0) := rank_eq_64_31
private abbrev pB_g7_1_1 := baseRank_66_35
private abbrev pT_g7_1_1 := tailRank_66_35
private theorem hpT_g7_1_1 : buildWUTables 66 35 = (pB_g7_1_1, pT_g7_1_1) := rank_eq_66_35
private abbrev pB_g7_1_4 := baseRank_67_35
private abbrev pT_g7_1_4 := tailRank_67_35
private theorem hpT_g7_1_4 : buildWUTables 67 35 = (pB_g7_1_4, pT_g7_1_4) := rank_eq_67_35
private abbrev pB_g7_1_5 := baseRank_81_42
private abbrev pT_g7_1_5 := tailRank_81_42
private theorem hpT_g7_1_5 : buildWUTables 81 42 = (pB_g7_1_5, pT_g7_1_5) := rank_eq_81_42
private abbrev pB_g7_1_6 := baseRank_70_37
private abbrev pT_g7_1_6 := tailRank_70_37
private theorem hpT_g7_1_6 : buildWUTables 70 37 = (pB_g7_1_6, pT_g7_1_6) := rank_eq_70_37
private abbrev pB_g7_1_7 := baseRank_61_30
private abbrev pT_g7_1_7 := tailRank_61_30
private theorem hpT_g7_1_7 : buildWUTables 61 30 = (pB_g7_1_7, pT_g7_1_7) := rank_eq_61_30
private abbrev pB_g7_1_11 := baseRank_111_56
private abbrev pT_g7_1_11 := tailRank_111_56
private theorem hpT_g7_1_11 : buildWUTables 111 56 = (pB_g7_1_11, pT_g7_1_11) := rank_eq_111_56
private abbrev pB_g7_1_12 := baseRank_111_56
private abbrev pT_g7_1_12 := tailRank_111_56
private theorem hpT_g7_1_12 : buildWUTables 111 56 = (pB_g7_1_12, pT_g7_1_12) := rank_eq_111_56
private abbrev pB_g7_1_13 := baseRank_73_35
private abbrev pT_g7_1_13 := tailRank_73_35
private theorem hpT_g7_1_13 : buildWUTables 73 35 = (pB_g7_1_13, pT_g7_1_13) := rank_eq_73_35
private abbrev pB_g7_1_14 := baseRank_72_35
private abbrev pT_g7_1_14 := tailRank_72_35
private theorem hpT_g7_1_14 : buildWUTables 72 35 = (pB_g7_1_14, pT_g7_1_14) := rank_eq_72_35
private abbrev pB_g7_1_17 := baseRank_62_30
private abbrev pT_g7_1_17 := tailRank_62_30
private theorem hpT_g7_1_17 : buildWUTables 62 30 = (pB_g7_1_17, pT_g7_1_17) := rank_eq_62_30
private abbrev pB_g7_1_18 := baseRank_59_29
private abbrev pT_g7_1_18 := tailRank_59_29
private theorem hpT_g7_1_18 : buildWUTables 59 29 = (pB_g7_1_18, pT_g7_1_18) := rank_eq_59_29
private abbrev pB_g7_1_19 := baseRank_77_37
private abbrev pT_g7_1_19 := tailRank_77_37
private theorem hpT_g7_1_19 : buildWUTables 77 37 = (pB_g7_1_19, pT_g7_1_19) := rank_eq_77_37
private abbrev pB_g7_1_20 := baseRank_76_37
private abbrev pT_g7_1_20 := tailRank_76_37
private theorem hpT_g7_1_20 : buildWUTables 76 37 = (pB_g7_1_20, pT_g7_1_20) := rank_eq_76_37
private abbrev pB_g7_1_36 := baseRank_93_46
private abbrev pT_g7_1_36 := tailRank_93_46
private theorem hpT_g7_1_36 : buildWUTables 93 46 = (pB_g7_1_36, pT_g7_1_36) := rank_eq_93_46
private abbrev pB_g7_1_51 := baseRank_86_42
private abbrev pT_g7_1_51 := tailRank_86_42
private theorem hpT_g7_1_51 : buildWUTables 86 42 = (pB_g7_1_51, pT_g7_1_51) := rank_eq_86_42
private abbrev pB_g7_1_54 := baseRank_84_42
private abbrev pT_g7_1_54 := tailRank_84_42
private theorem hpT_g7_1_54 : buildWUTables 84 42 = (pB_g7_1_54, pT_g7_1_54) := rank_eq_84_42
private abbrev pB_g7_1_55 := baseRank_64_30
private abbrev pT_g7_1_55 := tailRank_64_30
private theorem hpT_g7_1_55 : buildWUTables 64 30 = (pB_g7_1_55, pT_g7_1_55) := rank_eq_64_30
private abbrev pB_g7_1_58 := baseRank_84_41
private abbrev pT_g7_1_58 := tailRank_84_41
private theorem hpT_g7_1_58 : buildWUTables 84 41 = (pB_g7_1_58, pT_g7_1_58) := rank_eq_84_41
private def pTbl_g7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_1_0, pT_g7_1_0)
  | 1 => (pB_g7_1_1, pT_g7_1_1)
  | 4 => (pB_g7_1_4, pT_g7_1_4)
  | 5 => (pB_g7_1_5, pT_g7_1_5)
  | 6 => (pB_g7_1_6, pT_g7_1_6)
  | 7 => (pB_g7_1_7, pT_g7_1_7)
  | 11 => (pB_g7_1_11, pT_g7_1_11)
  | 12 => (pB_g7_1_12, pT_g7_1_12)
  | 13 => (pB_g7_1_13, pT_g7_1_13)
  | 14 => (pB_g7_1_14, pT_g7_1_14)
  | 17 => (pB_g7_1_17, pT_g7_1_17)
  | 18 => (pB_g7_1_18, pT_g7_1_18)
  | 19 => (pB_g7_1_19, pT_g7_1_19)
  | 20 => (pB_g7_1_20, pT_g7_1_20)
  | 36 => (pB_g7_1_36, pT_g7_1_36)
  | 51 => (pB_g7_1_51, pT_g7_1_51)
  | 54 => (pB_g7_1_54, pT_g7_1_54)
  | 55 => (pB_g7_1_55, pT_g7_1_55)
  | 58 => (pB_g7_1_58, pT_g7_1_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_1_6_14 : statsWU 268 72 35 = (318744, 48293022, 14930262, 8795178546) := groupStats_268_72_35
private def ivs_g7_1_6 : List AQInterval := [⟨14, 235, 5, 776019, 1266231, 0, 0, 0⟩, ⟨14, 230, 4, 1266232, 1532089, 55291783011, 53807034802, 0⟩, ⟨14, 237, 4, 1532090, 1890978, 17503430536, 16597664627, 0⟩, ⟨14, 247, 4, 1890979, 2261630, 13226321727, 12502338959, 0⟩, ⟨14, 212, 1, 2261631, 6000000, 331743049109, 331505863849, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (318744, 48293022, 14930262, 8795178546)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_6 : checkProfileCanon false 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_6_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_7_14 : statsWU 267 72 35 = (317376, 47926398, 14864844, 8696923314) := groupStats_267_72_35
private def ivs_g7_1_7 : List AQInterval := [⟨14, 235, 5, 907090, 1250916, 0, 0, 0⟩, ⟨14, 229, 4, 1250917, 1469293, 57337608873, 55920638028, 0⟩, ⟨14, 236, 4, 1469294, 1805449, 40108407340, 38772421124, 0⟩, ⟨14, 244, 4, 1805450, 2181396, 0, 0, 0⟩, ⟨14, 253, 4, 2181397, 2450755, 0, 0, 0⟩, ⟨14, 212, 1, 2450756, 6000000, 307364037967, 307140442295, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 14)
private def pSt_g7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (317376, 47926398, 14864844, 8696923314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_7 : checkProfileCanon false 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_14.symm)
    (by intro i hi; unfold mask_g7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_7_14.symm)
    (by decide +kernel)

private theorem hst_g7_1_8_5 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_42
private theorem hst_g7_1_8_36 : statsWU 297 93 46 = (567384, 97024168, 34235176, 19688363168) := groupStats_297_93_46
private theorem hst_g7_1_8_51 : statsWU 292 86 42 = (483750, 80715945, 27024640, 16065166575) := groupStats_292_86_42
private def ivs_g7_1_8 : List AQInterval := [⟨5, 250, 5, 1038161, 1520885, 5168276043, 3988169283, 0⟩, ⟨51, 266, 5, 1520886, 1794547, 2057406437, 608983593, 0⟩, ⟨36, 276, 5, 1794548, 2007999, 5665973422, 4009584314, 0⟩, ⟨5, 255, 4, 2008000, 2302436, 18763705165, 17405872284, 0⟩, ⟨5, 263, 4, 2302437, 2634070, 0, 0, 0⟩, ⟨5, 222, 1, 2634071, 6000000, 441531738563, 441144856965, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 64200752, 21429716, 12077280292)
  | 36 => (567384, 97024168, 34235176, 19688363168)
  | 51 => (483750, 80715945, 27024640, 16065166575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_8 : checkProfileCanon false 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_8_36.symm | inr hi => subst hi; exact hst_g7_1_8_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_9_1 : statsWU 260 66 35 = (263568, 38501447, 11331826, 6791284695) := groupStats_260_66_35
private theorem hst_g7_1_9_5 : statsWU 275 81 42 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_42
private theorem hst_g7_1_9_7 : statsWU 208 61 30 = (177072, 21033872, 7007488, 2983290208) := groupStats_208_61_30
private theorem hst_g7_1_9_14 : statsWU 265 72 35 = (314640, 47197254, 14734008, 8502605754) := groupStats_265_72_35
private theorem hst_g7_1_9_17 : statsWU 230 62 30 = (204600, 26613004, 8245008, 4161047044) := groupStats_230_62_30
private def ivs_g7_1_9 : List AQInterval := [⟨1, 234, 4, 1169232, 1750996, 2212026045, 1601200846, 0⟩, ⟨14, 243, 4, 1750997, 2107024, 13509010411, 11994738997, 0⟩, ⟨7, 196, 3, 2107025, 2471992, 9666433744, 9340538596, 0⟩, ⟨17, 218, 3, 2471993, 2878586, 0, 0, 0⟩, ⟨5, 241, 2, 2878587, 6000000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 7) || ((i == 14) || ((i == 17)))))
private def pSt_g7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (263568, 38501447, 11331826, 6791284695)
  | 5 => (405531, 63725480, 21337015, 11946105220)
  | 7 => (177072, 21033872, 7007488, 2983290208)
  | 14 => (314640, 47197254, 14734008, 8502605754)
  | 17 => (204600, 26613004, 8245008, 4161047044)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_9 : checkProfileCanon false 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_14.symm | inr hi => subst hi; exact hpT_g7_1_17.symm)
    (by intro i hi; unfold mask_g7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_9_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_9_14.symm | inr hi => subst hi; exact hst_g7_1_9_17.symm)
    (by decide +kernel)

private theorem hst_g7_1_10_5 : statsWU 274 81 42 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_42
private theorem hst_g7_1_10_6 : statsWU 259 70 37 = (291600, 42725340, 13281030, 7521697260) := groupStats_259_70_37
private theorem hst_g7_1_10_7 : statsWU 207 61 30 = (176080, 20827536, 6967312, 2940372320) := groupStats_207_61_30
private theorem hst_g7_1_10_14 : statsWU 264 72 35 = (313272, 46834734, 14668590, 8406537954) := groupStats_264_72_35
private theorem hst_g7_1_10_17 : statsWU 229 62 30 = (203577, 26377714, 8202910, 4106930344) := groupStats_229_62_30
private theorem hst_g7_1_10_19 : statsWU 257 77 37 = (341981, 50324958, 17081437, 8823091104) := groupStats_257_77_37
private def ivs_g7_1_10 : List AQInterval := [⟨6, 235, 4, 1300303, 1847587, 15544504936, 14842966546, 0⟩, ⟨14, 245, 4, 1847588, 2183652, 3968068107, 3228367364, 0⟩, ⟨7, 197, 3, 2183653, 2535079, 2581171662, 2257237304, 0⟩, ⟨17, 220, 3, 2535080, 2922861, 10066308296, 9699642054, 0⟩, ⟨19, 228, 2, 2922862, 4068607, 203612612172, 203152627394, 0⟩, ⟨5, 243, 2, 4068608, 6000000, 0, 0, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 17) || ((i == 19))))))
private def pSt_g7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403809, 63251930, 21244314, 11815878970)
  | 6 => (291600, 42725340, 13281030, 7521697260)
  | 7 => (176080, 20827536, 6967312, 2940372320)
  | 14 => (313272, 46834734, 14668590, 8406537954)
  | 17 => (203577, 26377714, 8202910, 4106930344)
  | 19 => (341981, 50324958, 17081437, 8823091104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_10 : checkProfileCanon false 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_17.symm | inr hi => subst hi; exact hpT_g7_1_19.symm)
    (by intro i hi; unfold mask_g7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_10_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_10_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_10_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_10_17.symm | inr hi => subst hi; exact hst_g7_1_10_19.symm)
    (by decide +kernel)

private theorem hst_g7_1_11_5 : statsWU 273 81 42 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_42
private theorem hst_g7_1_11_6 : statsWU 258 70 37 = (290304, 42389676, 13220760, 7434760284) := groupStats_258_70_37
private theorem hst_g7_1_11_7 : statsWU 206 61 30 = (175088, 20622192, 6927136, 2897866112) := groupStats_206_61_30
private theorem hst_g7_1_11_14 : statsWU 263 72 35 = (311904, 46473582, 14603172, 8311193826) := groupStats_263_72_35
private theorem hst_g7_1_11_17 : statsWU 228 62 30 = (202554, 26143447, 8160812, 4053283201) := groupStats_228_62_30
private theorem hst_g7_1_11_18 : statsWU 180 59 29 = (140895, 14686715, 5374315, 1811277455) := groupStats_180_59_29
private def ivs_g7_1_11 : List AQInterval := [⟨6, 238, 4, 1431374, 1955961, 4131875570, 3267860562, 0⟩, ⟨14, 247, 4, 1955962, 2248757, 0, 0, 0⟩, ⟨7, 198, 3, 2248758, 2584385, 0, 0, 0⟩, ⟨17, 220, 3, 2584386, 2953329, 0, 0, 0⟩, ⟨18, 174, 2, 2953330, 3585320, 35899778879, 35619691900, 0⟩, ⟨5, 244, 2, 3585321, 6000000, 0, 0, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 17) || ((i == 18))))))
private def pSt_g7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (402087, 62780102, 21151613, 11686598098)
  | 6 => (290304, 42389676, 13220760, 7434760284)
  | 7 => (175088, 20622192, 6927136, 2897866112)
  | 14 => (311904, 46473582, 14603172, 8311193826)
  | 17 => (202554, 26143447, 8160812, 4053283201)
  | 18 => (140895, 14686715, 5374315, 1811277455)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_11 : checkProfileCanon false 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_17.symm | inr hi => subst hi; exact hpT_g7_1_18.symm)
    (by intro i hi; unfold mask_g7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_11_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_11_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_11_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_11_17.symm | inr hi => subst hi; exact hst_g7_1_11_18.symm)
    (by decide +kernel)

private theorem hst_g7_1_12_5 : statsWU 272 81 42 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_42
private theorem hst_g7_1_12_6 : statsWU 257 70 37 = (289008, 42055308, 13160490, 7348493340) := groupStats_257_70_37
private theorem hst_g7_1_12_7 : statsWU 205 61 30 = (174096, 20417840, 6886960, 2855769600) := groupStats_205_61_30
private theorem hst_g7_1_12_14 : statsWU 262 72 35 = (310536, 46113798, 14537754, 8216570634) := groupStats_262_72_35
private theorem hst_g7_1_12_17 : statsWU 227 62 30 = (201531, 25910203, 8118714, 4000103569) := groupStats_227_62_30
private theorem hst_g7_1_12_20 : statsWU 211 76 37 = (264480, 32735100, 12967614, 4752317620) := groupStats_211_76_37
private def ivs_g7_1_12 : List AQInterval := [⟨6, 241, 4, 1562445, 2010747, 0, 0, 0⟩, ⟨14, 248, 4, 2010748, 2268242, 0, 0, 0⟩, ⟨7, 198, 3, 2268243, 2568531, 0, 0, 0⟩, ⟨17, 220, 3, 2568532, 2905285, 7746777977, 7383947958, 0⟩, ⟨20, 215, 3, 2905286, 3418459, 7164928125, 6521111585, 0⟩, ⟨5, 245, 2, 3418460, 6000000, 0, 0, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 14) || ((i == 17) || ((i == 20))))))
private def pSt_g7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (400365, 62309996, 21058912, 11558259160)
  | 6 => (289008, 42055308, 13160490, 7348493340)
  | 7 => (174096, 20417840, 6886960, 2855769600)
  | 14 => (310536, 46113798, 14537754, 8216570634)
  | 17 => (201531, 25910203, 8118714, 4000103569)
  | 20 => (264480, 32735100, 12967614, 4752317620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_12 : checkProfileCanon false 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_17.symm | inr hi => subst hi; exact hpT_g7_1_20.symm)
    (by intro i hi; unfold mask_g7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_12_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_12_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_12_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_12_17.symm | inr hi => subst hi; exact hst_g7_1_12_20.symm)
    (by decide +kernel)

private theorem hst_g7_1_13_4 : statsWU 246 67 35 = (254065, 35387625, 11069975, 5919170075) := groupStats_246_67_35
private theorem hst_g7_1_13_5 : statsWU 271 81 42 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_42
private theorem hst_g7_1_13_14 : statsWU 261 72 35 = (309168, 45755382, 14472336, 8122665642) := groupStats_261_72_35
private theorem hst_g7_1_13_17 : statsWU 226 62 30 = (200508, 25677982, 8076616, 3947389402) := groupStats_226_62_30
private theorem hst_g7_1_13_20 : statsWU 210 76 37 = (262960, 32414380, 12890873, 4684645700) := groupStats_210_76_37
private theorem hst_g7_1_13_36 : statsWU 292 93 46 = (556104, 93696568, 33537696, 18706698608) := groupStats_292_93_46
private def ivs_g7_1_13 : List AQInterval := [⟨14, 246, 4, 1693516, 2134635, 18955274615, 17802651754, 0⟩, ⟨5, 258, 4, 2134636, 2394570, 16225567140, 15255294314, 0⟩, ⟨17, 216, 3, 2394571, 2661145, 16551651053, 15998529526, 0⟩, ⟨4, 235, 3, 2661146, 2974275, 17207070353, 16613059303, 0⟩, ⟨20, 216, 3, 2974276, 3478178, 0, 0, 0⟩, ⟨36, 263, 2, 3478179, 4873858, 364630555866, 363833658315, 0⟩, ⟨5, 247, 2, 4873859, 6000000, 0, 0, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 14) || ((i == 17) || ((i == 20) || ((i == 36))))))
private def pSt_g7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (254065, 35387625, 11069975, 5919170075)
  | 5 => (398643, 61841612, 20966211, 11430858712)
  | 14 => (309168, 45755382, 14472336, 8122665642)
  | 17 => (200508, 25677982, 8076616, 3947389402)
  | 20 => (262960, 32414380, 12890873, 4684645700)
  | 36 => (556104, 93696568, 33537696, 18706698608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_13 : checkProfileCanon false 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_13_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_13_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_13_20.symm | inr hi => subst hi; exact hst_g7_1_13_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_14_0 : statsWU 177 64 31 = (158848, 16500880, 6551232, 2010593264) := groupStats_177_64_31
private theorem hst_g7_1_14_5 : statsWU 270 81 42 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_42
private theorem hst_g7_1_14_13 : statsWU 203 73 35 = (235170, 27996930, 11068350, 3910308480) := groupStats_203_73_35
private theorem hst_g7_1_14_14 : statsWU 260 72 35 = (307800, 45398334, 14406918, 8029476114) := groupStats_260_72_35
private theorem hst_g7_1_14_20 : statsWU 209 76 37 = (261440, 32095180, 12814132, 4617613700) := groupStats_209_76_37
private theorem hst_g7_1_14_51 : statsWU 286 86 42 = (472140, 77354850, 26361064, 15092095710) := groupStats_286_86_42
private def ivs_g7_1_14 : List AQInterval := [⟨14, 248, 4, 1824587, 2241831, 38047322, 0, 0⟩, ⟨5, 261, 4, 2241832, 2487826, 18847353118, 17854702062, 0⟩, ⟨51, 277, 4, 2487827, 2742338, 30217587374, 28763154066, 0⟩, ⟨13, 206, 3, 2742339, 3079378, 7740099453, 7145167439, 0⟩, ⟨20, 218, 3, 3079379, 3569134, 0, 0, 0⟩, ⟨0, 160, 1, 3569135, 5766620, 118977339024, 118872317713, 0⟩, ⟨5, 250, 2, 5766621, 6000000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 20) || ((i == 51))))))
private def pSt_g7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158848, 16500880, 6551232, 2010593264)
  | 5 => (396921, 61374950, 20873510, 11304393310)
  | 13 => (235170, 27996930, 11068350, 3910308480)
  | 14 => (307800, 45398334, 14406918, 8029476114)
  | 20 => (261440, 32095180, 12814132, 4617613700)
  | 51 => (472140, 77354850, 26361064, 15092095710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_14 : checkProfileCanon false 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_14_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_14_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_14_20.symm | inr hi => subst hi; exact hst_g7_1_14_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_15_0 : statsWU 176 64 31 = (157760, 16308304, 6505008, 1976507312) := groupStats_176_64_31
private theorem hst_g7_1_15_5 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private theorem hst_g7_1_15_13 : statsWU 202 73 35 = (233766, 27711918, 11000304, 3852451044) := groupStats_202_73_35
private theorem hst_g7_1_15_14 : statsWU 259 72 35 = (306432, 45042654, 14341500, 7936999314) := groupStats_259_72_35
private theorem hst_g7_1_15_20 : statsWU 208 76 37 = (259920, 31777500, 12737391, 4551218580) := groupStats_208_76_37
private theorem hst_g7_1_15_51 : statsWU 285 86 42 = (470205, 76801440, 26250468, 14933820450) := groupStats_285_86_42
private def ivs_g7_1_15 : List AQInterval := [⟨14, 251, 4, 1955658, 2280931, 0, 0, 0⟩, ⟨5, 262, 4, 2280932, 2513673, 16260181501, 15246290532, 0⟩, ⟨51, 277, 4, 2513674, 2740077, 19893975603, 18391795207, 0⟩, ⟨13, 206, 3, 2740078, 3031567, 17824856741, 17230719852, 0⟩, ⟨20, 217, 3, 3031568, 3507826, 0, 0, 0⟩, ⟨0, 181, 2, 3507827, 4332862, 13687509619, 13495079556, 0⟩, ⟨5, 250, 2, 4332863, 6000000, 0, 0, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 20) || ((i == 51))))))
private def pSt_g7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157760, 16308304, 6505008, 1976507312)
  | 5 => (395199, 60910010, 20780809, 11178859510)
  | 13 => (233766, 27711918, 11000304, 3852451044)
  | 14 => (306432, 45042654, 14341500, 7936999314)
  | 20 => (259920, 31777500, 12737391, 4551218580)
  | 51 => (470205, 76801440, 26250468, 14933820450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_15 : checkProfileCanon false 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_15_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_15_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_15_20.symm | inr hi => subst hi; exact hst_g7_1_15_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_16_5 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private theorem hst_g7_1_16_18 : statsWU 175 59 29 = (136245, 13859015, 5192190, 1663937555) := groupStats_175_59_29
private theorem hst_g7_1_16_20 : statsWU 207 76 37 = (258400, 31461340, 12660650, 4485457300) := groupStats_207_76_37
private theorem hst_g7_1_16_51 : statsWU 284 86 42 = (468270, 76249965, 26139872, 14776650075) := groupStats_284_86_42
private def ivs_g7_1_16 : List AQInterval := [⟨5, 260, 4, 2086729, 2424748, 22972019314, 21102517439, 0⟩, ⟨5, 265, 4, 2424749, 2638119, 0, 0, 0⟩, ⟨51, 281, 4, 2638120, 2885824, 27090891005, 24527898191, 0⟩, ⟨20, 213, 3, 2885825, 3251023, 8822242741, 8375466949, 0⟩, ⟨18, 177, 2, 3251024, 3751641, 27871955582, 27506548501, 0⟩, ⟨20, 207, 2, 3751642, 4760712, 70820959302, 70504070751, 0⟩, ⟨5, 251, 2, 4760713, 6000000, 0, 0, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 5) || ((i == 18) || ((i == 20) || ((i == 51))))
private def pSt_g7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393477, 60446792, 20688108, 11054253868)
  | 18 => (136245, 13859015, 5192190, 1663937555)
  | 20 => (258400, 31461340, 12660650, 4485457300)
  | 51 => (468270, 76249965, 26139872, 14776650075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_16 : checkProfileCanon false 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_16_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_16_20.symm | inr hi => subst hi; exact hst_g7_1_16_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_17_0 : statsWU 174 64 31 = (155584, 15926416, 6412560, 1909485424) := groupStats_174_64_31
private theorem hst_g7_1_17_5 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private theorem hst_g7_1_17_20 : statsWU 206 76 37 = (256880, 31146700, 12583909, 4420326820) := groupStats_206_76_37
private theorem hst_g7_1_17_36 : statsWU 288 93 46 = (547080, 91075096, 32979712, 17945149712) := groupStats_288_93_46
private theorem hst_g7_1_17_51 : statsWU 283 86 42 = (466335, 75700425, 26029276, 14620580715) := groupStats_283_86_42
private def ivs_g7_1_17 : List AQInterval := [⟨5, 264, 4, 2217800, 2567165, 9324105386, 8357548363, 0⟩, ⟨51, 279, 4, 2567166, 2794721, 33864555816, 32171677626, 0⟩, ⟨36, 288, 4, 2794722, 3078712, 36509434576, 34047394547, 0⟩, ⟨20, 218, 3, 3078713, 3511564, 7534065718, 7081116300, 0⟩, ⟨0, 181, 2, 3511565, 4264002, 19434827944, 19156514890, 0⟩, ⟨5, 253, 2, 4264003, 6000000, 0, 0, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155584, 15926416, 6412560, 1909485424)
  | 5 => (391755, 59985296, 20595407, 10930572940)
  | 20 => (256880, 31146700, 12583909, 4420326820)
  | 36 => (547080, 91075096, 32979712, 17945149712)
  | 51 => (466335, 75700425, 26029276, 14620580715)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_17 : checkProfileCanon false 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_17_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_17_36.symm | inr hi => subst hi; exact hst_g7_1_17_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_18_0 : statsWU 173 64 31 = (154496, 15737104, 6366336, 1876545136) := groupStats_173_64_31
private theorem hst_g7_1_18_5 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private theorem hst_g7_1_18_20 : statsWU 205 76 37 = (255360, 30833580, 12507168, 4355824100) := groupStats_205_76_37
private theorem hst_g7_1_18_36 : statsWU 287 93 46 = (544824, 90425368, 32840216, 17758028048) := groupStats_287_93_46
private theorem hst_g7_1_18_51 : statsWU 282 86 42 = (464400, 75152820, 25918680, 14465608500) := groupStats_282_86_42
private def ivs_g7_1_18 : List AQInterval := [⟨5, 267, 4, 2348871, 2636132, 0, 0, 0⟩, ⟨51, 280, 4, 2636133, 2860439, 10351668601, 8505639841, 0⟩, ⟨36, 289, 4, 2860440, 3139107, 8865201219, 7534141228, 0⟩, ⟨20, 219, 3, 3139108, 3548602, 5737693639, 5301536978, 0⟩, ⟨0, 181, 2, 3548603, 4295911, 13352324833, 13133513325, 0⟩, ⟨36, 272, 2, 4295912, 5498648, 297614997943, 296866771977, 0⟩, ⟨5, 254, 2, 5498649, 6000000, 0, 0, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154496, 15737104, 6366336, 1876545136)
  | 5 => (390033, 59525522, 20502706, 10807813282)
  | 20 => (255360, 30833580, 12507168, 4355824100)
  | 36 => (544824, 90425368, 32840216, 17758028048)
  | 51 => (464400, 75152820, 25918680, 14465608500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_18 : checkProfileCanon false 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_18_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_18_36.symm | inr hi => subst hi; exact hst_g7_1_18_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_19_0 : statsWU 172 64 31 = (153408, 15548880, 6320112, 1843982384) := groupStats_172_64_31
private theorem hst_g7_1_19_5 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_42
private theorem hst_g7_1_19_20 : statsWU 204 76 37 = (253840, 30521980, 12430427, 4291946100) := groupStats_204_76_37
private theorem hst_g7_1_19_36 : statsWU 286 93 46 = (542568, 89777896, 32700720, 17572203584) := groupStats_286_93_46
private theorem hst_g7_1_19_51 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) := groupStats_281_86_42
private theorem hst_g7_1_19_58 : statsWU 255 84 41 = (395472, 58442846, 21506534, 10206633514) := groupStats_255_84_41
private def ivs_g7_1_19 : List AQInterval := [⟨58, 262, 4, 2479942, 2754782, 4577866868, 1449782490, 0⟩, ⟨51, 284, 4, 2754783, 2995237, 13456553684, 12292513356, 0⟩, ⟨36, 293, 4, 2995238, 3311399, 0, 0, 0⟩, ⟨20, 222, 3, 3311400, 3688733, 0, 0, 0⟩, ⟨0, 184, 2, 3688734, 4503221, 14255146534, 14019516873, 0⟩, ⟨36, 274, 2, 4503222, 5951556, 220900159052, 220160906725, 0⟩, ⟨5, 256, 2, 5951557, 6000000, 0, 0, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51) || ((i == 58))))))
private def pSt_g7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153408, 15548880, 6320112, 1843982384)
  | 5 => (388311, 59067470, 20410005, 10685971450)
  | 20 => (253840, 30521980, 12430427, 4291946100)
  | 36 => (542568, 89777896, 32700720, 17572203584)
  | 51 => (462465, 74607150, 25808084, 14311729560)
  | 58 => (395472, 58442846, 21506534, 10206633514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_19 : checkProfileCanon false 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_51.symm | inr hi => subst hi; exact hpT_g7_1_58.symm)
    (by intro i hi; unfold mask_g7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_19_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_19_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_19_51.symm | inr hi => subst hi; exact hst_g7_1_19_58.symm)
    (by decide +kernel)

private theorem hst_g7_1_20_0 : statsWU 171 64 31 = (152320, 15361744, 6273888, 1811794992) := groupStats_171_64_31
private theorem hst_g7_1_20_5 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_42
private theorem hst_g7_1_20_20 : statsWU 203 76 37 = (252320, 30211900, 12353686, 4228689780) := groupStats_203_76_37
private theorem hst_g7_1_20_36 : statsWU 285 93 46 = (540312, 89132680, 32561224, 17387671808) := groupStats_285_93_46
private theorem hst_g7_1_20_51 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) := groupStats_280_86_42
private def ivs_g7_1_20 : List AQInterval := [⟨51, 282, 4, 2611013, 2897303, 22040517055, 20006518302, 0⟩, ⟨36, 291, 4, 2897304, 3193881, 26301622717, 24947873915, 0⟩, ⟨20, 219, 3, 3193882, 3535351, 0, 0, 0⟩, ⟨0, 181, 2, 3535352, 4192235, 23578701517, 23291856792, 0⟩, ⟨0, 192, 2, 4192236, 5128102, 0, 0, 0⟩, ⟨5, 257, 2, 5128103, 6000000, 0, 0, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152320, 15361744, 6273888, 1811794992)
  | 5 => (386589, 58611140, 20317304, 10565044000)
  | 20 => (252320, 30211900, 12353686, 4228689780)
  | 36 => (540312, 89132680, 32561224, 17387671808)
  | 51 => (460530, 74063415, 25697488, 14158940025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_20 : checkProfileCanon false 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_20_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_20_36.symm | inr hi => subst hi; exact hst_g7_1_20_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_21_0 : statsWU 170 64 31 = (151232, 15175696, 6227664, 1779980784) := groupStats_170_64_31
private theorem hst_g7_1_21_5 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_42
private theorem hst_g7_1_21_19 : statsWU 246 77 37 = (324843, 46006182, 16205100, 7734588172) := groupStats_246_77_37
private theorem hst_g7_1_21_36 : statsWU 284 93 46 = (538056, 88489720, 32421728, 17204428208) := groupStats_284_93_46
private theorem hst_g7_1_21_51 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) := groupStats_279_86_42
private def ivs_g7_1_21 : List AQInterval := [⟨51, 286, 4, 2742084, 3049124, 5931965224, 4779363177, 0⟩, ⟨36, 295, 4, 3049125, 3370752, 576031201, 0, 0⟩, ⟨19, 252, 3, 3370753, 3691588, 20454416994, 19682783841, 0⟩, ⟨0, 183, 2, 3691589, 4453456, 7875712599, 7643363456, 0⟩, ⟨0, 195, 2, 4453457, 5277499, 0, 0, 0⟩, ⟨5, 259, 2, 5277500, 6000000, 0, 0, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 36) || ((i == 51)))))
private def pSt_g7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151232, 15175696, 6227664, 1779980784)
  | 5 => (384867, 58156532, 20224603, 10445027488)
  | 19 => (324843, 46006182, 16205100, 7734588172)
  | 36 => (538056, 88489720, 32421728, 17204428208)
  | 51 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_21 : checkProfileCanon false 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_51.symm)
    (by intro i hi; unfold mask_g7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_21_36.symm | inr hi => subst hi; exact hst_g7_1_21_51.symm)
    (by decide +kernel)

private theorem hst_g7_1_22_0 : statsWU 169 64 31 = (150144, 14990736, 6181440, 1748537584) := groupStats_169_64_31
private theorem hst_g7_1_22_5 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_42
private theorem hst_g7_1_22_13 : statsWU 195 73 35 = (223938, 25756146, 10523982, 3463213104) := groupStats_195_73_35
private theorem hst_g7_1_22_20 : statsWU 201 76 37 = (249280, 29596300, 12200204, 4104030020) := groupStats_201_76_37
private theorem hst_g7_1_22_36 : statsWU 283 93 46 = (535800, 87849016, 32282232, 17022468272) := groupStats_283_93_46
private def ivs_g7_1_22 : List AQInterval := [⟨36, 294, 4, 2873155, 3265296, 34699882267, 32919373372, 0⟩, ⟨20, 220, 3, 3265297, 3537751, 0, 0, 0⟩, ⟨0, 180, 2, 3537752, 4101337, 20844413556, 20561034593, 0⟩, ⟨13, 207, 2, 4101338, 5030388, 38489804995, 38122449602, 0⟩, ⟨5, 264, 2, 5030389, 6000000, 77780256744, 77271755965, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 20) || ((i == 36)))))
private def pSt_g7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150144, 14990736, 6181440, 1748537584)
  | 5 => (383145, 57703646, 20131902, 10325918470)
  | 13 => (223938, 25756146, 10523982, 3463213104)
  | 20 => (249280, 29596300, 12200204, 4104030020)
  | 36 => (535800, 87849016, 32282232, 17022468272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_22 : checkProfileCanon false 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_20.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_22_20.symm | inr hi => subst hi; exact hst_g7_1_22_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_23_0 : statsWU 168 64 31 = (149056, 14806864, 6135216, 1717463216) := groupStats_168_64_31
private theorem hst_g7_1_23_5 : statsWU 261 81 42 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_42
private theorem hst_g7_1_23_19 : statsWU 244 77 37 = (321727, 45241204, 16045766, 7546785294) := groupStats_244_77_37
private theorem hst_g7_1_23_36 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) := groupStats_282_93_46
private def ivs_g7_1_23 : List AQInterval := [⟨36, 298, 4, 3004226, 3434131, 10442793359, 9108952797, 0⟩, ⟨19, 253, 3, 3434132, 3720954, 19491444685, 18643820771, 0⟩, ⟨0, 183, 2, 3720955, 4434253, 6984689557, 6748654053, 0⟩, ⟨0, 195, 2, 4434254, 5252320, 0, 0, 0⟩, ⟨5, 263, 2, 5252321, 6000000, 14093056373, 13616003787, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 36))))
private def pSt_g7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149056, 14806864, 6135216, 1717463216)
  | 5 => (381423, 57252482, 20039201, 10207713502)
  | 19 => (321727, 45241204, 16045766, 7546785294)
  | 36 => (533544, 87210568, 32142736, 16841787488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_23 : checkProfileCanon false 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_19.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_23_19.symm | inr hi => subst hi; exact hst_g7_1_23_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_24_0 : statsWU 167 64 31 = (147968, 14624080, 6088992, 1686755504) := groupStats_167_64_31
private theorem hst_g7_1_24_5 : statsWU 260 81 42 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_42
private theorem hst_g7_1_24_36 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) := groupStats_281_93_46
private theorem hst_g7_1_24_54 : statsWU 250 84 42 = (386441, 56135640, 21008295, 9620387678) := groupStats_250_84_42
private def ivs_g7_1_24 : List AQInterval := [⟨36, 302, 4, 3135297, 3512327, 2816474702, 1484837563, 0⟩, ⟨54, 260, 3, 3512328, 3848177, 38917039200, 38022387435, 0⟩, ⟨0, 185, 2, 3848178, 4614217, 910511438, 722963639, 0⟩, ⟨0, 197, 2, 4614218, 5333163, 0, 0, 0⟩, ⟨5, 265, 2, 5333164, 6000000, 54699089749, 54212258795, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 36) || ((i == 54))))
private def pSt_g7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147968, 14624080, 6088992, 1686755504)
  | 5 => (379701, 56803040, 19946500, 10090409140)
  | 36 => (531288, 86574376, 32003240, 16662381344)
  | 54 => (386441, 56135640, 21008295, 9620387678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_24 : checkProfileCanon false 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_54.symm)
    (by intro i hi; unfold mask_g7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_24_36.symm | inr hi => subst hi; exact hst_g7_1_24_54.symm)
    (by decide +kernel)

private theorem hst_g7_1_25_0 : statsWU 166 64 31 = (146880, 14442384, 6042768, 1656412272) := groupStats_166_64_31
private theorem hst_g7_1_25_5 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_42
private theorem hst_g7_1_25_13 : statsWU 192 73 35 = (219726, 24939018, 10319844, 3304687464) := groupStats_192_73_35
private theorem hst_g7_1_25_36 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) := groupStats_280_93_46
private theorem hst_g7_1_25_54 : statsWU 249 84 42 = (384592, 55673390, 20905052, 9504825178) := groupStats_249_84_42
private def ivs_g7_1_25 : List AQInterval := [⟨36, 301, 4, 3266368, 3487942, 0, 0, 0⟩, ⟨54, 259, 3, 3487943, 3739311, 50300565799, 48679911265, 0⟩, ⟨0, 183, 2, 3739312, 4377814, 10332239530, 10092507968, 0⟩, ⟨13, 211, 2, 4377815, 5420467, 17005978627, 16689507022, 0⟩, ⟨5, 267, 2, 5420468, 6000000, 65791591524, 65301976699, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 36) || ((i == 54)))))
private def pSt_g7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146880, 14442384, 6042768, 1656412272)
  | 5 => (377979, 56355320, 19853799, 9974001940)
  | 13 => (219726, 24939018, 10319844, 3304687464)
  | 36 => (529032, 85940440, 31863744, 16484245328)
  | 54 => (384592, 55673390, 20905052, 9504825178)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_25 : checkProfileCanon false 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_54.symm)
    (by intro i hi; unfold mask_g7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_25_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_25_36.symm | inr hi => subst hi; exact hst_g7_1_25_54.symm)
    (by decide +kernel)

private theorem hst_g7_1_26_5 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_42
private theorem hst_g7_1_26_11 : statsWU 277 111 56 = (710220, 117225136, 50740032, 22466399900) := groupStats_277_111_56
private theorem hst_g7_1_26_12 : statsWU 249 111 56 = (620844, 93674560, 44141104, 16254991340) := groupStats_249_111_56
private theorem hst_g7_1_26_36 : statsWU 279 93 46 = (526776, 85308760, 31724248, 16307374928) := groupStats_279_93_46
private def ivs_g7_1_26 : List AQInterval := [⟨11, 310, 4, 3397439, 4075740, 21454350838, 19802240347, 0⟩, ⟨12, 276, 3, 4075741, 5032562, 34960821256, 33794528178, 0⟩, ⟨36, 313, 3, 5032563, 5633917, 0, 0, 0⟩, ⟨5, 267, 2, 5633918, 6000000, 36399820254, 35928010248, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 5) || ((i == 11) || ((i == 12) || ((i == 36))))
private def pSt_g7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376257, 55909322, 19761098, 9858488458)
  | 11 => (710220, 117225136, 50740032, 22466399900)
  | 12 => (620844, 93674560, 44141104, 16254991340)
  | 36 => (526776, 85308760, 31724248, 16307374928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_26 : checkProfileCanon false 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_12.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_26_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_26_12.symm | inr hi => subst hi; exact hst_g7_1_26_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_27_0 : statsWU 164 64 31 = (144704, 14082256, 5950320, 1596810544) := groupStats_164_64_31
private theorem hst_g7_1_27_5 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_42
private theorem hst_g7_1_27_13 : statsWU 190 73 35 = (216918, 24401286, 10183752, 3201711084) := groupStats_190_73_35
private theorem hst_g7_1_27_36 : statsWU 278 93 46 = (524520, 84679336, 31584752, 16131765632) := groupStats_278_93_46
private theorem hst_g7_1_27_54 : statsWU 247 84 42 = (380894, 54754437, 20698566, 9276464433) := groupStats_247_84_42
private def ivs_g7_1_27 : List AQInterval := [⟨54, 260, 3, 3528510, 3759016, 55406066575, 53067977131, 0⟩, ⟨0, 183, 2, 3759017, 4329281, 11917154113, 11673188857, 0⟩, ⟨13, 210, 2, 4329282, 5288227, 23925493261, 23547350226, 0⟩, ⟨36, 318, 3, 5288228, 5795761, 0, 0, 0⟩, ⟨5, 268, 2, 5795762, 6000000, 24372875185, 23909578186, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 36) || ((i == 54)))))
private def pSt_g7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144704, 14082256, 5950320, 1596810544)
  | 5 => (374535, 55465046, 19668397, 9743865250)
  | 13 => (216918, 24401286, 10183752, 3201711084)
  | 36 => (524520, 84679336, 31584752, 16131765632)
  | 54 => (380894, 54754437, 20698566, 9276464433)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_27 : checkProfileCanon false 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_54.symm)
    (by intro i hi; unfold mask_g7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_27_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_27_36.symm | inr hi => subst hi; exact hst_g7_1_27_54.symm)
    (by decide +kernel)

private theorem hst_g7_1_28_0 : statsWU 163 64 31 = (143616, 13903824, 5904096, 1567547696) := groupStats_163_64_31
private theorem hst_g7_1_28_5 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_42
private theorem hst_g7_1_28_36 : statsWU 277 93 46 = (522264, 84052168, 31445256, 15957412928) := groupStats_277_93_46
private theorem hst_g7_1_28_54 : statsWU 246 84 42 = (379045, 54297734, 20595323, 9163658792) := groupStats_246_84_42
private def ivs_g7_1_28 : List AQInterval := [⟨54, 265, 3, 3659581, 4102988, 32201052849, 30622489145, 0⟩, ⟨0, 189, 2, 4102989, 4839469, 0, 0, 0⟩, ⟨36, 309, 3, 4839470, 5458675, 0, 0, 0⟩, ⟨36, 320, 3, 5458676, 5837802, 0, 0, 0⟩, ⟨5, 268, 2, 5837803, 6000000, 31480898530, 31021105541, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 36) || ((i == 54))))
private def pSt_g7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143616, 13903824, 5904096, 1567547696)
  | 5 => (372813, 55022492, 19575696, 9630128872)
  | 36 => (522264, 84052168, 31445256, 15957412928)
  | 54 => (379045, 54297734, 20595323, 9163658792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_28 : checkProfileCanon false 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_54.symm)
    (by intro i hi; unfold mask_g7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_28_36.symm | inr hi => subst hi; exact hst_g7_1_28_54.symm)
    (by decide +kernel)

private theorem hst_g7_1_29_5 : statsWU 255 81 42 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_42
private theorem hst_g7_1_29_36 : statsWU 276 93 46 = (520008, 83427256, 31305760, 15784312304) := groupStats_276_93_46
private theorem hst_g7_1_29_55 : statsWU 181 64 30 = (162750, 17234140, 6707780, 2144873570) := groupStats_181_64_30
private def ivs_g7_1_29 : List AQInterval := [⟨5, 272, 3, 3790652, 4004432, 21553712821, 20547814914, 0⟩, ⟨5, 276, 3, 4004433, 4258181, 0, 0, 0⟩, ⟨55, 203, 2, 4258182, 4760040, 14102572383, 13822557273, 0⟩, ⟨55, 211, 2, 4760041, 5372239, 0, 0, 0⟩, ⟨36, 319, 3, 5372240, 5806326, 0, 0, 0⟩, ⟨5, 268, 2, 5806327, 6000000, 42142393986, 41494543002, 0⟩]
private def mask_g7_1_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 55)))
private def pSt_g7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371091, 54581660, 19482995, 9517275880)
  | 36 => (520008, 83427256, 31305760, 15784312304)
  | 55 => (162750, 17234140, 6707780, 2144873570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_29 : checkProfileCanon false 29 7 1 ivs_g7_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_29) (mask := mask_g7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_55.symm)
    (by intro i hi; unfold mask_g7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_1_29_36.symm | inr hi => subst hi; exact hst_g7_1_29_55.symm)
    (by decide +kernel)

private theorem hst_g7_1_30_5 : statsWU 254 81 42 = (369369, 54142550, 19390294, 9405302830) := groupStats_254_81_42
private theorem hst_g7_1_30_36 : statsWU 275 93 46 = (517752, 82804600, 31166264, 15612459248) := groupStats_275_93_46
private def ivs_g7_1_30 : List AQInterval := [⟨5, 275, 3, 3921723, 4189836, 5457680992, 4728430156, 0⟩, ⟨36, 295, 3, 4189837, 4622962, 67349048991, 65280386708, 0⟩, ⟨36, 305, 3, 4622963, 5227417, 20832217308, 19818001380, 0⟩, ⟨36, 316, 3, 5227418, 5716892, 0, 0, 0⟩, ⟨5, 269, 2, 5716893, 6000000, 54039319713, 53130081314, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369369, 54142550, 19390294, 9405302830)
  | 36 => (517752, 82804600, 31166264, 15612459248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_30 : checkProfileCanon false 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_30_5.symm | inr hi => subst hi; exact hst_g7_1_30_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_31_5 : statsWU 253 81 42 = (367647, 53705162, 19297593, 9294206278) := groupStats_253_81_42
private theorem hst_g7_1_31_36 : statsWU 274 93 46 = (515496, 82184200, 31026768, 15441849248) := groupStats_274_93_46
private def ivs_g7_1_31 : List AQInterval := [⟨5, 278, 3, 4052794, 4317662, 0, 0, 0⟩, ⟨36, 298, 3, 4317663, 4822318, 45971928915, 44258848804, 0⟩, ⟨36, 309, 3, 4822319, 5436228, 3955692763, 2941067773, 0⟩, ⟨36, 319, 3, 5436229, 5786872, 0, 0, 0⟩, ⟨5, 269, 2, 5786873, 6000000, 44591831298, 43935422091, 0⟩]
private def mask_g7_1_31 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367647, 53705162, 19297593, 9294206278)
  | 36 => (515496, 82184200, 31026768, 15441849248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_31 : checkProfileCanon false 31 7 1 ivs_g7_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_31) (mask := mask_g7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_31_5.symm | inr hi => subst hi; exact hst_g7_1_31_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_32_5 : statsWU 252 81 42 = (365925, 53269496, 19204892, 9183982780) := groupStats_252_81_42
private theorem hst_g7_1_32_36 : statsWU 273 93 46 = (513240, 81566056, 30887272, 15272477792) := groupStats_273_93_46
private def ivs_g7_1_32 : List AQInterval := [⟨36, 296, 3, 4183865, 4616281, 85063952894, 82571095364, 0⟩, ⟨36, 305, 3, 4616282, 5217973, 19798700711, 18785829696, 0⟩, ⟨36, 316, 3, 5217974, 5702771, 0, 0, 0⟩, ⟨5, 269, 2, 5702772, 6000000, 65857731313, 64975093410, 0⟩]
private def mask_g7_1_32 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (365925, 53269496, 19204892, 9183982780)
  | 36 => (513240, 81566056, 30887272, 15272477792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_32 : checkProfileCanon false 32 7 1 ivs_g7_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_32) (mask := mask_g7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_32_5.symm | inr hi => subst hi; exact hst_g7_1_32_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_33_5 : statsWU 251 81 42 = (364203, 52835552, 19112191, 9074628892) := groupStats_251_81_42
private theorem hst_g7_1_33_36 : statsWU 272 93 46 = (510984, 80950168, 30747776, 15104340368) := groupStats_272_93_46
private def ivs_g7_1_33 : List AQInterval := [⟨36, 300, 3, 4314936, 4866559, 63276998424, 61562946785, 0⟩, ⟨36, 310, 3, 4866560, 5472427, 0, 0, 0⟩, ⟨36, 319, 3, 5472428, 5764212, 0, 0, 0⟩, ⟨5, 269, 2, 5764213, 6000000, 53236556766, 52188351409, 0⟩]
private def mask_g7_1_33 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364203, 52835552, 19112191, 9074628892)
  | 36 => (510984, 80950168, 30747776, 15104340368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_33 : checkProfileCanon false 33 7 1 ivs_g7_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_33) (mask := mask_g7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_33_5.symm | inr hi => subst hi; exact hst_g7_1_33_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_34_5 : statsWU 250 81 42 = (362481, 52403330, 19019490, 8966141170) := groupStats_250_81_42
private theorem hst_g7_1_34_36 : statsWU 271 93 46 = (508728, 80336536, 30608280, 14937432464) := groupStats_271_93_46
private def ivs_g7_1_34 : List AQInterval := [⟨36, 304, 3, 4446007, 5082498, 48941766284, 47657563910, 0⟩, ⟨36, 314, 3, 5082499, 5617471, 0, 0, 0⟩, ⟨36, 320, 3, 5617472, 5759506, 0, 0, 0⟩, ⟨5, 269, 2, 5759507, 6000000, 59849222951, 58817472000, 0⟩]
private def mask_g7_1_34 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (362481, 52403330, 19019490, 8966141170)
  | 36 => (508728, 80336536, 30608280, 14937432464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_34 : checkProfileCanon false 34 7 1 ivs_g7_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_34) (mask := mask_g7_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_34_5.symm | inr hi => subst hi; exact hst_g7_1_34_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_35_5 : statsWU 249 81 42 = (360759, 51972830, 18926789, 8858516170) := groupStats_249_81_42
private theorem hst_g7_1_35_36 : statsWU 270 93 46 = (506472, 79725160, 30468784, 14771749568) := groupStats_270_93_46
private def ivs_g7_1_35 : List AQInterval := [⟨36, 307, 3, 4577078, 5268266, 26232978901, 25009746625, 0⟩, ⟨36, 317, 3, 5268267, 5700628, 0, 0, 0⟩, ⟨36, 320, 3, 5700629, 5738106, 0, 0, 0⟩, ⟨5, 270, 2, 5738107, 6000000, 71671965577, 70566445472, 0⟩]
private def mask_g7_1_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g7_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (360759, 51972830, 18926789, 8858516170)
  | 36 => (506472, 79725160, 30468784, 14771749568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_35 : checkProfileCanon false 35 7 1 ivs_g7_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_35) (mask := mask_g7_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_5.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_35_5.symm | inr hi => subst hi; exact hst_g7_1_35_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_36_36 : statsWU 269 93 46 = (504216, 79116040, 30329288, 14607287168) := groupStats_269_93_46
private theorem hst_g7_1_36_58 : statsWU 238 84 41 = (364056, 50683094, 19752831, 8289220786) := groupStats_238_84_41
private def ivs_g7_1_36 : List AQInterval := [⟨36, 310, 3, 4708149, 5432799, 8440891463, 7441546638, 0⟩, ⟨58, 261, 2, 5432800, 6000000, 87931279445, 86294393607, 0⟩]
private def mask_g7_1_36 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (504216, 79116040, 30329288, 14607287168)
  | 58 => (364056, 50683094, 19752831, 8289220786)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_36 : checkProfileCanon false 36 7 1 ivs_g7_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_36) (mask := mask_g7_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_58.symm)
    (by intro i hi; unfold mask_g7_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_36_36.symm | inr hi => subst hi; exact hst_g7_1_36_58.symm)
    (by decide +kernel)

private theorem hst_g7_1_37_36 : statsWU 268 93 46 = (501960, 78509176, 30189792, 14444040752) := groupStats_268_93_46
private theorem hst_g7_1_37_58 : statsWU 237 84 41 = (362208, 50243270, 19649672, 8184542674) := groupStats_237_84_41
private def ivs_g7_1_37 : List AQInterval := [⟨36, 313, 3, 4839220, 5553416, 0, 0, 0⟩, ⟨58, 260, 2, 5553417, 6000000, 49113944478, 48419283830, 0⟩]
private def mask_g7_1_37 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501960, 78509176, 30189792, 14444040752)
  | 58 => (362208, 50243270, 19649672, 8184542674)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_37 : checkProfileCanon false 37 7 1 ivs_g7_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_37) (mask := mask_g7_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_58.symm)
    (by intro i hi; unfold mask_g7_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_37_36.symm | inr hi => subst hi; exact hst_g7_1_37_58.symm)
    (by decide +kernel)

private theorem hst_g7_1_38_0 : statsWU 153 64 31 = (132736, 12179344, 5441856, 1294127856) := groupStats_153_64_31
private theorem hst_g7_1_38_36 : statsWU 267 93 46 = (499704, 77904568, 30050296, 14282005808) := groupStats_267_93_46
private def ivs_g7_1_38 : List AQInterval := [⟨36, 316, 3, 4970291, 5630927, 0, 0, 0⟩, ⟨0, 168, 1, 5630928, 6000000, 59358601833, 58883160239, 0⟩]
private def mask_g7_1_38 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g7_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (132736, 12179344, 5441856, 1294127856)
  | 36 => (499704, 77904568, 30050296, 14282005808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_38 : checkProfileCanon false 38 7 1 ivs_g7_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_38) (mask := mask_g7_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_0.symm | inr hi => subst hi; exact hpT_g7_1_36.symm)
    (by intro i hi; unfold mask_g7_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_38_0.symm | inr hi => subst hi; exact hst_g7_1_38_36.symm)
    (by decide +kernel)

private theorem hst_g7_1_39_36 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) := groupStats_266_93_46
private theorem hst_g7_1_39_58 : statsWU 235 84 41 = (358512, 49369166, 19443354, 7977816154) := groupStats_235_84_41
private def ivs_g7_1_39 : List AQInterval := [⟨36, 318, 3, 5101362, 5637832, 0, 0, 0⟩, ⟨58, 260, 2, 5637833, 6000000, 37023151180, 36442007149, 0⟩]
private def mask_g7_1_39 (i : Nat) : Bool := (i == 36) || ((i == 58))
private def pSt_g7_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497448, 77302216, 29910800, 14121177824)
  | 58 => (358512, 49369166, 19443354, 7977816154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_39 : checkProfileCanon false 39 7 1 ivs_g7_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_39) (mask := mask_g7_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_1_36.symm | inr hi => subst hi; exact hpT_g7_1_58.symm)
    (by intro i hi; unfold mask_g7_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_1_39_36.symm | inr hi => subst hi; exact hst_g7_1_39_58.symm)
    (by decide +kernel)

private theorem hst_g7_1_40_13 : statsWU 177 73 35 = (198666, 21042918, 9299154, 2583515844) := groupStats_177_73_35
private def ivs_g7_1_40 : List AQInterval := [⟨13, 222, 2, 5232433, 6000000, 0, 0, 0⟩]
private def mask_g7_1_40 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (198666, 21042918, 9299154, 2583515844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_40 : checkProfileCanon false 40 7 1 ivs_g7_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_40) (mask := mask_g7_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_40_13.symm)
    (by decide +kernel)

private theorem hst_g7_1_41_13 : statsWU 176 73 35 = (197262, 20794410, 9231108, 2539529928) := groupStats_176_73_35
private def ivs_g7_1_41 : List AQInterval := [⟨13, 222, 2, 5363504, 6000000, 0, 0, 0⟩]
private def mask_g7_1_41 (i : Nat) : Bool := (i == 13)
private def pSt_g7_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (197262, 20794410, 9231108, 2539529928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_1_41 : checkProfileCanon false 41 7 1 ivs_g7_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1) (ySt := yStLit) (pSt := pSt_g7_1_41) (mask := mask_g7_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_1_13.symm)
    (by intro i hi; unfold mask_g7_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_1_41_13.symm)
    (by decide +kernel)

theorem groupLo_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, hpr_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, hpr_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, hpr_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, hpr_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, hpr_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, hpr_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, hpr_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, hpr_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, hpr_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, hpr_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, hpr_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, hpr_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, hpr_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, hpr_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, hpr_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, hpr_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, hpr_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, hpr_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, hpr_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, hpr_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, hpr_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, hpr_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, hpr_g7_1_28⟩
  | 29 => exact ⟨ivs_g7_1_29, hpr_g7_1_29⟩
  | 30 => exact ⟨ivs_g7_1_30, hpr_g7_1_30⟩
  | 31 => exact ⟨ivs_g7_1_31, hpr_g7_1_31⟩
  | 32 => exact ⟨ivs_g7_1_32, hpr_g7_1_32⟩
  | 33 => exact ⟨ivs_g7_1_33, hpr_g7_1_33⟩
  | 34 => exact ⟨ivs_g7_1_34, hpr_g7_1_34⟩
  | 35 => exact ⟨ivs_g7_1_35, hpr_g7_1_35⟩
  | 36 => exact ⟨ivs_g7_1_36, hpr_g7_1_36⟩
  | 37 => exact ⟨ivs_g7_1_37, hpr_g7_1_37⟩
  | 38 => exact ⟨ivs_g7_1_38, hpr_g7_1_38⟩
  | 39 => exact ⟨ivs_g7_1_39, hpr_g7_1_39⟩
  | 40 => exact ⟨ivs_g7_1_40, hpr_g7_1_40⟩
  | 41 => exact ⟨ivs_g7_1_41, hpr_g7_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
