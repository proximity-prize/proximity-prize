import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup43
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

private abbrev pB_g3_1_0 := baseRank_68_31
private abbrev pT_g3_1_0 := tailRank_68_31
private theorem hpT_g3_1_0 : buildWUTables 68 31 = (pB_g3_1_0, pT_g3_1_0) := rank_eq_68_31
private abbrev pB_g3_1_1 := baseRank_70_35
private abbrev pT_g3_1_1 := tailRank_70_35
private theorem hpT_g3_1_1 : buildWUTables 70 35 = (pB_g3_1_1, pT_g3_1_1) := rank_eq_70_35
private abbrev pB_g3_1_2 := baseRank_67_33
private abbrev pT_g3_1_2 := tailRank_67_33
private theorem hpT_g3_1_2 : buildWUTables 67 33 = (pB_g3_1_2, pT_g3_1_2) := rank_eq_67_33
private abbrev pB_g3_1_3 := baseRank_52_24
private abbrev pT_g3_1_3 := tailRank_52_24
private theorem hpT_g3_1_3 : buildWUTables 52 24 = (pB_g3_1_3, pT_g3_1_3) := rank_eq_52_24
private abbrev pB_g3_1_4 := baseRank_71_35
private abbrev pT_g3_1_4 := tailRank_71_35
private theorem hpT_g3_1_4 : buildWUTables 71 35 = (pB_g3_1_4, pT_g3_1_4) := rank_eq_71_35
private abbrev pB_g3_1_5 := baseRank_85_42
private abbrev pT_g3_1_5 := tailRank_85_42
private theorem hpT_g3_1_5 : buildWUTables 85 42 = (pB_g3_1_5, pT_g3_1_5) := rank_eq_85_42
private abbrev pB_g3_1_6 := baseRank_74_37
private abbrev pT_g3_1_6 := tailRank_74_37
private theorem hpT_g3_1_6 : buildWUTables 74 37 = (pB_g3_1_6, pT_g3_1_6) := rank_eq_74_37
private abbrev pB_g3_1_7 := baseRank_65_30
private abbrev pT_g3_1_7 := tailRank_65_30
private theorem hpT_g3_1_7 : buildWUTables 65 30 = (pB_g3_1_7, pT_g3_1_7) := rank_eq_65_30
private abbrev pB_g3_1_8 := baseRank_96_46
private abbrev pT_g3_1_8 := tailRank_96_46
private theorem hpT_g3_1_8 : buildWUTables 96 46 = (pB_g3_1_8, pT_g3_1_8) := rank_eq_96_46
private abbrev pB_g3_1_9 := baseRank_82_39
private abbrev pT_g3_1_9 := tailRank_82_39
private theorem hpT_g3_1_9 : buildWUTables 82 39 = (pB_g3_1_9, pT_g3_1_9) := rank_eq_82_39
private abbrev pB_g3_1_10 := baseRank_89_42
private abbrev pT_g3_1_10 := tailRank_89_42
private theorem hpT_g3_1_10 : buildWUTables 89 42 = (pB_g3_1_10, pT_g3_1_10) := rank_eq_89_42
private abbrev pB_g3_1_11 := baseRank_115_56
private abbrev pT_g3_1_11 := tailRank_115_56
private theorem hpT_g3_1_11 : buildWUTables 115 56 = (pB_g3_1_11, pT_g3_1_11) := rank_eq_115_56
private abbrev pB_g3_1_12 := baseRank_115_56
private abbrev pT_g3_1_12 := tailRank_115_56
private theorem hpT_g3_1_12 : buildWUTables 115 56 = (pB_g3_1_12, pT_g3_1_12) := rank_eq_115_56
private abbrev pB_g3_1_13 := baseRank_77_35
private abbrev pT_g3_1_13 := tailRank_77_35
private theorem hpT_g3_1_13 : buildWUTables 77 35 = (pB_g3_1_13, pT_g3_1_13) := rank_eq_77_35
private def pTbl_g3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g3_1_0, pT_g3_1_0)
  | 1 => (pB_g3_1_1, pT_g3_1_1)
  | 2 => (pB_g3_1_2, pT_g3_1_2)
  | 3 => (pB_g3_1_3, pT_g3_1_3)
  | 4 => (pB_g3_1_4, pT_g3_1_4)
  | 5 => (pB_g3_1_5, pT_g3_1_5)
  | 6 => (pB_g3_1_6, pT_g3_1_6)
  | 7 => (pB_g3_1_7, pT_g3_1_7)
  | 8 => (pB_g3_1_8, pT_g3_1_8)
  | 9 => (pB_g3_1_9, pT_g3_1_9)
  | 10 => (pB_g3_1_10, pT_g3_1_10)
  | 11 => (pB_g3_1_11, pT_g3_1_11)
  | 12 => (pB_g3_1_12, pT_g3_1_12)
  | 13 => (pB_g3_1_13, pT_g3_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g3_1_2_1 : statsWU 267 70 35 = (301968, 45457308, 13763190, 8241625260) := groupStats_267_70_35
private theorem hst_g3_1_2_2 : statsWU 257 67 33 = (267155, 38686305, 11652480, 6750568335) := groupStats_257_67_33
private theorem hst_g3_1_2_3 : statsWU 189 52 24 = (118900, 12737525, 4003350, 1638267275) := groupStats_189_52_24
private theorem hst_g3_1_2_4 : statsWU 257 71 35 = (296370, 43196316, 13683192, 7551386610) := groupStats_257_71_35
private theorem hst_g3_1_2_5 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) := groupStats_282_85_42
private def ivs_g3_1_2 : List AQInterval := [⟨1, 224, 11, 262139, 475746, 21868405830, 20184927422, 0⟩, ⟨2, 219, 10, 475747, 578625, 21579784931, 20222881774, 0⟩, ⟨1, 231, 10, 578626, 678939, 6738432917, 5300539274, 0⟩, ⟨2, 224, 9, 678940, 757477, 4237868447, 1170011269, 0⟩, ⟨3, 170, 7, 757478, 854345, 600181580, 208688386, 0⟩, ⟨4, 223, 7, 854346, 965545, 126183538417, 125103351263, 0⟩, ⟨5, 214, 2, 965546, 6000000, 0, 0, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 1) || ((i == 2) || ((i == 3) || ((i == 4) || ((i == 5)))))
private def pSt_g3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (301968, 45457308, 13763190, 8241625260)
  | 2 => (267155, 38686305, 11652480, 6750568335)
  | 3 => (118900, 12737525, 4003350, 1638267275)
  | 4 => (296370, 43196316, 13683192, 7551386610)
  | 5 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_2 : checkProfileCanon false 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_4.symm | inr hi => subst hi; exact hpT_g3_1_5.symm)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_2_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_2_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_2_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_2_4.symm | inr hi => subst hi; exact hst_g3_1_2_5.symm)
    (by decide +kernel)

private theorem hst_g3_1_3_1 : statsWU 266 70 35 = (300672, 45111276, 13702920, 8149234716) := groupStats_266_70_35
private theorem hst_g3_1_3_2 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) := groupStats_256_67_33
private theorem hst_g3_1_3_4 : statsWU 256 71 35 = (295038, 42853992, 13620366, 7463409342) := groupStats_256_71_35
private theorem hst_g3_1_3_5 : statsWU 281 85 42 = (453134, 72996198, 25005618, 13996274336) := groupStats_281_85_42
private theorem hst_g3_1_3_6 : statsWU 266 74 37 = (332120, 50142539, 15983408, 9074293467) := groupStats_266_74_37
private theorem hst_g3_1_3_7 : statsWU 214 65 30 = (203670, 24997470, 8559410, 3652424340) := groupStats_214_65_30
private def ivs_g3_1_3 : List AQInterval := [⟨2, 219, 10, 393210, 569797, 19525380521, 18127354155, 0⟩, ⟨1, 230, 10, 569798, 654929, 6252628672, 4763093784, 0⟩, ⟨1, 235, 10, 654930, 729523, 6158945948, 4625921155, 0⟩, ⟨2, 226, 9, 729524, 791479, 3040845669, 1841065928, 0⟩, ⟨2, 230, 9, 791480, 865438, 5392653854, 4284755274, 0⟩, ⟨4, 233, 9, 865439, 925585, 0, 0, 0⟩, ⟨6, 244, 9, 925586, 1009048, 11524069243, 10014715595, 0⟩, ⟨7, 205, 8, 1009049, 1095820, 0, 0, 0⟩, ⟨5, 215, 2, 1095821, 6000000, 0, 0, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 1) || ((i == 2) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 7))))))
private def pSt_g3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (300672, 45111276, 13702920, 8149234716)
  | 2 => (265965, 38380475, 11599525, 6671970025)
  | 4 => (295038, 42853992, 13620366, 7463409342)
  | 5 => (453134, 72996198, 25005618, 13996274336)
  | 6 => (332120, 50142539, 15983408, 9074293467)
  | 7 => (203670, 24997470, 8559410, 3652424340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_3 : checkProfileCanon false 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_6.symm | inr hi => subst hi; exact hpT_g3_1_7.symm)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_3_6.symm | inr hi => subst hi; exact hst_g3_1_3_7.symm)
    (by decide +kernel)

private theorem hst_g3_1_4_5 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) := groupStats_280_85_42
private theorem hst_g3_1_4_8 : statsWU 356 96 46 = (740673, 149135747, 46282921, 36070090357) := groupStats_356_96_46
private theorem hst_g3_1_4_9 : statsWU 295 82 39 = (448800, 75139240, 23915780, 15077836840) := groupStats_295_82_39
private theorem hst_g3_1_4_10 : statsWU 296 89 42 = (521160, 88370504, 30077898, 17843330912) := groupStats_296_89_42
private def ivs_g3_1_4 : List AQInterval := [⟨8, 316, 14, 524281, 708671, 5282569108, 405017406, 0⟩, ⟨8, 316, 13, 708672, 769292, 1054892565, 0, 0⟩, ⟨8, 321, 13, 769293, 837020, 7441167421, 2555182268, 0⟩, ⟨9, 271, 11, 837021, 891328, 9706189136, 7557421796, 0⟩, ⟨10, 274, 11, 891329, 949938, 0, 0, 0⟩, ⟨10, 279, 11, 949939, 1036903, 0, 0, 0⟩, ⟨10, 278, 10, 1036904, 1111083, 80018729077, 73124172887, 0⟩, ⟨10, 282, 10, 1111084, 1206543, 18388424391, 15727478590, 0⟩, ⟨10, 266, 7, 1206544, 1356510, 244391699311, 242350774262, 0⟩, ⟨5, 217, 2, 1356511, 6000000, 0, 0, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 5) || ((i == 8) || ((i == 9) || ((i == 10))))
private def pSt_g3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (451242, 72464546, 24898720, 13846880124)
  | 8 => (740673, 149135747, 46282921, 36070090357)
  | 9 => (448800, 75139240, 23915780, 15077836840)
  | 10 => (521160, 88370504, 30077898, 17843330912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_4 : checkProfileCanon false 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_9.symm | inr hi => subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_4_8.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_4_9.symm | inr hi => subst hi; exact hst_g3_1_4_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_12_5 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_42
private theorem hst_g3_1_12_11 : statsWU 291 115 56 = (801990, 138771060, 59383018, 27914712030) := groupStats_291_115_56
private theorem hst_g3_1_12_12 : statsWU 263 115 56 = (706230, 112197660, 52059506, 20534345190) := groupStats_263_115_56
private def ivs_g3_1_12 : List AQInterval := [⟨11, 318, 10, 1572849, 1760662, 0, 0, 0⟩, ⟨12, 286, 8, 1760663, 2035254, 48632960821, 41435739584, 0⟩, ⟨12, 288, 7, 2035255, 2418325, 98262866989, 94717875009, 0⟩, ⟨12, 243, 3, 2418326, 3422684, 534027993757, 533024256515, 0⟩, ⟨5, 271, 3, 3422685, 6000000, 0, 0, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 5) || ((i == 11) || ((i == 12)))
private def pSt_g3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (436106, 68279442, 24043536, 12689619404)
  | 11 => (801990, 138771060, 59383018, 27914712030)
  | 12 => (706230, 112197660, 52059506, 20534345190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_12 : checkProfileCanon false 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_11.symm | inr hi => subst hi; exact hpT_g3_1_12.symm)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_12_11.symm | inr hi => subst hi; exact hst_g3_1_12_12.symm)
    (by decide +kernel)

private theorem hst_g3_1_13_0 : statsWU 178 68 31 = (176320, 18564976, 7686832, 2281672912) := groupStats_178_68_31
private theorem hst_g3_1_13_5 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_42
private theorem hst_g3_1_13_13 : statsWU 204 77 35 = (257742, 31048494, 12734400, 4369214004) := groupStats_204_77_35
private def ivs_g3_1_13 : List AQInterval := [⟨13, 216, 6, 1703920, 1807065, 31182819353, 30379210986, 0⟩, ⟨13, 222, 6, 1807066, 2024245, 7007933867, 6175448174, 0⟩, ⟨0, 199, 5, 2024246, 2298242, 0, 0, 0⟩, ⟨0, 193, 4, 2298243, 2716903, 13097003016, 12612925439, 0⟩, ⟨0, 154, 1, 2716904, 5840956, 165763467078, 165658974366, 0⟩, ⟨5, 369, 5, 5840957, 6000000, 0, 0, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13)))
private def pSt_g3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (176320, 18564976, 7686832, 2281672912)
  | 5 => (434214, 67764818, 23936638, 12549641676)
  | 13 => (257742, 31048494, 12734400, 4369214004)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_13 : checkProfileCanon false 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => subst hi; exact hpT_g3_1_13.symm)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_13_5.symm | inr hi => subst hi; exact hst_g3_1_13_13.symm)
    (by decide +kernel)

private theorem hst_g3_1_14_0 : statsWU 177 68 31 = (175104, 18348528, 7632096, 2243145168) := groupStats_177_68_31
private def ivs_g3_1_14 : List AQInterval := [⟨0, 192, 5, 1834991, 2016632, 13722416660, 13254406949, 0⟩, ⟨0, 199, 5, 2016633, 2286806, 0, 0, 0⟩, ⟨0, 193, 4, 2286807, 2691948, 22306031194, 21824068660, 0⟩, ⟨0, 187, 3, 2691949, 3332914, 56568943595, 56181468261, 0⟩, ⟨0, 182, 2, 3332915, 6000000, 0, 0, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (175104, 18348528, 7632096, 2243145168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_14 : checkProfileCanon false 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_15_0 : statsWU 176 68 31 = (173888, 18133296, 7577360, 2205049104) := groupStats_176_68_31
private def ivs_g3_1_15 : List AQInterval := [⟨0, 199, 5, 1966062, 2274677, 0, 0, 0⟩, ⟨0, 192, 4, 2274678, 2646401, 18304724006, 17832434454, 0⟩, ⟨0, 203, 4, 2646402, 3140163, 0, 0, 0⟩, ⟨0, 151, 1, 3140164, 6000000, 76360771030, 76367406584, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (173888, 18133296, 7577360, 2205049104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_15 : checkProfileCanon false 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_16_0 : statsWU 175 68 31 = (172672, 17919280, 7522624, 2167382288) := groupStats_175_68_31
private def ivs_g3_1_16 : List AQInterval := [⟨0, 205, 5, 2097133, 2409568, 0, 0, 0⟩, ⟨0, 196, 4, 2409569, 2837538, 5342508836, 4960211423, 0⟩, ⟨0, 189, 3, 2837539, 3467792, 38783832900, 38338670673, 0⟩, ⟨0, 185, 2, 3467793, 6000000, 0, 0, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (172672, 17919280, 7522624, 2167382288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_16 : checkProfileCanon false 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_16_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_17_0 : statsWU 174 68 31 = (171456, 17706480, 7467888, 2130142288) := groupStats_174_68_31
private def ivs_g3_1_17 : List AQInterval := [⟨0, 191, 4, 2228204, 2533944, 34364932067, 33772861224, 0⟩, ⟨0, 201, 4, 2533945, 3008256, 12551714359, 12165992173, 0⟩, ⟨0, 193, 3, 3008257, 3724758, 26652679658, 26210860697, 0⟩, ⟨0, 186, 2, 3724759, 6000000, 0, 0, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (171456, 17706480, 7467888, 2130142288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_17 : checkProfileCanon false 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_17_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_18_0 : statsWU 173 68 31 = (170240, 17494896, 7413152, 2093326672) := groupStats_173_68_31
private def ivs_g3_1_18 : List AQInterval := [⟨0, 197, 4, 2359275, 2802833, 24424429764, 23885409171, 0⟩, ⟨0, 188, 3, 2802834, 3344218, 50828155422, 49781696932, 0⟩, ⟨0, 178, 2, 3344219, 4468560, 80038821143, 79793232618, 0⟩, ⟨0, 187, 2, 4468561, 6000000, 0, 0, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170240, 17494896, 7413152, 2093326672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_18 : checkProfileCanon false 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_19_0 : statsWU 172 68 31 = (169024, 17284528, 7358416, 2056933008) := groupStats_172_68_31
private def ivs_g3_1_19 : List AQInterval := [⟨0, 202, 4, 2490346, 3019794, 12793105863, 12401884124, 0⟩, ⟨0, 193, 3, 3019795, 3702635, 28085820644, 27636113682, 0⟩, ⟨0, 155, 1, 3702636, 6000000, 113000770258, 112919261963, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (169024, 17284528, 7358416, 2056933008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_19 : checkProfileCanon false 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_20_0 : statsWU 171 68 31 = (167808, 17075376, 7303680, 2020958864) := groupStats_171_68_31
private def ivs_g3_1_20 : List AQInterval := [⟨0, 206, 4, 2621417, 3194565, 0, 0, 0⟩, ⟨0, 197, 3, 3194566, 3955151, 14957692760, 14587990148, 0⟩, ⟨0, 154, 1, 3955152, 6000000, 78344507729, 78310540762, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167808, 17075376, 7303680, 2020958864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_20 : checkProfileCanon false 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_20_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_21_0 : statsWU 170 68 31 = (166592, 16867440, 7248944, 1985401808) := groupStats_170_68_31
private def ivs_g3_1_21 : List AQInterval := [⟨0, 211, 4, 2752488, 3311611, 2422336679, 2059122932, 0⟩, ⟨0, 199, 3, 3311612, 4100575, 280474122, 0, 0⟩, ⟨0, 154, 1, 4100576, 6000000, 96013406676, 95971351698, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (166592, 16867440, 7248944, 1985401808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_21 : checkProfileCanon false 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_21_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_22_0 : statsWU 169 68 31 = (165376, 16660720, 7194208, 1950259408) := groupStats_169_68_31
private def ivs_g3_1_22 : List AQInterval := [⟨0, 190, 3, 2883559, 3430939, 46231436828, 45740229985, 0⟩, ⟨0, 202, 3, 3430940, 4240736, 0, 0, 0⟩, ⟨0, 155, 1, 4240737, 6000000, 89969283488, 89915411795, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165376, 16660720, 7194208, 1950259408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_22 : checkProfileCanon false 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_23_0 : statsWU 168 68 31 = (164160, 16455216, 7139472, 1915529232) := groupStats_168_68_31
private def ivs_g3_1_23 : List AQInterval := [⟨0, 194, 3, 3014630, 3687646, 34572500224, 34121221229, 0⟩, ⟨0, 181, 2, 3687647, 4569271, 71599052533, 71235861766, 0⟩, ⟨0, 193, 2, 4569272, 6000000, 0, 0, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164160, 16455216, 7139472, 1915529232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_23 : checkProfileCanon false 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_24_0 : statsWU 167 68 31 = (162944, 16250928, 7084736, 1881208848) := groupStats_167_68_31
private def ivs_g3_1_24 : List AQInterval := [⟨0, 198, 3, 3145701, 3920896, 25582590806, 25221036755, 0⟩, ⟨0, 185, 2, 3920897, 5043064, 49052927019, 48770188195, 0⟩, ⟨0, 194, 2, 5043065, 6000000, 0, 0, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (162944, 16250928, 7084736, 1881208848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_24 : checkProfileCanon false 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_25_0 : statsWU 166 68 31 = (161728, 16047856, 7030000, 1847295824) := groupStats_166_68_31
private def ivs_g3_1_25 : List AQInterval := [⟨0, 202, 3, 3276772, 4130182, 19174766436, 18821958876, 0⟩, ⟨0, 188, 2, 4130183, 5383769, 30262207520, 30025436130, 0⟩, ⟨0, 194, 2, 5383770, 6000000, 0, 0, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (161728, 16047856, 7030000, 1847295824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_25 : checkProfileCanon false 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_26_0 : statsWU 165 68 31 = (160512, 15846000, 6975264, 1813787728) := groupStats_165_68_31
private def ivs_g3_1_26 : List AQInterval := [⟨0, 205, 3, 3407843, 4312005, 7535916641, 7239903898, 0⟩, ⟨0, 191, 2, 4312006, 5656873, 20739474163, 20502311423, 0⟩, ⟨0, 195, 2, 5656874, 6000000, 0, 0, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (160512, 15846000, 6975264, 1813787728)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_26 : checkProfileCanon false 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_27_0 : statsWU 164 68 31 = (159296, 15645360, 6920528, 1780682128) := groupStats_164_68_31
private def ivs_g3_1_27 : List AQInterval := [⟨0, 209, 3, 3538914, 4470170, 6531623316, 6245341188, 0⟩, ⟨0, 194, 2, 4470171, 5872884, 19125345797, 18907628717, 0⟩, ⟨0, 195, 2, 5872885, 6000000, 0, 0, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (159296, 15645360, 6920528, 1780682128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_27 : checkProfileCanon false 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_28_0 : statsWU 163 68 31 = (158080, 15445936, 6865792, 1747976592) := groupStats_163_68_31
private def ivs_g3_1_28 : List AQInterval := [⟨0, 212, 3, 3669985, 4609864, 0, 0, 0⟩, ⟨0, 195, 2, 4609865, 6000000, 0, 0, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (158080, 15445936, 6865792, 1747976592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_28 : checkProfileCanon false 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_29_0 : statsWU 162 68 31 = (156864, 15247728, 6811056, 1715668688) := groupStats_162_68_31
private def ivs_g3_1_29 : List AQInterval := [⟨0, 215, 3, 3801056, 4688601, 0, 0, 0⟩, ⟨0, 195, 2, 4688602, 6000000, 0, 0, 0⟩]
private def mask_g3_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156864, 15247728, 6811056, 1715668688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_29 : checkProfileCanon false 29 3 1 ivs_g3_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_29) (mask := mask_g3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_30_0 : statsWU 161 68 31 = (155648, 15050736, 6756320, 1683755984) := groupStats_161_68_31
private def ivs_g3_1_30 : List AQInterval := [⟨0, 184, 2, 3932127, 4901499, 49155668544, 48846517800, 0⟩, ⟨0, 195, 2, 4901500, 6000000, 0, 0, 0⟩]
private def mask_g3_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155648, 15050736, 6756320, 1683755984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_30 : checkProfileCanon false 30 3 1 ivs_g3_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_30) (mask := mask_g3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_31_0 : statsWU 160 68 31 = (154432, 14854960, 6701584, 1652236048) := groupStats_160_68_31
private def ivs_g3_1_31 : List AQInterval := [⟨0, 187, 2, 4063198, 5172752, 42637915734, 42362799091, 0⟩, ⟨0, 195, 2, 5172753, 6000000, 0, 0, 0⟩]
private def mask_g3_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154432, 14854960, 6701584, 1652236048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_31 : checkProfileCanon false 31 3 1 ivs_g3_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_31) (mask := mask_g3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_32_0 : statsWU 159 68 31 = (153216, 14660400, 6646848, 1621106448) := groupStats_159_68_31
private def ivs_g3_1_32 : List AQInterval := [⟨0, 190, 2, 4194269, 5428981, 36688172695, 36418596735, 0⟩, ⟨0, 195, 2, 5428982, 6000000, 0, 0, 0⟩]
private def mask_g3_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (153216, 14660400, 6646848, 1621106448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_32 : checkProfileCanon false 32 3 1 ivs_g3_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_32) (mask := mask_g3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_33_0 : statsWU 158 68 31 = (152000, 14467056, 6592112, 1590364752) := groupStats_158_68_31
private def ivs_g3_1_33 : List AQInterval := [⟨0, 193, 2, 4325340, 5655316, 32797311084, 32497603769, 0⟩, ⟨0, 195, 2, 5655317, 6000000, 0, 0, 0⟩]
private def mask_g3_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (152000, 14467056, 6592112, 1590364752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_33 : checkProfileCanon false 33 3 1 ivs_g3_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_33) (mask := mask_g3_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_34_0 : statsWU 157 68 31 = (150784, 14274928, 6537376, 1560008528) := groupStats_157_68_31
private def ivs_g3_1_34 : List AQInterval := [⟨0, 196, 2, 4456411, 5869817, 29325325556, 29044473026, 0⟩, ⟨0, 195, 2, 5869818, 6000000, 0, 0, 0⟩]
private def mask_g3_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150784, 14274928, 6537376, 1560008528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_34 : checkProfileCanon false 34 3 1 ivs_g3_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_34) (mask := mask_g3_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_35_0 : statsWU 156 68 31 = (149568, 14084016, 6482640, 1530035344) := groupStats_156_68_31
private def ivs_g3_1_35 : List AQInterval := [⟨0, 196, 2, 4587482, 6000000, 6203340055, 6007594637, 0⟩]
private def mask_g3_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149568, 14084016, 6482640, 1530035344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_35 : checkProfileCanon false 35 3 1 ivs_g3_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_35) (mask := mask_g3_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_36_0 : statsWU 155 68 31 = (148352, 13894320, 6427904, 1500442768) := groupStats_155_68_31
private def ivs_g3_1_36 : List AQInterval := [⟨0, 196, 2, 4718553, 6000000, 0, 0, 0⟩]
private def mask_g3_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148352, 13894320, 6427904, 1500442768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_36 : checkProfileCanon false 36 3 1 ivs_g3_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_36) (mask := mask_g3_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_37_0 : statsWU 154 68 31 = (147136, 13705840, 6373168, 1471228368) := groupStats_154_68_31
private def ivs_g3_1_37 : List AQInterval := [⟨0, 196, 2, 4849624, 6000000, 0, 0, 0⟩]
private def mask_g3_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147136, 13705840, 6373168, 1471228368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_37 : checkProfileCanon false 37 3 1 ivs_g3_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_37) (mask := mask_g3_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_38_0 : statsWU 153 68 31 = (145920, 13518576, 6318432, 1442389712) := groupStats_153_68_31
private def ivs_g3_1_38 : List AQInterval := [⟨0, 196, 2, 4980695, 6000000, 0, 0, 0⟩]
private def mask_g3_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145920, 13518576, 6318432, 1442389712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_38 : checkProfileCanon false 38 3 1 ivs_g3_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_38) (mask := mask_g3_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_39_0 : statsWU 152 68 31 = (144704, 13332528, 6263696, 1413924368) := groupStats_152_68_31
private def ivs_g3_1_39 : List AQInterval := [⟨0, 196, 2, 5111766, 6000000, 0, 0, 0⟩]
private def mask_g3_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144704, 13332528, 6263696, 1413924368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_39 : checkProfileCanon false 39 3 1 ivs_g3_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_39) (mask := mask_g3_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_40_0 : statsWU 151 68 31 = (143488, 13147696, 6208960, 1385829904) := groupStats_151_68_31
private def ivs_g3_1_40 : List AQInterval := [⟨0, 196, 2, 5242837, 6000000, 0, 0, 0⟩]
private def mask_g3_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (143488, 13147696, 6208960, 1385829904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_40 : checkProfileCanon false 40 3 1 ivs_g3_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_40) (mask := mask_g3_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_41_0 : statsWU 150 68 31 = (142272, 12964080, 6154224, 1358103888) := groupStats_150_68_31
private def ivs_g3_1_41 : List AQInterval := [⟨0, 197, 2, 5373908, 6000000, 0, 0, 0⟩]
private def mask_g3_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142272, 12964080, 6154224, 1358103888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_41 : checkProfileCanon false 41 3 1 ivs_g3_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_41) (mask := mask_g3_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_41_0.symm)
    (by decide +kernel)

theorem groupLo_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 41) (hok : d < 5 ∨ 12 ≤ d) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, hpr_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, hpr_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, hpr_g3_1_4⟩
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g3_1_12, hpr_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, hpr_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, hpr_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, hpr_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, hpr_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, hpr_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, hpr_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, hpr_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, hpr_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, hpr_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, hpr_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, hpr_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, hpr_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, hpr_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, hpr_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, hpr_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, hpr_g3_1_28⟩
  | 29 => exact ⟨ivs_g3_1_29, hpr_g3_1_29⟩
  | 30 => exact ⟨ivs_g3_1_30, hpr_g3_1_30⟩
  | 31 => exact ⟨ivs_g3_1_31, hpr_g3_1_31⟩
  | 32 => exact ⟨ivs_g3_1_32, hpr_g3_1_32⟩
  | 33 => exact ⟨ivs_g3_1_33, hpr_g3_1_33⟩
  | 34 => exact ⟨ivs_g3_1_34, hpr_g3_1_34⟩
  | 35 => exact ⟨ivs_g3_1_35, hpr_g3_1_35⟩
  | 36 => exact ⟨ivs_g3_1_36, hpr_g3_1_36⟩
  | 37 => exact ⟨ivs_g3_1_37, hpr_g3_1_37⟩
  | 38 => exact ⟨ivs_g3_1_38, hpr_g3_1_38⟩
  | 39 => exact ⟨ivs_g3_1_39, hpr_g3_1_39⟩
  | 40 => exact ⟨ivs_g3_1_40, hpr_g3_1_40⟩
  | 41 => exact ⟨ivs_g3_1_41, hpr_g3_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
