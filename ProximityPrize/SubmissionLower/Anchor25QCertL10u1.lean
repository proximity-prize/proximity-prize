import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup44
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

private abbrev pB_g10_1_4 := baseRank_64_35
private abbrev pT_g10_1_4 := tailRank_64_35
private theorem hpT_g10_1_4 : buildWUTables 64 35 = (pB_g10_1_4, pT_g10_1_4) := rank_eq_64_35
private abbrev pB_g10_1_5 := baseRank_78_42
private abbrev pT_g10_1_5 := tailRank_78_42
private theorem hpT_g10_1_5 : buildWUTables 78 42 = (pB_g10_1_5, pT_g10_1_5) := rank_eq_78_42
private abbrev pB_g10_1_17 := baseRank_59_30
private abbrev pT_g10_1_17 := tailRank_59_30
private theorem hpT_g10_1_17 : buildWUTables 59 30 = (pB_g10_1_17, pT_g10_1_17) := rank_eq_59_30
private abbrev pB_g10_1_19 := baseRank_74_37
private abbrev pT_g10_1_19 := tailRank_74_37
private theorem hpT_g10_1_19 : buildWUTables 74 37 = (pB_g10_1_19, pT_g10_1_19) := rank_eq_74_37
private abbrev pB_g10_1_20 := baseRank_73_37
private abbrev pT_g10_1_20 := tailRank_73_37
private theorem hpT_g10_1_20 : buildWUTables 73 37 = (pB_g10_1_20, pT_g10_1_20) := rank_eq_73_37
private abbrev pB_g10_1_36 := baseRank_90_46
private abbrev pT_g10_1_36 := tailRank_90_46
private theorem hpT_g10_1_36 : buildWUTables 90 46 = (pB_g10_1_36, pT_g10_1_36) := rank_eq_90_46
private abbrev pB_g10_1_38 := baseRank_102_53
private abbrev pT_g10_1_38 := tailRank_102_53
private theorem hpT_g10_1_38 : buildWUTables 102 53 = (pB_g10_1_38, pT_g10_1_38) := rank_eq_102_53
private abbrev pB_g10_1_40 := baseRank_64_33
private abbrev pT_g10_1_40 := tailRank_64_33
private theorem hpT_g10_1_40 : buildWUTables 64 33 = (pB_g10_1_40, pT_g10_1_40) := rank_eq_64_33
private abbrev pB_g10_1_51 := baseRank_83_42
private abbrev pT_g10_1_51 := tailRank_83_42
private theorem hpT_g10_1_51 : buildWUTables 83 42 = (pB_g10_1_51, pT_g10_1_51) := rank_eq_83_42
private abbrev pB_g10_1_53 := baseRank_108_56
private abbrev pT_g10_1_53 := tailRank_108_56
private theorem hpT_g10_1_53 : buildWUTables 108 56 = (pB_g10_1_53, pT_g10_1_53) := rank_eq_108_56
private abbrev pB_g10_1_54 := baseRank_81_42
private abbrev pT_g10_1_54 := tailRank_81_42
private theorem hpT_g10_1_54 : buildWUTables 81 42 = (pB_g10_1_54, pT_g10_1_54) := rank_eq_81_42
private abbrev pB_g10_1_57 := baseRank_80_43
private abbrev pT_g10_1_57 := tailRank_80_43
private theorem hpT_g10_1_57 : buildWUTables 80 43 = (pB_g10_1_57, pT_g10_1_57) := rank_eq_80_43
private abbrev pB_g10_1_58 := baseRank_81_41
private abbrev pT_g10_1_58 := tailRank_81_41
private theorem hpT_g10_1_58 : buildWUTables 81 41 = (pB_g10_1_58, pT_g10_1_58) := rank_eq_81_41
private abbrev pB_g10_1_59 := baseRank_102_53
private abbrev pT_g10_1_59 := tailRank_102_53
private theorem hpT_g10_1_59 : buildWUTables 102 53 = (pB_g10_1_59, pT_g10_1_59) := rank_eq_102_53
private abbrev pB_g10_1_60 := baseRank_81_42
private abbrev pT_g10_1_60 := tailRank_81_42
private theorem hpT_g10_1_60 : buildWUTables 81 42 = (pB_g10_1_60, pT_g10_1_60) := rank_eq_81_42
private abbrev pB_g10_1_61 := baseRank_112_54
private abbrev pT_g10_1_61 := tailRank_112_54
private theorem hpT_g10_1_61 : buildWUTables 112 54 = (pB_g10_1_61, pT_g10_1_61) := rank_eq_112_54
private def pTbl_g10_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 4 => (pB_g10_1_4, pT_g10_1_4)
  | 5 => (pB_g10_1_5, pT_g10_1_5)
  | 17 => (pB_g10_1_17, pT_g10_1_17)
  | 19 => (pB_g10_1_19, pT_g10_1_19)
  | 20 => (pB_g10_1_20, pT_g10_1_20)
  | 36 => (pB_g10_1_36, pT_g10_1_36)
  | 38 => (pB_g10_1_38, pT_g10_1_38)
  | 40 => (pB_g10_1_40, pT_g10_1_40)
  | 51 => (pB_g10_1_51, pT_g10_1_51)
  | 53 => (pB_g10_1_53, pT_g10_1_53)
  | 54 => (pB_g10_1_54, pT_g10_1_54)
  | 57 => (pB_g10_1_57, pT_g10_1_57)
  | 58 => (pB_g10_1_58, pT_g10_1_58)
  | 59 => (pB_g10_1_59, pT_g10_1_59)
  | 60 => (pB_g10_1_60, pT_g10_1_60)
  | 61 => (pB_g10_1_61, pT_g10_1_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_1_9_5 : statsWU 275 78 42 = (379200, 59321200, 19230380, 11105393200) := groupStats_275_78_42
private theorem hst_g10_1_9_36 : statsWU 296 90 46 = (533232, 90543111, 31161090, 18289814751) := groupStats_296_90_46
private theorem hst_g10_1_9_51 : statsWU 291 83 42 = (452403, 74940271, 24414110, 14847375529) := groupStats_291_83_42
private def ivs_g10_1_9 : List AQInterval := [⟨36, 263, 4, 1161429, 1827471, 12518559587, 10935487572, 0⟩, ⟨5, 243, 3, 1827472, 2345791, 36016442269, 34705338210, 0⟩, ⟨51, 263, 3, 2345792, 2854923, 51683402384, 50218938808, 0⟩, ⟨51, 273, 3, 2854924, 3399467, 10684156153, 9821872604, 0⟩, ⟨5, 222, 1, 3399468, 6000000, 0, 0, 0⟩]
private def mask_g10_1_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379200, 59321200, 19230380, 11105393200)
  | 36 => (533232, 90543111, 31161090, 18289814751)
  | 51 => (452403, 74940271, 24414110, 14847375529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_9 : checkProfileCanon false 9 10 1 ivs_g10_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_9) (mask := mask_g10_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_9_36.symm | inr hi => subst hi; exact hst_g10_1_9_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_10_5 : statsWU 274 78 42 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_42
private theorem hst_g10_1_10_36 : statsWU 295 90 46 = (531116, 89916775, 31034475, 18104419295) := groupStats_295_90_46
private theorem hst_g10_1_10_51 : statsWU 290 83 42 = (450597, 74414725, 24314479, 14694441643) := groupStats_290_83_42
private def ivs_g10_1_10 : List AQInterval := [⟨36, 267, 4, 1292500, 1921839, 0, 0, 0⟩, ⟨5, 245, 3, 1921840, 2452269, 29050641445, 28137150860, 0⟩, ⟨51, 265, 3, 2452270, 2979755, 38262916330, 36994618269, 0⟩, ⟨36, 277, 3, 2979756, 3502347, 21807322849, 20574936346, 0⟩, ⟨5, 225, 1, 3502348, 6000000, 295265479912, 294942627414, 0⟩]
private def mask_g10_1_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (377600, 58881200, 19147440, 10984393200)
  | 36 => (531116, 89916775, 31034475, 18104419295)
  | 51 => (450597, 74414725, 24314479, 14694441643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_10 : checkProfileCanon false 10 10 1 ivs_g10_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_10) (mask := mask_g10_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_10_36.symm | inr hi => subst hi; exact hst_g10_1_10_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_11_5 : statsWU 273 78 42 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_42
private theorem hst_g10_1_11_36 : statsWU 294 90 46 = (529000, 89292555, 30907860, 17920274395) := groupStats_294_90_46
private theorem hst_g10_1_11_51 : statsWU 289 83 42 = (448791, 73890985, 24214848, 14542557043) := groupStats_289_83_42
private def ivs_g10_1_11 : List AQInterval := [⟨5, 238, 3, 1423571, 1949533, 76010902115, 74418727577, 0⟩, ⟨5, 245, 3, 1949534, 2485018, 14787026797, 13908403682, 0⟩, ⟨51, 265, 3, 2485019, 3011757, 21486792302, 20512512789, 0⟩, ⟨36, 278, 3, 3011758, 3528694, 31131235751, 29855198197, 0⟩, ⟨5, 249, 2, 3528695, 4372411, 106070299556, 105558690393, 0⟩, ⟨5, 259, 2, 4372412, 6000000, 0, 0, 0⟩]
private def mask_g10_1_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376000, 58442800, 19064500, 10864271600)
  | 36 => (529000, 89292555, 30907860, 17920274395)
  | 51 => (448791, 73890985, 24214848, 14542557043)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_11 : checkProfileCanon false 11 10 1 ivs_g10_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_11) (mask := mask_g10_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_11_36.symm | inr hi => subst hi; exact hst_g10_1_11_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_12_5 : statsWU 272 78 42 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_42
private theorem hst_g10_1_12_36 : statsWU 293 90 46 = (526884, 88670451, 30781245, 17737375819) := groupStats_293_90_46
private theorem hst_g10_1_12_51 : statsWU 288 83 42 = (446985, 73369051, 24115217, 14391718117) := groupStats_288_83_42
private def ivs_g10_1_12 : List AQInterval := [⟨5, 243, 3, 1554642, 2207111, 64608974474, 63361135476, 0⟩, ⟨5, 250, 3, 2207112, 2737777, 172269738, 0, 0⟩, ⟨51, 270, 3, 2737778, 3277564, 3153483706, 2299544337, 0⟩, ⟨36, 283, 3, 3277565, 3819212, 0, 0, 0⟩, ⟨5, 229, 1, 3819213, 6000000, 328698532376, 328367433847, 0⟩]
private def mask_g10_1_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374400, 58006000, 18981560, 10745025200)
  | 36 => (526884, 88670451, 30781245, 17737375819)
  | 51 => (446985, 73369051, 24115217, 14391718117)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_12 : checkProfileCanon false 12 10 1 ivs_g10_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_12) (mask := mask_g10_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_12_36.symm | inr hi => subst hi; exact hst_g10_1_12_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_13_5 : statsWU 271 78 42 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_42
private theorem hst_g10_1_13_36 : statsWU 292 90 46 = (524768, 88050463, 30654630, 17555719335) := groupStats_292_90_46
private theorem hst_g10_1_13_51 : statsWU 287 83 42 = (445179, 72848923, 24015586, 14241921253) := groupStats_287_83_42
private def ivs_g10_1_13 : List AQInterval := [⟨5, 246, 3, 1685713, 2396764, 47527660220, 46512203520, 0⟩, ⟨51, 263, 3, 2396765, 2872493, 34093535132, 33071827633, 0⟩, ⟨51, 272, 3, 2872494, 3362931, 0, 0, 0⟩, ⟨36, 285, 3, 3362932, 3866136, 12203062733, 9616983706, 0⟩, ⟨5, 253, 2, 3866137, 4682887, 84116757997, 83610745286, 0⟩, ⟨5, 262, 2, 4682888, 6000000, 0, 0, 0⟩]
private def mask_g10_1_13 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372800, 57570800, 18898620, 10626650800)
  | 36 => (524768, 88050463, 30654630, 17555719335)
  | 51 => (445179, 72848923, 24015586, 14241921253)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_13 : checkProfileCanon false 13 10 1 ivs_g10_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_13) (mask := mask_g10_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_13_36.symm | inr hi => subst hi; exact hst_g10_1_13_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_14_5 : statsWU 270 78 42 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_42
private theorem hst_g10_1_14_36 : statsWU 291 90 46 = (522652, 87432591, 30528015, 17375300711) := groupStats_291_90_46
private theorem hst_g10_1_14_51 : statsWU 286 83 42 = (443373, 72330601, 23915955, 14093162839) := groupStats_286_83_42
private def ivs_g10_1_14 : List AQInterval := [⟨5, 249, 3, 1816784, 2560038, 33795277896, 32856970015, 0⟩, ⟨51, 266, 3, 2560039, 3054284, 14168504397, 13160094167, 0⟩, ⟨36, 278, 3, 3054285, 3549123, 12017807213, 11025392686, 0⟩, ⟨36, 288, 3, 3549124, 4001599, 0, 0, 0⟩, ⟨5, 255, 2, 4001600, 4760317, 87386119744, 86631422057, 0⟩, ⟨5, 263, 2, 4760318, 6000000, 0, 0, 0⟩]
private def mask_g10_1_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371200, 57137200, 18815680, 10509145200)
  | 36 => (522652, 87432591, 30528015, 17375300711)
  | 51 => (443373, 72330601, 23915955, 14093162839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_14 : checkProfileCanon false 14 10 1 ivs_g10_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_14) (mask := mask_g10_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_14_36.symm | inr hi => subst hi; exact hst_g10_1_14_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_15_5 : statsWU 269 78 42 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_42
private theorem hst_g10_1_15_36 : statsWU 290 90 46 = (520536, 86816835, 30401400, 17196115715) := groupStats_290_90_46
private theorem hst_g10_1_15_51 : statsWU 285 83 42 = (441567, 71814085, 23816324, 13945439263) := groupStats_285_83_42
private def ivs_g10_1_15 : List AQInterval := [⟨5, 251, 3, 1947855, 2697610, 16724673396, 15893984036, 0⟩, ⟨51, 269, 3, 2697611, 3206858, 8168730402, 7016365665, 0⟩, ⟨36, 281, 3, 3206859, 3709259, 0, 0, 0⟩, ⟨36, 290, 3, 3709260, 4055033, 0, 0, 0⟩, ⟨5, 254, 2, 4055034, 4656094, 78581600561, 77967867466, 0⟩, ⟨5, 264, 2, 4656095, 6000000, 0, 0, 0⟩]
private def mask_g10_1_15 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 56705200, 18732740, 10392505200)
  | 36 => (520536, 86816835, 30401400, 17196115715)
  | 51 => (441567, 71814085, 23816324, 13945439263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_15 : checkProfileCanon false 15 10 1 ivs_g10_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_15) (mask := mask_g10_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_15_36.symm | inr hi => subst hi; exact hst_g10_1_15_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_16_5 : statsWU 268 78 42 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_42
private theorem hst_g10_1_16_17 : statsWU 223 59 30 = (180885, 22764695, 6940590, 3449187875) := groupStats_223_59_30
private theorem hst_g10_1_16_20 : statsWU 207 73 37 = (241129, 29192778, 11365401, 4153405548) := groupStats_207_73_37
private def ivs_g10_1_16 : List AQInterval := [⟨5, 253, 3, 2078926, 2818547, 1646281811, 925679882, 0⟩, ⟨17, 208, 2, 2818548, 3331604, 21138192013, 20766016278, 0⟩, ⟨17, 215, 2, 3331605, 3937474, 0, 0, 0⟩, ⟨20, 211, 2, 3937475, 4722198, 2323793768, 2016354384, 0⟩, ⟨5, 266, 2, 4722199, 6000000, 0, 0, 0⟩]
private def mask_g10_1_16 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 20)))
private def pSt_g10_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368000, 56274800, 18649800, 10276727600)
  | 17 => (180885, 22764695, 6940590, 3449187875)
  | 20 => (241129, 29192778, 11365401, 4153405548)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_16 : checkProfileCanon false 16 10 1 ivs_g10_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_16) (mask := mask_g10_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_17.symm | inr hi => subst hi; exact hpT_g10_1_20.symm)
    (by intro i hi; unfold mask_g10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_16_17.symm | inr hi => subst hi; exact hst_g10_1_16_20.symm)
    (by decide +kernel)

private theorem hst_g10_1_17_4 : statsWU 242 64 35 = (229779, 31380987, 9569296, 5158981773) := groupStats_242_64_35
private theorem hst_g10_1_17_5 : statsWU 267 78 42 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_42
private theorem hst_g10_1_17_17 : statsWU 222 59 30 = (179955, 22557305, 6904165, 3402939905) := groupStats_222_59_30
private theorem hst_g10_1_17_20 : statsWU 206 73 37 = (239723, 28901736, 11297210, 4093159854) := groupStats_206_73_37
private def ivs_g10_1_17 : List AQInterval := [⟨5, 256, 3, 2209997, 2885647, 0, 0, 0⟩, ⟨17, 208, 2, 2885648, 3376706, 12779315330, 12490945447, 0⟩, ⟨4, 229, 2, 3376707, 3953649, 21197603675, 20714338161, 0⟩, ⟨20, 211, 2, 3953650, 4716376, 1094050939, 787494664, 0⟩, ⟨5, 232, 1, 4716377, 6000000, 270586965102, 270276928978, 0⟩]
private def mask_g10_1_17 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 17) || ((i == 20))))
private def pSt_g10_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (229779, 31380987, 9569296, 5158981773)
  | 5 => (366400, 55846000, 18566860, 10161809200)
  | 17 => (179955, 22557305, 6904165, 3402939905)
  | 20 => (239723, 28901736, 11297210, 4093159854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_17 : checkProfileCanon false 17 10 1 ivs_g10_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_17) (mask := mask_g10_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_17.symm | inr hi => subst hi; exact hpT_g10_1_20.symm)
    (by intro i hi; unfold mask_g10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_17_17.symm | inr hi => subst hi; exact hst_g10_1_17_20.symm)
    (by decide +kernel)

private theorem hst_g10_1_18_4 : statsWU 241 64 35 = (228690, 31117449, 9523008, 5095205577) := groupStats_241_64_35
private theorem hst_g10_1_18_5 : statsWU 266 78 42 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_42
private theorem hst_g10_1_18_17 : statsWU 221 59 30 = (179025, 22350845, 6867740, 3357105785) := groupStats_221_59_30
private theorem hst_g10_1_18_20 : statsWU 205 73 37 = (238317, 28612100, 11229019, 4033494838) := groupStats_205_73_37
private theorem hst_g10_1_18_36 : statsWU 287 90 46 = (514188, 84982263, 30021555, 16665920175) := groupStats_287_90_46
private theorem hst_g10_1_18_51 : statsWU 282 83 42 = (436149, 70275373, 23517431, 13508441443) := groupStats_282_83_42
private def ivs_g10_1_18 : List AQInterval := [⟨51, 267, 3, 2341068, 2974812, 50494972156, 48772574043, 0⟩, ⟨17, 209, 2, 2974813, 3456253, 9042833568, 8741073200, 0⟩, ⟨4, 230, 2, 3456254, 4035537, 17554793616, 17184626209, 0⟩, ⟨20, 212, 2, 4035538, 4775522, 0, 0, 0⟩, ⟨36, 279, 2, 4775523, 5886811, 102328524687, 101627265729, 0⟩, ⟨5, 268, 2, 5886812, 6000000, 0, 0, 0⟩]
private def mask_g10_1_18 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 17) || ((i == 20) || ((i == 36) || ((i == 51))))))
private def pSt_g10_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (228690, 31117449, 9523008, 5095205577)
  | 5 => (364800, 55418800, 18483920, 10047746800)
  | 17 => (179025, 22350845, 6867740, 3357105785)
  | 20 => (238317, 28612100, 11229019, 4033494838)
  | 36 => (514188, 84982263, 30021555, 16665920175)
  | 51 => (436149, 70275373, 23517431, 13508441443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_18 : checkProfileCanon false 18 10 1 ivs_g10_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_18) (mask := mask_g10_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_18_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_18_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_18_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_18_36.symm | inr hi => subst hi; exact hst_g10_1_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_19_17 : statsWU 220 59 30 = (178095, 22145315, 6831315, 3311683655) := groupStats_220_59_30
private theorem hst_g10_1_19_19 : statsWU 248 74 37 = (306128, 43449599, 14705354, 7350161799) := groupStats_248_74_37
private theorem hst_g10_1_19_36 : statsWU 286 90 46 = (512072, 84374971, 29894940, 16491627371) := groupStats_286_90_46
private theorem hst_g10_1_19_40 : statsWU 236 64 33 = (223245, 29816094, 9291568, 4784170842) := groupStats_236_64_33
private theorem hst_g10_1_19_51 : statsWU 281 83 42 = (434343, 69766081, 23417800, 13364821099) := groupStats_281_83_42
private def ivs_g10_1_19 : List AQInterval := [⟨51, 270, 3, 2472139, 3138337, 35266541096, 33964290373, 0⟩, ⟨17, 212, 2, 3138338, 3633130, 10326788486, 9758225914, 0⟩, ⟨40, 229, 2, 3633131, 4225587, 10101048085, 9739924452, 0⟩, ⟨19, 245, 2, 4225588, 4988330, 38890003850, 38200081925, 0⟩, ⟨36, 278, 2, 4988331, 6000000, 11039651260, 10366666252, 0⟩]
private def mask_g10_1_19 (i : Nat) : Bool := (i == 17) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 51)))))
private def pSt_g10_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (178095, 22145315, 6831315, 3311683655)
  | 19 => (306128, 43449599, 14705354, 7350161799)
  | 36 => (512072, 84374971, 29894940, 16491627371)
  | 40 => (223245, 29816094, 9291568, 4784170842)
  | 51 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_19 : checkProfileCanon false 19 10 1 ivs_g10_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_19) (mask := mask_g10_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_40.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_19_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_19_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_19_40.symm | inr hi => subst hi; exact hst_g10_1_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_20_17 : statsWU 219 59 30 = (177165, 21940715, 6794890, 3266671655) := groupStats_219_59_30
private theorem hst_g10_1_20_19 : statsWU 247 74 37 = (304684, 43091487, 14634351, 7261350023) := groupStats_247_74_37
private theorem hst_g10_1_20_36 : statsWU 285 90 46 = (509956, 83769795, 29768325, 16318547035) := groupStats_285_90_46
private theorem hst_g10_1_20_40 : statsWU 235 64 33 = (222156, 29559090, 9245280, 4723517898) := groupStats_235_64_33
private theorem hst_g10_1_20_51 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_42
private def ivs_g10_1_20 : List AQInterval := [⟨51, 273, 3, 2603210, 3279878, 22985043542, 21952230666, 0⟩, ⟨17, 213, 2, 3279879, 3755736, 0, 0, 0⟩, ⟨40, 230, 2, 3755737, 4329707, 729740516, 427022080, 0⟩, ⟨19, 246, 2, 4329708, 5125985, 24644233783, 24091212678, 0⟩, ⟨36, 279, 2, 5125986, 6000000, 14757740793, 14094330158, 0⟩]
private def mask_g10_1_20 (i : Nat) : Bool := (i == 17) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 51)))))
private def pSt_g10_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (177165, 21940715, 6794890, 3266671655)
  | 19 => (304684, 43091487, 14634351, 7261350023)
  | 36 => (509956, 83769795, 29768325, 16318547035)
  | 40 => (222156, 29559090, 9245280, 4723517898)
  | 51 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_20 : checkProfileCanon false 20 10 1 ivs_g10_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_20) (mask := mask_g10_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_40.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_20_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_20_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_20_40.symm | inr hi => subst hi; exact hst_g10_1_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_21_5 : statsWU 263 78 42 = (360000, 54146800, 18235100, 9710663600) := groupStats_263_78_42
private theorem hst_g10_1_21_19 : statsWU 246 74 37 = (303240, 42734819, 14563348, 7173253027) := groupStats_246_74_37
private theorem hst_g10_1_21_36 : statsWU 284 90 46 = (507840, 83166735, 29641710, 16146674935) := groupStats_284_90_46
private theorem hst_g10_1_21_40 : statsWU 234 64 33 = (221067, 29303175, 9198992, 4663377873) := groupStats_234_64_33
private theorem hst_g10_1_21_51 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_42
private def ivs_g10_1_21 : List AQInterval := [⟨51, 275, 3, 2734281, 3409253, 4827355085, 3980742261, 0⟩, ⟨36, 285, 3, 3409254, 3850741, 0, 0, 0⟩, ⟨40, 232, 2, 3850742, 4411743, 6096406164, 5792822352, 0⟩, ⟨19, 247, 2, 4411744, 5220336, 17951560067, 17487291583, 0⟩, ⟨5, 270, 2, 5220337, 6000000, 0, 0, 0⟩]
private def mask_g10_1_21 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 51)))))
private def pSt_g10_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (360000, 54146800, 18235100, 9710663600)
  | 19 => (303240, 42734819, 14563348, 7173253027)
  | 36 => (507840, 83166735, 29641710, 16146674935)
  | 40 => (221067, 29303175, 9198992, 4663377873)
  | 51 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_21 : checkProfileCanon false 21 10 1 ivs_g10_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_21) (mask := mask_g10_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_40.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_21_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_21_40.symm | inr hi => subst hi; exact hst_g10_1_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_22_4 : statsWU 237 64 35 = (224334, 30074187, 9337856, 4845338883) := groupStats_237_64_35
private theorem hst_g10_1_22_5 : statsWU 262 78 42 = (358400, 53726000, 18152160, 9599993200) := groupStats_262_78_42
private theorem hst_g10_1_22_19 : statsWU 245 74 37 = (301796, 42379595, 14492345, 7085867923) := groupStats_245_74_37
private theorem hst_g10_1_22_20 : statsWU 201 73 37 = (232693, 27467616, 10956255, 3800585314) := groupStats_201_73_37
private theorem hst_g10_1_22_51 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_42
private def ivs_g10_1_22 : List AQInterval := [⟨51, 278, 3, 2865352, 3487898, 0, 0, 0⟩, ⟨4, 229, 2, 3487899, 3902835, 15909183569, 15534631726, 0⟩, ⟨20, 209, 2, 3902836, 4437821, 11370418672, 11070033395, 0⟩, ⟨19, 247, 2, 4437822, 5223272, 14560805758, 14093592476, 0⟩, ⟨5, 270, 2, 5223273, 6000000, 0, 0, 0⟩]
private def mask_g10_1_22 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 19) || ((i == 20) || ((i == 51)))))
private def pSt_g10_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (224334, 30074187, 9337856, 4845338883)
  | 5 => (358400, 53726000, 18152160, 9599993200)
  | 19 => (301796, 42379595, 14492345, 7085867923)
  | 20 => (232693, 27467616, 10956255, 3800585314)
  | 51 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_22 : checkProfileCanon false 22 10 1 ivs_g10_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_22) (mask := mask_g10_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_20.symm | inr hi => subst hi; exact hpT_g10_1_51.symm)
    (by intro i hi; unfold mask_g10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_22_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_22_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_22_20.symm | inr hi => subst hi; exact hst_g10_1_22_51.symm)
    (by decide +kernel)

private theorem hst_g10_1_23_4 : statsWU 236 64 35 = (223245, 29816094, 9291568, 4784170842) := groupStats_236_64_35
private theorem hst_g10_1_23_5 : statsWU 261 78 42 = (356800, 53306800, 18069220, 9490162800) := groupStats_261_78_42
private theorem hst_g10_1_23_19 : statsWU 244 74 37 = (300352, 42025815, 14421342, 6999191823) := groupStats_244_74_37
private theorem hst_g10_1_23_20 : statsWU 200 73 37 = (231287, 27185010, 10888064, 3743781508) := groupStats_200_73_37
private theorem hst_g10_1_23_36 : statsWU 282 90 46 = (503608, 81966963, 29388480, 15806538515) := groupStats_282_90_46
private def ivs_g10_1_23 : List AQInterval := [⟨36, 282, 3, 2996423, 3579325, 40650910210, 39396085606, 0⟩, ⟨4, 230, 2, 3579326, 3975774, 11920377112, 11515959045, 0⟩, ⟨20, 210, 2, 3975775, 4513950, 7989701398, 7697224528, 0⟩, ⟨19, 248, 2, 4513951, 5308481, 9650672610, 9168196091, 0⟩, ⟨5, 270, 2, 5308482, 6000000, 0, 0, 0⟩]
private def mask_g10_1_23 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 19) || ((i == 20) || ((i == 36)))))
private def pSt_g10_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (223245, 29816094, 9291568, 4784170842)
  | 5 => (356800, 53306800, 18069220, 9490162800)
  | 19 => (300352, 42025815, 14421342, 6999191823)
  | 20 => (231287, 27185010, 10888064, 3743781508)
  | 36 => (503608, 81966963, 29388480, 15806538515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_23 : checkProfileCanon false 23 10 1 ivs_g10_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_23) (mask := mask_g10_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_20.symm | inr hi => subst hi; exact hpT_g10_1_36.symm)
    (by intro i hi; unfold mask_g10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_23_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_23_20.symm | inr hi => subst hi; exact hst_g10_1_23_36.symm)
    (by decide +kernel)

private theorem hst_g10_1_24_5 : statsWU 260 78 42 = (355200, 52889200, 17986280, 9381169200) := groupStats_260_78_42
private theorem hst_g10_1_24_20 : statsWU 199 73 37 = (229881, 26903810, 10819873, 3687541508) := groupStats_199_73_37
private theorem hst_g10_1_24_36 : statsWU 281 90 46 = (501492, 81370251, 29261865, 15638265731) := groupStats_281_90_46
private theorem hst_g10_1_24_40 : statsWU 231 64 33 = (217800, 28541964, 9060128, 4486013532) := groupStats_231_64_33
private def ivs_g10_1_24 : List AQInterval := [⟨36, 285, 3, 3127494, 3751527, 20938819540, 19940017711, 0⟩, ⟨40, 229, 2, 3751528, 4168101, 4780422351, 4387656434, 0⟩, ⟨20, 213, 2, 4168102, 4754423, 0, 0, 0⟩, ⟨5, 263, 2, 4754424, 5403204, 30437728468, 29737142522, 0⟩, ⟨5, 271, 2, 5403205, 6000000, 0, 0, 0⟩]
private def mask_g10_1_24 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 40))))
private def pSt_g10_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (355200, 52889200, 17986280, 9381169200)
  | 20 => (229881, 26903810, 10819873, 3687541508)
  | 36 => (501492, 81370251, 29261865, 15638265731)
  | 40 => (217800, 28541964, 9060128, 4486013532)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_24 : checkProfileCanon false 24 10 1 ivs_g10_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_24) (mask := mask_g10_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_40.symm)
    (by intro i hi; unfold mask_g10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_24_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_24_36.symm | inr hi => subst hi; exact hst_g10_1_24_40.symm)
    (by decide +kernel)

private theorem hst_g10_1_25_5 : statsWU 259 78 42 = (353600, 52473200, 17903340, 9273009200) := groupStats_259_78_42
private theorem hst_g10_1_25_19 : statsWU 242 74 37 = (297464, 41322587, 14279336, 6827955083) := groupStats_242_74_37
private theorem hst_g10_1_25_36 : statsWU 280 90 46 = (499376, 80775655, 29135250, 15471184255) := groupStats_280_90_46
private theorem hst_g10_1_25_40 : statsWU 230 64 33 = (216711, 28290405, 9013840, 4427903403) := groupStats_230_64_33
private def ivs_g10_1_25 : List AQInterval := [⟨36, 287, 3, 3258565, 3882702, 0, 0, 0⟩, ⟨40, 231, 2, 3882703, 4297691, 2722535199, 2420786013, 0⟩, ⟨19, 244, 2, 4297692, 4898082, 27001175446, 26465937466, 0⟩, ⟨5, 265, 2, 4898083, 5588065, 18787355638, 18205438407, 0⟩, ⟨5, 271, 2, 5588066, 6000000, 0, 0, 0⟩]
private def mask_g10_1_25 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353600, 52473200, 17903340, 9273009200)
  | 19 => (297464, 41322587, 14279336, 6827955083)
  | 36 => (499376, 80775655, 29135250, 15471184255)
  | 40 => (216711, 28290405, 9013840, 4427903403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_25 : checkProfileCanon false 25 10 1 ivs_g10_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_25) (mask := mask_g10_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_40.symm)
    (by intro i hi; unfold mask_g10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_25_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_25_36.symm | inr hi => subst hi; exact hst_g10_1_25_40.symm)
    (by decide +kernel)

private theorem hst_g10_1_26_5 : statsWU 258 78 42 = (352000, 52058800, 17820400, 9165679600) := groupStats_258_78_42
private theorem hst_g10_1_26_19 : statsWU 241 74 37 = (296020, 40973139, 14208333, 6743388667) := groupStats_241_74_37
private theorem hst_g10_1_26_36 : statsWU 279 90 46 = (497260, 80183175, 29008635, 15305289855) := groupStats_279_90_46
private theorem hst_g10_1_26_40 : statsWU 229 64 33 = (215622, 28039935, 8967552, 4370295303) := groupStats_229_64_33
private def ivs_g10_1_26 : List AQInterval := [⟨36, 289, 3, 3389636, 3908011, 0, 0, 0⟩, ⟨40, 231, 2, 3908012, 4277136, 2499210480, 2198256570, 0⟩, ⟨19, 244, 2, 4277137, 4823151, 38119855302, 37362026730, 0⟩, ⟨5, 264, 2, 4823152, 5460140, 29616867113, 28834952167, 0⟩, ⟨5, 271, 2, 5460141, 6000000, 0, 0, 0⟩]
private def mask_g10_1_26 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (352000, 52058800, 17820400, 9165679600)
  | 19 => (296020, 40973139, 14208333, 6743388667)
  | 36 => (497260, 80183175, 29008635, 15305289855)
  | 40 => (215622, 28039935, 8967552, 4370295303)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_26 : checkProfileCanon false 26 10 1 ivs_g10_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_26) (mask := mask_g10_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_40.symm)
    (by intro i hi; unfold mask_g10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_26_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_26_36.symm | inr hi => subst hi; exact hst_g10_1_26_40.symm)
    (by decide +kernel)

private theorem hst_g10_1_27_5 : statsWU 257 78 42 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_42
private theorem hst_g10_1_27_19 : statsWU 240 74 37 = (294576, 40625135, 14137330, 6659519703) := groupStats_240_74_37
private theorem hst_g10_1_27_20 : statsWU 196 73 37 = (225663, 26068646, 10615300, 3522176224) := groupStats_196_73_37
private theorem hst_g10_1_27_36 : statsWU 278 90 46 = (495144, 79592811, 28882020, 15140578299) := groupStats_278_90_46
private theorem hst_g10_1_27_40 : statsWU 228 64 33 = (214533, 27790554, 8921264, 4313187054) := groupStats_228_64_33
private def ivs_g10_1_27 : List AQInterval := [⟨36, 289, 3, 3520707, 3883507, 0, 0, 0⟩, ⟨40, 230, 2, 3883508, 4179182, 2725204493, 2424703182, 0⟩, ⟨20, 212, 2, 4179183, 4629953, 0, 0, 0⟩, ⟨19, 249, 2, 4629954, 5352182, 4997480810, 4588888866, 0⟩, ⟨5, 271, 2, 5352183, 6000000, 0, 0, 0⟩]
private def mask_g10_1_27 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 40)))))
private def pSt_g10_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350400, 51646000, 17737460, 9059177200)
  | 19 => (294576, 40625135, 14137330, 6659519703)
  | 20 => (225663, 26068646, 10615300, 3522176224)
  | 36 => (495144, 79592811, 28882020, 15140578299)
  | 40 => (214533, 27790554, 8921264, 4313187054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_27 : checkProfileCanon false 27 10 1 ivs_g10_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_27) (mask := mask_g10_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_40.symm)
    (by intro i hi; unfold mask_g10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_27_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_27_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_27_36.symm | inr hi => subst hi; exact hst_g10_1_27_40.symm)
    (by decide +kernel)

private theorem hst_g10_1_28_5 : statsWU 256 78 42 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_42
private theorem hst_g10_1_28_19 : statsWU 239 74 37 = (293132, 40278575, 14066327, 6576345303) := groupStats_239_74_37
private theorem hst_g10_1_28_36 : statsWU 277 90 46 = (493028, 79004563, 28755405, 14977045355) := groupStats_277_90_46
private theorem hst_g10_1_28_40 : statsWU 227 64 33 = (213444, 27542262, 8874976, 4256576478) := groupStats_227_64_33
private def ivs_g10_1_28 : List AQInterval := [⟨36, 288, 3, 3651778, 3858542, 0, 0, 0⟩, ⟨40, 229, 2, 3858543, 4031194, 7400363576, 6893726553, 0⟩, ⟨40, 232, 2, 4031195, 4299309, 0, 0, 0⟩, ⟨19, 243, 2, 4299310, 4735401, 31851515729, 31057259185, 0⟩, ⟨19, 251, 2, 4735402, 5469354, 6820221474, 6407132727, 0⟩, ⟨5, 271, 2, 5469355, 6000000, 0, 0, 0⟩]
private def mask_g10_1_28 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348800, 51234800, 17654520, 8953498800)
  | 19 => (293132, 40278575, 14066327, 6576345303)
  | 36 => (493028, 79004563, 28755405, 14977045355)
  | 40 => (213444, 27542262, 8874976, 4256576478)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_28 : checkProfileCanon false 28 10 1 ivs_g10_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_28) (mask := mask_g10_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_36.symm | inr hi => subst hi; exact hpT_g10_1_40.symm)
    (by intro i hi; unfold mask_g10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_28_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_28_36.symm | inr hi => subst hi; exact hst_g10_1_28_40.symm)
    (by decide +kernel)

private theorem hst_g10_1_29_5 : statsWU 255 78 42 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_42
private theorem hst_g10_1_29_38 : statsWU 295 102 53 = (662480, 113999964, 43722198, 23079572204) := groupStats_295_102_53
private theorem hst_g10_1_29_57 : statsWU 230 80 43 = (321071, 43109245, 16600900, 6808982955) := groupStats_230_80_43
private def ivs_g10_1_29 : List AQInterval := [⟨38, 309, 3, 3782849, 4494495, 29319593949, 27551410786, 0⟩, ⟨57, 242, 2, 4494496, 5238038, 20133628235, 19614497668, 0⟩, ⟨5, 269, 2, 5238039, 5901495, 0, 0, 0⟩, ⟨5, 271, 2, 5901496, 6000000, 0, 0, 0⟩]
private def mask_g10_1_29 (i : Nat) : Bool := (i == 5) || ((i == 38) || ((i == 57)))
private def pSt_g10_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347200, 50825200, 17571580, 8848641200)
  | 38 => (662480, 113999964, 43722198, 23079572204)
  | 57 => (321071, 43109245, 16600900, 6808982955)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_29 : checkProfileCanon false 29 10 1 ivs_g10_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_29) (mask := mask_g10_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_38.symm | inr hi => subst hi; exact hpT_g10_1_57.symm)
    (by intro i hi; unfold mask_g10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_29_38.symm | inr hi => subst hi; exact hst_g10_1_29_57.symm)
    (by decide +kernel)

private theorem hst_g10_1_30_5 : statsWU 254 78 42 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_42
private theorem hst_g10_1_30_59 : statsWU 304 102 53 = (686816, 121300764, 45373068, 25269974444) := groupStats_304_102_53
private theorem hst_g10_1_30_60 : statsWU 244 81 42 = (352149, 49846160, 18463284, 8333211460) := groupStats_244_81_42
private def ivs_g10_1_30 : List AQInterval := [⟨59, 319, 3, 3913920, 4674189, 23972959057, 22208525972, 0⟩, ⟨60, 254, 2, 4674190, 5392137, 30991737000, 30341080488, 0⟩, ⟨5, 271, 2, 5392138, 6000000, 0, 0, 0⟩]
private def mask_g10_1_30 (i : Nat) : Bool := (i == 5) || ((i == 59) || ((i == 60)))
private def pSt_g10_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345600, 50417200, 17488640, 8744601200)
  | 59 => (686816, 121300764, 45373068, 25269974444)
  | 60 => (352149, 49846160, 18463284, 8333211460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_30 : checkProfileCanon false 30 10 1 ivs_g10_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_30) (mask := mask_g10_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_59.symm | inr hi => subst hi; exact hpT_g10_1_60.symm)
    (by intro i hi; unfold mask_g10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_30_59.symm | inr hi => subst hi; exact hst_g10_1_30_60.symm)
    (by decide +kernel)

private theorem hst_g10_1_31_5 : statsWU 253 78 42 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_42
private theorem hst_g10_1_31_58 : statsWU 243 81 41 = (350427, 49425992, 18370583, 8230690468) := groupStats_243_81_41
private theorem hst_g10_1_31_59 : statsWU 303 102 53 = (684112, 120478748, 45189638, 25020081580) := groupStats_303_102_53
private def ivs_g10_1_31 : List AQInterval := [⟨59, 322, 3, 4044991, 4834520, 2323873750, 949614814, 0⟩, ⟨58, 257, 2, 4834521, 5435296, 39233839579, 38422261842, 0⟩, ⟨5, 271, 2, 5435297, 6000000, 0, 0, 0⟩]
private def mask_g10_1_31 (i : Nat) : Bool := (i == 5) || ((i == 58) || ((i == 59)))
private def pSt_g10_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344000, 50010800, 17405700, 8641375600)
  | 58 => (350427, 49425992, 18370583, 8230690468)
  | 59 => (684112, 120478748, 45189638, 25020081580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_31 : checkProfileCanon false 31 10 1 ivs_g10_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_31) (mask := mask_g10_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_58.symm | inr hi => subst hi; exact hpT_g10_1_59.symm)
    (by intro i hi; unfold mask_g10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_31_58.symm | inr hi => subst hi; exact hst_g10_1_31_59.symm)
    (by decide +kernel)

private theorem hst_g10_1_32_5 : statsWU 252 78 42 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_42
private theorem hst_g10_1_32_53 : statsWU 302 108 56 = (753225, 133311750, 52584345, 27675277300) := groupStats_302_108_56
private def ivs_g10_1_32 : List AQInterval := [⟨53, 325, 3, 4176062, 5011353, 31992860353, 30218846538, 0⟩, ⟨5, 266, 2, 5011354, 5602255, 17585814440, 16938814490, 0⟩, ⟨5, 272, 2, 5602256, 6000000, 0, 0, 0⟩]
private def mask_g10_1_32 (i : Nat) : Bool := (i == 5) || ((i == 53))
private def pSt_g10_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342400, 49606000, 17322760, 8538961200)
  | 53 => (753225, 133311750, 52584345, 27675277300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_32 : checkProfileCanon false 32 10 1 ivs_g10_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_32) (mask := mask_g10_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => subst hi; exact hpT_g10_1_53.symm)
    (by intro i hi; unfold mask_g10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_32_5.symm | inr hi => subst hi; exact hst_g10_1_32_53.symm)
    (by decide +kernel)

private theorem hst_g10_1_33_5 : statsWU 251 78 42 = (340800, 49202800, 17239820, 8437354800) := groupStats_251_78_42
private theorem hst_g10_1_33_53 : statsWU 301 108 56 = (750200, 132398200, 52367040, 27399385200) := groupStats_301_108_56
private def ivs_g10_1_33 : List AQInterval := [⟨53, 328, 3, 4307133, 5183481, 4302081936, 2816091230, 0⟩, ⟨5, 268, 2, 5183482, 5805676, 0, 0, 0⟩, ⟨5, 272, 2, 5805677, 6000000, 0, 0, 0⟩]
private def mask_g10_1_33 (i : Nat) : Bool := (i == 5) || ((i == 53))
private def pSt_g10_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340800, 49202800, 17239820, 8437354800)
  | 53 => (750200, 132398200, 52367040, 27399385200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_33 : checkProfileCanon false 33 10 1 ivs_g10_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_33) (mask := mask_g10_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => subst hi; exact hpT_g10_1_53.symm)
    (by intro i hi; unfold mask_g10_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_33_5.symm | inr hi => subst hi; exact hst_g10_1_33_53.symm)
    (by decide +kernel)

private theorem hst_g10_1_34_5 : statsWU 250 78 42 = (339200, 48801200, 17156880, 8336553200) := groupStats_250_78_42
private theorem hst_g10_1_34_61 : statsWU 302 112 54 = (801515, 142591790, 57920115, 29658631530) := groupStats_302_112_54
private def ivs_g10_1_34 : List AQInterval := [⟨61, 331, 3, 4438204, 5323352, 63049779566, 60660006675, 0⟩, ⟨5, 270, 2, 5323353, 5918781, 0, 0, 0⟩, ⟨5, 272, 2, 5918782, 6000000, 0, 0, 0⟩]
private def mask_g10_1_34 (i : Nat) : Bool := (i == 5) || ((i == 61))
private def pSt_g10_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339200, 48801200, 17156880, 8336553200)
  | 61 => (801515, 142591790, 57920115, 29658631530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_34 : checkProfileCanon false 34 10 1 ivs_g10_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_34) (mask := mask_g10_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => subst hi; exact hpT_g10_1_61.symm)
    (by intro i hi; unfold mask_g10_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_34_5.symm | inr hi => subst hi; exact hst_g10_1_34_61.symm)
    (by decide +kernel)

private theorem hst_g10_1_35_5 : statsWU 249 78 42 = (337600, 48401200, 17073940, 8236553200) := groupStats_249_78_42
private theorem hst_g10_1_35_19 : statsWU 232 74 37 = (283024, 37893087, 13569306, 6013329703) := groupStats_232_74_37
private theorem hst_g10_1_35_58 : statsWU 239 81 41 = (343539, 47762540, 17999779, 7828958200) := groupStats_239_81_41
private def ivs_g10_1_35 : List AQInterval := [⟨19, 247, 2, 4569275, 4942073, 27675139335, 26712025994, 0⟩, ⟨58, 258, 2, 4942074, 5561762, 23254487358, 22541139322, 0⟩, ⟨5, 272, 2, 5561763, 6000000, 0, 0, 0⟩]
private def mask_g10_1_35 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 58)))
private def pSt_g10_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337600, 48401200, 17073940, 8236553200)
  | 19 => (283024, 37893087, 13569306, 6013329703)
  | 58 => (343539, 47762540, 17999779, 7828958200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_35 : checkProfileCanon false 35 10 1 ivs_g10_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_35) (mask := mask_g10_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_1_19.symm | inr hi => subst hi; exact hpT_g10_1_58.symm)
    (by intro i hi; unfold mask_g10_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_35_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_1_35_19.symm | inr hi => subst hi; exact hst_g10_1_35_58.symm)
    (by decide +kernel)

private theorem hst_g10_1_36_5 : statsWU 248 78 42 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_42
private theorem hst_g10_1_36_54 : statsWU 238 81 42 = (341817, 47350982, 17907078, 7730595838) := groupStats_238_81_42
private def ivs_g10_1_36 : List AQInterval := [⟨54, 255, 2, 4700346, 5228395, 50095827082, 48972221523, 0⟩, ⟨5, 268, 2, 5228396, 5778163, 0, 0, 0⟩, ⟨5, 272, 2, 5778164, 6000000, 0, 0, 0⟩]
private def mask_g10_1_36 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g10_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336000, 48002800, 16991000, 8137351600)
  | 54 => (341817, 47350982, 17907078, 7730595838)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_36 : checkProfileCanon false 36 10 1 ivs_g10_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_36) (mask := mask_g10_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_1_5.symm | inr hi => subst hi; exact hpT_g10_1_54.symm)
    (by intro i hi; unfold mask_g10_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_1_36_5.symm | inr hi => subst hi; exact hst_g10_1_36_54.symm)
    (by decide +kernel)

private theorem hst_g10_1_37_5 : statsWU 247 78 42 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_42
private def ivs_g10_1_37 : List AQInterval := [⟨5, 261, 2, 4831417, 5078289, 31442140973, 30658615205, 0⟩, ⟨5, 266, 2, 5078290, 5585750, 10671080979, 10183444208, 0⟩, ⟨5, 273, 2, 5585751, 6000000, 0, 0, 0⟩]
private def mask_g10_1_37 (i : Nat) : Bool := (i == 5)
private def pSt_g10_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_37 : checkProfileCanon false 37 10 1 ivs_g10_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_37) (mask := mask_g10_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_5.symm)
    (by intro i hi; unfold mask_g10_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_37_5.symm)
    (by decide +kernel)

private theorem hst_g10_1_38_5 : statsWU 246 78 42 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_42
private def ivs_g10_1_38 : List AQInterval := [⟨5, 265, 2, 4962488, 5433934, 24583933447, 23972429189, 0⟩, ⟨5, 271, 2, 5433935, 5934691, 0, 0, 0⟩, ⟨5, 273, 2, 5934692, 6000000, 0, 0, 0⟩]
private def mask_g10_1_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_38 : checkProfileCanon false 38 10 1 ivs_g10_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_38) (mask := mask_g10_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_5.symm)
    (by intro i hi; unfold mask_g10_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_1_39_5 : statsWU 245 78 42 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_42
private def ivs_g10_1_39 : List AQInterval := [⟨5, 267, 2, 5093559, 5625801, 11764959313, 11275120122, 0⟩, ⟨5, 273, 2, 5625802, 6000000, 0, 0, 0⟩]
private def mask_g10_1_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_39 : checkProfileCanon false 39 10 1 ivs_g10_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_39) (mask := mask_g10_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_5.symm)
    (by intro i hi; unfold mask_g10_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_1_40_5 : statsWU 244 78 42 = (329600, 46425200, 16659240, 7748465200) := groupStats_244_78_42
private def ivs_g10_1_40 : List AQInterval := [⟨5, 269, 2, 5224630, 5793074, 1760876609, 1274647157, 0⟩, ⟨5, 273, 2, 5793075, 6000000, 0, 0, 0⟩]
private def mask_g10_1_40 (i : Nat) : Bool := (i == 5)
private def pSt_g10_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329600, 46425200, 16659240, 7748465200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_40 : checkProfileCanon false 40 10 1 ivs_g10_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_40) (mask := mask_g10_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_5.symm)
    (by intro i hi; unfold mask_g10_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_40_5.symm)
    (by decide +kernel)

private theorem hst_g10_1_41_5 : statsWU 243 78 42 = (328000, 46034800, 16576300, 7653207600) := groupStats_243_78_42
private def ivs_g10_1_41 : List AQInterval := [⟨5, 272, 2, 5355701, 5925660, 3379540599, 2888431674, 0⟩, ⟨5, 274, 2, 5925661, 6000000, 0, 0, 0⟩]
private def mask_g10_1_41 (i : Nat) : Bool := (i == 5)
private def pSt_g10_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328000, 46034800, 16576300, 7653207600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_1_41 : checkProfileCanon false 41 10 1 ivs_g10_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1) (ySt := yStLit) (pSt := pSt_g10_1_41) (mask := mask_g10_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_1_5.symm)
    (by intro i hi; unfold mask_g10_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_1_41_5.symm)
    (by decide +kernel)

theorem groupLo_10_1_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 10 1 ivs = true := by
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
  | 9 => exact ⟨ivs_g10_1_9, hpr_g10_1_9⟩
  | 10 => exact ⟨ivs_g10_1_10, hpr_g10_1_10⟩
  | 11 => exact ⟨ivs_g10_1_11, hpr_g10_1_11⟩
  | 12 => exact ⟨ivs_g10_1_12, hpr_g10_1_12⟩
  | 13 => exact ⟨ivs_g10_1_13, hpr_g10_1_13⟩
  | 14 => exact ⟨ivs_g10_1_14, hpr_g10_1_14⟩
  | 15 => exact ⟨ivs_g10_1_15, hpr_g10_1_15⟩
  | 16 => exact ⟨ivs_g10_1_16, hpr_g10_1_16⟩
  | 17 => exact ⟨ivs_g10_1_17, hpr_g10_1_17⟩
  | 18 => exact ⟨ivs_g10_1_18, hpr_g10_1_18⟩
  | 19 => exact ⟨ivs_g10_1_19, hpr_g10_1_19⟩
  | 20 => exact ⟨ivs_g10_1_20, hpr_g10_1_20⟩
  | 21 => exact ⟨ivs_g10_1_21, hpr_g10_1_21⟩
  | 22 => exact ⟨ivs_g10_1_22, hpr_g10_1_22⟩
  | 23 => exact ⟨ivs_g10_1_23, hpr_g10_1_23⟩
  | 24 => exact ⟨ivs_g10_1_24, hpr_g10_1_24⟩
  | 25 => exact ⟨ivs_g10_1_25, hpr_g10_1_25⟩
  | 26 => exact ⟨ivs_g10_1_26, hpr_g10_1_26⟩
  | 27 => exact ⟨ivs_g10_1_27, hpr_g10_1_27⟩
  | 28 => exact ⟨ivs_g10_1_28, hpr_g10_1_28⟩
  | 29 => exact ⟨ivs_g10_1_29, hpr_g10_1_29⟩
  | 30 => exact ⟨ivs_g10_1_30, hpr_g10_1_30⟩
  | 31 => exact ⟨ivs_g10_1_31, hpr_g10_1_31⟩
  | 32 => exact ⟨ivs_g10_1_32, hpr_g10_1_32⟩
  | 33 => exact ⟨ivs_g10_1_33, hpr_g10_1_33⟩
  | 34 => exact ⟨ivs_g10_1_34, hpr_g10_1_34⟩
  | 35 => exact ⟨ivs_g10_1_35, hpr_g10_1_35⟩
  | 36 => exact ⟨ivs_g10_1_36, hpr_g10_1_36⟩
  | 37 => exact ⟨ivs_g10_1_37, hpr_g10_1_37⟩
  | 38 => exact ⟨ivs_g10_1_38, hpr_g10_1_38⟩
  | 39 => exact ⟨ivs_g10_1_39, hpr_g10_1_39⟩
  | 40 => exact ⟨ivs_g10_1_40, hpr_g10_1_40⟩
  | 41 => exact ⟨ivs_g10_1_41, hpr_g10_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
