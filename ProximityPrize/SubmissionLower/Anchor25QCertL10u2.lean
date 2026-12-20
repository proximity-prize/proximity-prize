import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g10_2_0 := baseRank_90_45
private abbrev pT_g10_2_0 := tailRank_90_45
private theorem hpT_g10_2_0 : buildWUTables 90 45 = (pB_g10_2_0, pT_g10_2_0) := rank_eq_90_45
private abbrev pB_g10_2_2 := baseRank_83_41
private abbrev pT_g10_2_2 := tailRank_83_41
private theorem hpT_g10_2_2 : buildWUTables 83 41 = (pB_g10_2_2, pT_g10_2_2) := rank_eq_83_41
private abbrev pB_g10_2_7 := baseRank_73_36
private abbrev pT_g10_2_7 := tailRank_73_36
private theorem hpT_g10_2_7 : buildWUTables 73 36 = (pB_g10_2_7, pT_g10_2_7) := rank_eq_73_36
private abbrev pB_g10_2_11 := baseRank_78_41
private abbrev pT_g10_2_11 := tailRank_78_41
private theorem hpT_g10_2_11 : buildWUTables 78 41 = (pB_g10_2_11, pT_g10_2_11) := rank_eq_78_41
private abbrev pB_g10_2_14 := baseRank_69_34
private abbrev pT_g10_2_14 := tailRank_69_34
private theorem hpT_g10_2_14 : buildWUTables 69 34 = (pB_g10_2_14, pT_g10_2_14) := rank_eq_69_34
private abbrev pB_g10_2_16 := baseRank_74_36
private abbrev pT_g10_2_16 := tailRank_74_36
private theorem hpT_g10_2_16 : buildWUTables 74 36 = (pB_g10_2_16, pT_g10_2_16) := rank_eq_74_36
private abbrev pB_g10_2_19 := baseRank_59_29
private abbrev pT_g10_2_19 := tailRank_59_29
private theorem hpT_g10_2_19 : buildWUTables 59 29 = (pB_g10_2_19, pT_g10_2_19) := rank_eq_59_29
private abbrev pB_g10_2_20 := baseRank_64_32
private abbrev pT_g10_2_20 := tailRank_64_32
private theorem hpT_g10_2_20 : buildWUTables 64 32 = (pB_g10_2_20, pT_g10_2_20) := rank_eq_64_32
private abbrev pB_g10_2_22 := baseRank_64_34
private abbrev pT_g10_2_22 := tailRank_64_34
private theorem hpT_g10_2_22 : buildWUTables 64 34 = (pB_g10_2_22, pT_g10_2_22) := rank_eq_64_34
private def pTbl_g10_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_2_0, pT_g10_2_0)
  | 2 => (pB_g10_2_2, pT_g10_2_2)
  | 7 => (pB_g10_2_7, pT_g10_2_7)
  | 11 => (pB_g10_2_11, pT_g10_2_11)
  | 14 => (pB_g10_2_14, pT_g10_2_14)
  | 16 => (pB_g10_2_16, pT_g10_2_16)
  | 19 => (pB_g10_2_19, pT_g10_2_19)
  | 20 => (pB_g10_2_20, pT_g10_2_20)
  | 22 => (pB_g10_2_22, pT_g10_2_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_2_8_0 : statsWU 297 90 45 = (535348, 91171563, 31287705, 18476464995) := groupStats_297_90_45
private theorem hst_g10_2_8_2 : statsWU 292 83 41 = (454209, 75467623, 24513741, 15001362313) := groupStats_292_83_41
private theorem hst_g10_2_8_11 : statsWU 276 78 41 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_41
private def ivs_g10_2_8 : List AQInterval := [⟨0, 261, 4, 1030358, 1814272, 48058922834, 47307725389, 0⟩, ⟨0, 261, 4, 1814273, 1894964, 0, 0, 0⟩, ⟨11, 243, 3, 1894965, 2573330, 10711016556, 10318462956, 0⟩, ⟨11, 243, 3, 2573331, 2592735, 0, 0, 0⟩, ⟨2, 267, 3, 2592736, 3353334, 0, 0, 0⟩, ⟨2, 259, 2, 3353335, 6000000, 0, 0, 0⟩]
private def mask_g10_2_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535348, 91171563, 31287705, 18476464995)
  | 2 => (454209, 75467623, 24513741, 15001362313)
  | 11 => (380800, 59762800, 19313320, 11227274800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_8 : checkProfileCanon false 8 10 2 ivs_g10_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_8) (mask := mask_g10_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_8_2.symm | inr hi => subst hi; exact hst_g10_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_9_0 : statsWU 296 90 45 = (533232, 90543111, 31161090, 18289814751) := groupStats_296_90_45
private theorem hst_g10_2_9_2 : statsWU 291 83 41 = (452403, 74940271, 24414110, 14847375529) := groupStats_291_83_41
private theorem hst_g10_2_9_11 : statsWU 275 78 41 = (379200, 59321200, 19230380, 11105393200) := groupStats_275_78_41
private def ivs_g10_2_9 : List AQInterval := [⟨0, 264, 4, 1161429, 1952389, 12788532716, 12045634159, 0⟩, ⟨0, 265, 4, 1952390, 1998717, 0, 0, 0⟩, ⟨11, 246, 3, 1998718, 2700067, 13148998575, 12748822575, 0⟩, ⟨11, 246, 3, 2700068, 2736337, 0, 0, 0⟩, ⟨2, 271, 3, 2736338, 3529623, 0, 0, 0⟩, ⟨2, 260, 2, 3529624, 6000000, 0, 0, 0⟩]
private def mask_g10_2_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533232, 90543111, 31161090, 18289814751)
  | 2 => (452403, 74940271, 24414110, 14847375529)
  | 11 => (379200, 59321200, 19230380, 11105393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_9 : checkProfileCanon false 9 10 2 ivs_g10_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_9) (mask := mask_g10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_9_2.symm | inr hi => subst hi; exact hst_g10_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_10_0 : statsWU 295 90 45 = (531116, 89916775, 31034475, 18104419295) := groupStats_295_90_45
private theorem hst_g10_2_10_2 : statsWU 290 83 41 = (450597, 74414725, 24314479, 14694441643) := groupStats_290_83_41
private theorem hst_g10_2_10_11 : statsWU 274 78 41 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_41
private def ivs_g10_2_10 : List AQInterval := [⟨0, 268, 4, 1292500, 2035195, 0, 0, 0⟩, ⟨11, 246, 3, 2035196, 2724652, 0, 0, 0⟩, ⟨11, 247, 3, 2724653, 2773345, 0, 0, 0⟩, ⟨2, 271, 3, 2773346, 3519632, 0, 0, 0⟩, ⟨2, 272, 3, 3519633, 3563040, 0, 0, 0⟩, ⟨2, 261, 2, 3563041, 6000000, 0, 0, 0⟩]
private def mask_g10_2_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531116, 89916775, 31034475, 18104419295)
  | 2 => (450597, 74414725, 24314479, 14694441643)
  | 11 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_10 : checkProfileCanon false 10 10 2 ivs_g10_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_10) (mask := mask_g10_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_10_2.symm | inr hi => subst hi; exact hst_g10_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_11_0 : statsWU 294 90 45 = (529000, 89292555, 30907860, 17920274395) := groupStats_294_90_45
private theorem hst_g10_2_11_11 : statsWU 273 78 41 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_41
private def ivs_g10_2_11 : List AQInterval := [⟨11, 237, 3, 1423571, 2093554, 51472998575, 51065215261, 0⟩, ⟨11, 240, 3, 2093555, 2377733, 0, 0, 0⟩, ⟨11, 253, 3, 2377734, 3014443, 0, 0, 0⟩, ⟨0, 276, 3, 3014444, 3678572, 0, 0, 0⟩, ⟨0, 264, 2, 3678573, 6000000, 0, 0, 0⟩]
private def mask_g10_2_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529000, 89292555, 30907860, 17920274395)
  | 11 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_11 : checkProfileCanon false 11 10 2 ivs_g10_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_11) (mask := mask_g10_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_11_0.symm | inr hi => subst hi; exact hst_g10_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_12_0 : statsWU 293 90 45 = (526884, 88670451, 30781245, 17737375819) := groupStats_293_90_45
private theorem hst_g10_2_12_2 : statsWU 288 83 41 = (446985, 73369051, 24115217, 14391718117) := groupStats_288_83_41
private theorem hst_g10_2_12_11 : statsWU 272 78 41 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_41
private def ivs_g10_2_12 : List AQInterval := [⟨11, 241, 3, 1554642, 2328883, 39490992608, 39083218822, 0⟩, ⟨11, 244, 3, 2328884, 2596462, 0, 0, 0⟩, ⟨2, 264, 3, 2596463, 3156884, 0, 0, 0⟩, ⟨0, 281, 3, 3156885, 3920411, 0, 0, 0⟩, ⟨0, 265, 2, 3920412, 6000000, 0, 0, 0⟩]
private def mask_g10_2_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526884, 88670451, 30781245, 17737375819)
  | 2 => (446985, 73369051, 24115217, 14391718117)
  | 11 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_12 : checkProfileCanon false 12 10 2 ivs_g10_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_12) (mask := mask_g10_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_12_2.symm | inr hi => subst hi; exact hst_g10_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_13_0 : statsWU 292 90 45 = (524768, 88050463, 30654630, 17555719335) := groupStats_292_90_45
private theorem hst_g10_2_13_2 : statsWU 287 83 41 = (445179, 72848923, 24015586, 14241921253) := groupStats_287_83_41
private theorem hst_g10_2_13_11 : statsWU 271 78 41 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_41
private def ivs_g10_2_13 : List AQInterval := [⟨11, 244, 3, 1685713, 2506874, 26690992608, 26285759622, 0⟩, ⟨11, 247, 3, 2506875, 2735971, 0, 0, 0⟩, ⟨2, 267, 3, 2735972, 3301791, 0, 0, 0⟩, ⟨0, 284, 3, 3301792, 4048475, 0, 0, 0⟩, ⟨0, 267, 2, 4048476, 6000000, 0, 0, 0⟩]
private def mask_g10_2_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524768, 88050463, 30654630, 17555719335)
  | 2 => (445179, 72848923, 24015586, 14241921253)
  | 11 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_13 : checkProfileCanon false 13 10 2 ivs_g10_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_13) (mask := mask_g10_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_13_2.symm | inr hi => subst hi; exact hst_g10_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_14_0 : statsWU 291 90 45 = (522652, 87432591, 30528015, 17375300711) := groupStats_291_90_45
private theorem hst_g10_2_14_2 : statsWU 286 83 41 = (443373, 72330601, 23915955, 14093162839) := groupStats_286_83_41
private theorem hst_g10_2_14_11 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_41
private def ivs_g10_2_14 : List AQInterval := [⟨11, 250, 3, 1816784, 2691324, 31612957156, 31192672709, 0⟩, ⟨11, 250, 3, 2691325, 2858349, 0, 0, 0⟩, ⟨2, 272, 3, 2858350, 3521158, 0, 0, 0⟩, ⟨0, 288, 3, 3521159, 4196681, 0, 0, 0⟩, ⟨0, 268, 2, 4196682, 6000000, 0, 0, 0⟩]
private def mask_g10_2_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522652, 87432591, 30528015, 17375300711)
  | 2 => (443373, 72330601, 23915955, 14093162839)
  | 11 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_14 : checkProfileCanon false 14 10 2 ivs_g10_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_14) (mask := mask_g10_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_14_2.symm | inr hi => subst hi; exact hst_g10_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_15_0 : statsWU 290 90 45 = (520536, 86816835, 30401400, 17196115715) := groupStats_290_90_45
private theorem hst_g10_2_15_2 : statsWU 285 83 41 = (441567, 71814085, 23816324, 13945439263) := groupStats_285_83_41
private theorem hst_g10_2_15_11 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_41
private def ivs_g10_2_15 : List AQInterval := [⟨11, 253, 3, 1947855, 2847241, 18812957156, 18395213509, 0⟩, ⟨11, 252, 3, 2847242, 2922530, 0, 0, 0⟩, ⟨2, 273, 3, 2922531, 3551774, 0, 0, 0⟩, ⟨0, 289, 3, 3551775, 4188256, 14846595820, 14287294280, 0⟩, ⟨0, 292, 3, 4188257, 4320625, 0, 0, 0⟩, ⟨0, 244, 1, 4320626, 6000000, 628802759585, 628549903933, 0⟩]
private def mask_g10_2_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520536, 86816835, 30401400, 17196115715)
  | 2 => (441567, 71814085, 23816324, 13945439263)
  | 11 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_15 : checkProfileCanon false 15 10 2 ivs_g10_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_15) (mask := mask_g10_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_15_2.symm | inr hi => subst hi; exact hst_g10_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_16_0 : statsWU 289 90 45 = (518420, 86203195, 30274785, 17018160115) := groupStats_289_90_45
private theorem hst_g10_2_16_11 : statsWU 268 78 41 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_41
private def ivs_g10_2_16 : List AQInterval := [⟨11, 254, 3, 2078926, 2954839, 4318968900, 3908764680, 0⟩, ⟨11, 255, 3, 2954840, 3004454, 0, 0, 0⟩, ⟨0, 277, 3, 3004455, 3662138, 16008263497, 15475685615, 0⟩, ⟨0, 277, 3, 3662139, 3677417, 0, 0, 0⟩, ⟨0, 291, 3, 3677418, 4276383, 0, 0, 0⟩, ⟨0, 274, 2, 4276384, 5604890, 232443901395, 232058317527, 0⟩, ⟨0, 273, 2, 5604891, 6000000, 0, 0, 0⟩]
private def mask_g10_2_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518420, 86203195, 30274785, 17018160115)
  | 11 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_16 : checkProfileCanon false 16 10 2 ivs_g10_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_16) (mask := mask_g10_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_16_0.symm | inr hi => subst hi; exact hst_g10_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_17_0 : statsWU 288 90 45 = (516304, 85591671, 30148170, 16841429679) := groupStats_288_90_45
private theorem hst_g10_2_17_11 : statsWU 267 78 41 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_41
private def ivs_g10_2_17 : List AQInterval := [⟨11, 257, 3, 2209997, 3026190, 0, 0, 0⟩, ⟨0, 277, 3, 3026191, 3650376, 15931463497, 15398895143, 0⟩, ⟨0, 278, 3, 3650377, 3718433, 0, 0, 0⟩, ⟨0, 291, 3, 3718434, 4263322, 0, 0, 0⟩, ⟨11, 259, 2, 4263323, 5407450, 51147334374, 50872927974, 0⟩, ⟨11, 259, 2, 5407451, 5700368, 0, 0, 0⟩, ⟨11, 263, 2, 5700369, 6000000, 0, 0, 0⟩]
private def mask_g10_2_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516304, 85591671, 30148170, 16841429679)
  | 11 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_17 : checkProfileCanon false 17 10 2 ivs_g10_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_17) (mask := mask_g10_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_17_0.symm | inr hi => subst hi; exact hst_g10_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_18_0 : statsWU 287 90 45 = (514188, 84982263, 30021555, 16665920175) := groupStats_287_90_45
private theorem hst_g10_2_18_2 : statsWU 282 83 41 = (436149, 70275373, 23517431, 13508441443) := groupStats_282_83_41
private theorem hst_g10_2_18_11 : statsWU 266 78 41 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_41
private def ivs_g10_2_18 : List AQInterval := [⟨2, 268, 3, 2341068, 3151974, 63672399478, 63187892738, 0⟩, ⟨2, 269, 3, 3151975, 3339890, 0, 0, 0⟩, ⟨0, 284, 3, 3339891, 3994038, 0, 0, 0⟩, ⟨11, 250, 2, 3994039, 4578520, 62419354410, 62150664810, 0⟩, ⟨11, 250, 2, 4578521, 4663419, 37089370545, 36832114545, 0⟩, ⟨0, 279, 2, 4663420, 6000000, 195967096344, 195584032632, 0⟩]
private def mask_g10_2_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514188, 84982263, 30021555, 16665920175)
  | 2 => (436149, 70275373, 23517431, 13508441443)
  | 11 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_18 : checkProfileCanon false 18 10 2 ivs_g10_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_18) (mask := mask_g10_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_18_2.symm | inr hi => subst hi; exact hst_g10_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_19_0 : statsWU 286 90 45 = (512072, 84374971, 29894940, 16491627371) := groupStats_286_90_45
private theorem hst_g10_2_19_2 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) := groupStats_281_83_41
private theorem hst_g10_2_19_11 : statsWU 265 78 41 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_41
private def ivs_g10_2_19 : List AQInterval := [⟨2, 271, 3, 2472139, 3320743, 40555599478, 40073960666, 0⟩, ⟨2, 271, 3, 3320744, 3417456, 0, 0, 0⟩, ⟨0, 285, 3, 3417457, 4023924, 0, 0, 0⟩, ⟨11, 252, 2, 4023925, 4795713, 52819354410, 52552570410, 0⟩, ⟨11, 253, 2, 4795714, 5000193, 3759382680, 3513560280, 0⟩, ⟨11, 265, 2, 5000194, 6000000, 0, 0, 0⟩]
private def mask_g10_2_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512072, 84374971, 29894940, 16491627371)
  | 2 => (434343, 69766081, 23417800, 13364821099)
  | 11 => (363200, 54993200, 18400980, 9934537200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_19 : checkProfileCanon false 19 10 2 ivs_g10_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_19) (mask := mask_g10_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_19_2.symm | inr hi => subst hi; exact hst_g10_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_20_0 : statsWU 285 90 45 = (509956, 83769795, 29768325, 16318547035) := groupStats_285_90_45
private theorem hst_g10_2_20_2 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_41
private theorem hst_g10_2_20_11 : statsWU 264 78 41 = (361600, 54569200, 18318040, 9822177200) := groupStats_264_78_41
private def ivs_g10_2_20 : List AQInterval := [⟨2, 273, 3, 2603210, 3452328, 15624406039, 15148464971, 0⟩, ⟨2, 274, 3, 3452329, 3526476, 0, 0, 0⟩, ⟨0, 287, 3, 3526477, 4087456, 0, 0, 0⟩, ⟨11, 253, 2, 4087457, 4858433, 54377350389, 54108660789, 0⟩, ⟨11, 254, 2, 4858434, 5095867, 5265378633, 5017650633, 0⟩, ⟨11, 265, 2, 5095868, 6000000, 0, 0, 0⟩]
private def mask_g10_2_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509956, 83769795, 29768325, 16318547035)
  | 2 => (432537, 69258595, 23318169, 13222217533)
  | 11 => (361600, 54569200, 18318040, 9822177200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_20 : checkProfileCanon false 20 10 2 ivs_g10_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_20) (mask := mask_g10_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_20_2.symm | inr hi => subst hi; exact hst_g10_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_21_0 : statsWU 284 90 45 = (507840, 83166735, 29641710, 16146674935) := groupStats_284_90_45
private theorem hst_g10_2_21_2 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_41
private theorem hst_g10_2_21_11 : statsWU 263 78 41 = (360000, 54146800, 18235100, 9710663600) := groupStats_263_78_41
private def ivs_g10_2_21 : List AQInterval := [⟨2, 275, 3, 2734281, 3547848, 0, 0, 0⟩, ⟨2, 277, 3, 3547849, 3612404, 0, 0, 0⟩, ⟨0, 289, 3, 3612405, 4141449, 0, 0, 0⟩, ⟨11, 255, 2, 4141450, 4987845, 57531342366, 57258841566, 0⟩, ⟨11, 255, 2, 4987846, 5181521, 0, 0, 0⟩, ⟨11, 265, 2, 5181522, 6000000, 0, 0, 0⟩]
private def mask_g10_2_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507840, 83166735, 29641710, 16146674935)
  | 2 => (430731, 68752915, 23218538, 13080627133)
  | 11 => (360000, 54146800, 18235100, 9710663600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_21 : checkProfileCanon false 21 10 2 ivs_g10_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_21) (mask := mask_g10_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_21_2.symm | inr hi => subst hi; exact hst_g10_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_22_0 : statsWU 283 90 45 = (505724, 82565791, 29515095, 15976006839) := groupStats_283_90_45
private theorem hst_g10_2_22_2 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private theorem hst_g10_2_22_11 : statsWU 262 78 41 = (358400, 53726000, 18152160, 9599993200) := groupStats_262_78_41
private def ivs_g10_2_22 : List AQInterval := [⟨2, 279, 3, 2865352, 3637891, 0, 0, 0⟩, ⟨0, 289, 3, 3637892, 4124477, 0, 0, 0⟩, ⟨11, 253, 2, 4124478, 4820000, 54377350389, 54108660789, 0⟩, ⟨11, 255, 2, 4820001, 5163312, 6775374588, 6525740988, 0⟩, ⟨11, 265, 2, 5163313, 6000000, 0, 0, 0⟩]
private def mask_g10_2_22 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505724, 82565791, 29515095, 15976006839)
  | 2 => (428925, 68249041, 23118907, 12940046287)
  | 11 => (358400, 53726000, 18152160, 9599993200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_22 : checkProfileCanon false 22 10 2 ivs_g10_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_22) (mask := mask_g10_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_22_2.symm | inr hi => subst hi; exact hst_g10_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_23_0 : statsWU 282 90 45 = (503608, 81966963, 29388480, 15806538515) := groupStats_282_90_45
private theorem hst_g10_2_23_11 : statsWU 261 78 41 = (356800, 53306800, 18069220, 9490162800) := groupStats_261_78_41
private def ivs_g10_2_23 : List AQInterval := [⟨0, 281, 3, 2996423, 3749130, 24299433195, 23753796792, 0⟩, ⟨0, 283, 3, 3749131, 3883114, 0, 0, 0⟩, ⟨0, 292, 3, 3883115, 4176685, 0, 0, 0⟩, ⟨11, 253, 2, 4176686, 4858909, 41673358437, 41410385637, 0⟩, ⟨11, 255, 2, 4858910, 5142245, 6775374588, 6525740988, 0⟩, ⟨11, 265, 2, 5142246, 6000000, 0, 0, 0⟩]
private def mask_g10_2_23 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503608, 81966963, 29388480, 15806538515)
  | 11 => (356800, 53306800, 18069220, 9490162800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_23 : checkProfileCanon false 23 10 2 ivs_g10_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_23) (mask := mask_g10_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_23_0.symm | inr hi => subst hi; exact hst_g10_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_24_0 : statsWU 281 90 45 = (501492, 81370251, 29261865, 15638265731) := groupStats_281_90_45
private theorem hst_g10_2_24_11 : statsWU 260 78 41 = (355200, 52889200, 17986280, 9381169200) := groupStats_260_78_41
private def ivs_g10_2_24 : List AQInterval := [⟨0, 284, 3, 3127494, 3911249, 0, 0, 0⟩, ⟨0, 286, 3, 3911250, 3990901, 0, 0, 0⟩, ⟨0, 292, 3, 3990902, 4145369, 0, 0, 0⟩, ⟨11, 253, 2, 4145370, 4776934, 54377350389, 54108660789, 0⟩, ⟨11, 254, 2, 4776935, 4999159, 5265378633, 5017650633, 0⟩, ⟨11, 266, 2, 4999160, 6000000, 0, 0, 0⟩]
private def mask_g10_2_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501492, 81370251, 29261865, 15638265731)
  | 11 => (355200, 52889200, 17986280, 9381169200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_24 : checkProfileCanon false 24 10 2 ivs_g10_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_24) (mask := mask_g10_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_24_0.symm | inr hi => subst hi; exact hst_g10_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_25_0 : statsWU 280 90 45 = (499376, 80775655, 29135250, 15471184255) := groupStats_280_90_45
private theorem hst_g10_2_25_11 : statsWU 259 78 41 = (353600, 52473200, 17903340, 9273009200) := groupStats_259_78_41
private theorem hst_g10_2_25_16 : statsWU 242 74 36 = (297258, 41293850, 14264092, 6823217804) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 74 36 = (53391, 2762864, 2277091, 154918556)) (by decide +kernel : tailPlate 74 36 = (1443, 70929)) (by decide +kernel)
private def ivs_g10_2_25 : List AQInterval := [⟨0, 289, 3, 3258565, 4039638, 8129795820, 7571327583, 0⟩, ⟨0, 291, 3, 4039639, 4102069, 0, 0, 0⟩, ⟨16, 242, 2, 4102070, 5090350, 51820244767, 51593388248, 0⟩, ⟨11, 266, 2, 5090351, 6000000, 0, 0, 0⟩]
private def mask_g10_2_25 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 16))))
private def pSt_g10_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499376, 80775655, 29135250, 15471184255)
  | 11 => (353600, 52473200, 17903340, 9273009200)
  | 16 => (297258, 41293850, 14264092, 6823217804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_25 : checkProfileCanon false 25 10 2 ivs_g10_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_25) (mask := mask_g10_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_11.symm | inr hi => subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_25_11.symm | inr hi => subst hi; exact hst_g10_2_25_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_26_16 : statsWU 241 74 36 = (295815, 40944644, 14193163, 6738709952) := groupStats_241_74_36
private theorem hst_g10_2_26_19 : statsWU 213 59 29 = (171585, 20732645, 6576340, 3005108225) := groupStats_213_59_29
private def ivs_g10_2_26 : List AQInterval := [⟨19, 216, 2, 3389636, 4037895, 0, 0, 0⟩, ⟨16, 239, 2, 4037896, 4846674, 45138655665, 44916954588, 0⟩, ⟨16, 241, 2, 4846675, 5148439, 0, 0, 0⟩, ⟨16, 253, 2, 5148440, 6000000, 3314633938, 3089496032, 0⟩]
private def mask_g10_2_26 (i : Nat) : Bool := (i == 16) || ((i == 19))
private def pSt_g10_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (295815, 40944644, 14193163, 6738709952)
  | 19 => (171585, 20732645, 6576340, 3005108225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_26 : checkProfileCanon false 26 10 2 ivs_g10_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_26) (mask := mask_g10_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_16.symm | inr hi => subst hi; exact hpT_g10_2_19.symm)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_26_16.symm | inr hi => subst hi; exact hst_g10_2_26_19.symm)
    (by decide +kernel)

private theorem hst_g10_2_27_16 : statsWU 240 74 36 = (294372, 40596881, 14122234, 6654899069) := groupStats_240_74_36
private theorem hst_g10_2_27_22 : statsWU 232 64 34 = (218889, 28794612, 9106416, 4544627868) := groupStats_232_64_34
private def ivs_g10_2_27 : List AQInterval := [⟨22, 231, 2, 3520707, 4034694, 38095551293, 37912688329, 0⟩, ⟨22, 231, 2, 4034695, 4372292, 0, 0, 0⟩, ⟨16, 243, 2, 4372293, 5304096, 0, 0, 0⟩, ⟨16, 253, 2, 5304097, 6000000, 0, 0, 0⟩]
private def mask_g10_2_27 (i : Nat) : Bool := (i == 16) || ((i == 22))
private def pSt_g10_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (294372, 40596881, 14122234, 6654899069)
  | 22 => (218889, 28794612, 9106416, 4544627868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_27 : checkProfileCanon false 27 10 2 ivs_g10_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_27) (mask := mask_g10_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_16.symm | inr hi => subst hi; exact hpT_g10_2_22.symm)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_27_16.symm | inr hi => subst hi; exact hst_g10_2_27_22.symm)
    (by decide +kernel)

private theorem hst_g10_2_28_11 : statsWU 256 78 41 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_41
private theorem hst_g10_2_28_14 : statsWU 246 69 34 = (267750, 37419690, 12007380, 6265192920) := groupStats_246_69_34
private theorem hst_g10_2_28_22 : statsWU 231 64 34 = (217800, 28541964, 9060128, 4486013532) := groupStats_231_64_34
private def ivs_g10_2_28 : List AQInterval := [⟨22, 233, 2, 3651778, 4206529, 27641151293, 27459585328, 0⟩, ⟨22, 233, 2, 4206530, 4472307, 0, 0, 0⟩, ⟨14, 250, 2, 4472308, 5282332, 0, 0, 0⟩, ⟨11, 266, 2, 5282333, 6000000, 0, 0, 0⟩]
private def mask_g10_2_28 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 22)))
private def pSt_g10_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348800, 51234800, 17654520, 8953498800)
  | 14 => (267750, 37419690, 12007380, 6265192920)
  | 22 => (217800, 28541964, 9060128, 4486013532)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_28 : checkProfileCanon false 28 10 2 ivs_g10_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_28) (mask := mask_g10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_2_14.symm | inr hi => subst hi; exact hpT_g10_2_22.symm)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_28_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_2_28_14.symm | inr hi => subst hi; exact hst_g10_2_28_22.symm)
    (by decide +kernel)

private theorem hst_g10_2_29_11 : statsWU 255 78 41 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_41
private theorem hst_g10_2_29_20 : statsWU 226 64 32 = (212355, 27295059, 8828688, 4200461397) := groupStats_226_64_32
private def ivs_g10_2_29 : List AQInterval := [⟨20, 232, 2, 3782849, 4395699, 21356362418, 21179992786, 0⟩, ⟨20, 231, 2, 4395700, 4538417, 0, 0, 0⟩, ⟨11, 258, 2, 4538418, 5270824, 24019354410, 23758287210, 0⟩, ⟨11, 259, 2, 5270825, 5434802, 209366505, 0, 0⟩, ⟨11, 267, 2, 5434803, 6000000, 0, 0, 0⟩]
private def mask_g10_2_29 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (347200, 50825200, 17571580, 8848641200)
  | 20 => (212355, 27295059, 8828688, 4200461397)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_29 : checkProfileCanon false 29 10 2 ivs_g10_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_29) (mask := mask_g10_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_11.symm | inr hi => subst hi; exact hpT_g10_2_20.symm)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_29_11.symm | inr hi => subst hi; exact hst_g10_2_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_2_30_11 : statsWU 254 78 41 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_41
private theorem hst_g10_2_30_20 : statsWU 225 64 32 = (211266, 27048945, 8782400, 4144839633) := groupStats_225_64_32
private def ivs_g10_2_30 : List AQInterval := [⟨20, 231, 2, 3913920, 4490085, 0, 0, 0⟩, ⟨20, 233, 2, 4490086, 4615846, 0, 0, 0⟩, ⟨11, 260, 2, 4615847, 5401078, 27139346374, 26874469562, 0⟩, ⟨11, 260, 2, 5401079, 5506619, 0, 0, 0⟩, ⟨11, 267, 2, 5506620, 6000000, 0, 0, 0⟩]
private def mask_g10_2_30 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345600, 50417200, 17488640, 8744601200)
  | 20 => (211266, 27048945, 8782400, 4144839633)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_30 : checkProfileCanon false 30 10 2 ivs_g10_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_30) (mask := mask_g10_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_11.symm | inr hi => subst hi; exact hpT_g10_2_20.symm)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_30_11.symm | inr hi => subst hi; exact hst_g10_2_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_2_31_11 : statsWU 253 78 41 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_41
private theorem hst_g10_2_31_20 : statsWU 224 64 32 = (210177, 26803920, 8736112, 4089709008) := groupStats_224_64_32
private def ivs_g10_2_31 : List AQInterval := [⟨20, 234, 2, 4044991, 4607564, 0, 0, 0⟩, ⟨11, 259, 2, 4607565, 5310529, 25569350389, 25306379177, 0⟩, ⟨11, 261, 2, 5310530, 5574593, 0, 0, 0⟩, ⟨11, 267, 2, 5574594, 6000000, 0, 0, 0⟩]
private def mask_g10_2_31 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (344000, 50010800, 17405700, 8641375600)
  | 20 => (210177, 26803920, 8736112, 4089709008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_31 : checkProfileCanon false 31 10 2 ivs_g10_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_31) (mask := mask_g10_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_11.symm | inr hi => subst hi; exact hpT_g10_2_20.symm)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_31_11.symm | inr hi => subst hi; exact hst_g10_2_31_20.symm)
    (by decide +kernel)

private theorem hst_g10_2_32_7 : statsWU 191 73 36 = (218633, 24704826, 10274345, 3257581084) := groupStats_191_73_36
private theorem hst_g10_2_32_11 : statsWU 252 78 41 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_41
private def ivs_g10_2_32 : List AQInterval := [⟨7, 215, 2, 4176062, 4860138, 0, 0, 0⟩, ⟨11, 264, 2, 4860139, 5693898, 20661338366, 20394568261, 0⟩, ⟨11, 265, 2, 5693899, 5873230, 0, 0, 0⟩, ⟨11, 267, 2, 5873231, 6000000, 0, 0, 0⟩]
private def mask_g10_2_32 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g10_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218633, 24704826, 10274345, 3257581084)
  | 11 => (342400, 49606000, 17322760, 8538961200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_32 : checkProfileCanon false 32 10 2 ivs_g10_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_32) (mask := mask_g10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_7.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_32_7.symm | inr hi => subst hi; exact hst_g10_2_32_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_33_16 : statsWU 234 74 36 = (285714, 38540606, 13696660, 6166508504) := groupStats_234_74_36
private def ivs_g10_2_33 : List AQInterval := [⟨16, 243, 2, 4307133, 4910004, 53394641149, 53166152960, 0⟩, ⟨16, 244, 2, 4910005, 5221850, 0, 0, 0⟩, ⟨16, 255, 2, 5221851, 6000000, 0, 0, 0⟩]
private def mask_g10_2_33 (i : Nat) : Bool := (i == 16)
private def pSt_g10_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285714, 38540606, 13696660, 6166508504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_33 : checkProfileCanon false 33 10 2 ivs_g10_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_33) (mask := mask_g10_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_34_16 : statsWU 233 74 36 = (284271, 38202944, 13625731, 6087495596) := groupStats_233_74_36
private def ivs_g10_2_34 : List AQInterval := [⟨16, 248, 2, 4438204, 5122610, 63301823196, 63064978554, 0⟩, ⟨16, 248, 2, 5122611, 5519649, 0, 0, 0⟩, ⟨16, 256, 2, 5519650, 6000000, 0, 0, 0⟩]
private def mask_g10_2_34 (i : Nat) : Bool := (i == 16)
private def pSt_g10_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (284271, 38202944, 13625731, 6087495596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_34 : checkProfileCanon false 34 10 2 ivs_g10_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_34) (mask := mask_g10_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_35_11 : statsWU 249 78 41 = (337600, 48401200, 17073940, 8236553200) := groupStats_249_78_41
private theorem hst_g10_2_35_16 : statsWU 232 74 36 = (282828, 37866725, 13554802, 6009156569) := groupStats_232_74_36
private def ivs_g10_2_35 : List AQInterval := [⟨16, 251, 2, 4569275, 5346194, 51426619638, 51189835737, 0⟩, ⟨11, 268, 2, 5346195, 6000000, 0, 0, 0⟩]
private def mask_g10_2_35 (i : Nat) : Bool := (i == 11) || (((i == 16)))
private def pSt_g10_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337600, 48401200, 17073940, 8236553200)
  | 16 => (282828, 37866725, 13554802, 6009156569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_35 : checkProfileCanon false 35 10 2 ivs_g10_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_35) (mask := mask_g10_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_11.symm | inr hi => subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_35_11.symm | inr hi => subst hi; exact hst_g10_2_35_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_36_11 : statsWU 248 78 41 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_41
private def ivs_g10_2_36 : List AQInterval := [⟨11, 262, 2, 4700346, 5305288, 42271330391, 41997104626, 0⟩, ⟨11, 262, 2, 5305289, 5558578, 0, 0, 0⟩, ⟨11, 268, 2, 5558579, 6000000, 0, 0, 0⟩]
private def mask_g10_2_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336000, 48002800, 16991000, 8137351600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_36 : checkProfileCanon false 36 10 2 ivs_g10_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_36) (mask := mask_g10_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_37_11 : statsWU 247 78 41 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_41
private def ivs_g10_2_37 : List AQInterval := [⟨11, 263, 2, 4831417, 5535979, 18801342366, 18536529471, 0⟩, ⟨11, 265, 2, 5535980, 5783699, 0, 0, 0⟩, ⟨11, 268, 2, 5783700, 5996487, 0, 0, 0⟩, ⟨11, 269, 2, 5996488, 6000000, 0, 0, 0⟩]
private def mask_g10_2_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_37 : checkProfileCanon false 37 10 2 ivs_g10_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_37) (mask := mask_g10_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_38_11 : statsWU 246 78 41 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_41
private def ivs_g10_2_38 : List AQInterval := [⟨11, 265, 2, 4962488, 5719396, 9201342366, 8938435071, 0⟩, ⟨11, 267, 2, 5719397, 5911191, 0, 0, 0⟩, ⟨11, 269, 2, 5911192, 6000000, 0, 0, 0⟩]
private def mask_g10_2_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_38 : checkProfileCanon false 38 10 2 ivs_g10_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_38) (mask := mask_g10_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_39_11 : statsWU 245 78 41 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_41
private def ivs_g10_2_39 : List AQInterval := [⟨11, 267, 2, 5093559, 5890701, 0, 0, 0⟩, ⟨11, 269, 2, 5890702, 6000000, 0, 0, 0⟩]
private def mask_g10_2_39 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_39 : checkProfileCanon false 39 10 2 ivs_g10_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_39) (mask := mask_g10_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_39_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_40_2 : statsWU 260 83 41 = (396417, 59488135, 21325549, 10578107113) := groupStats_260_83_41
private def ivs_g10_2_40 : List AQInterval := [⟨2, 278, 2, 5224630, 5781176, 89484023846, 89164789000, 0⟩, ⟨2, 279, 2, 5781177, 6000000, 23282446082, 22980252064, 0⟩]
private def mask_g10_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_40 : checkProfileCanon false 40 10 2 ivs_g10_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_40) (mask := mask_g10_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_41_2 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) := groupStats_259_83_41
private def ivs_g10_2_41 : List AQInterval := [⟨2, 279, 2, 5355701, 6000000, 46348037166, 46039441920, 0⟩]
private def mask_g10_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_41 : checkProfileCanon false 41 10 2 ivs_g10_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_41) (mask := mask_g10_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_41_2.symm)
    (by decide +kernel)

theorem groupLo_10_2_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 10 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g10_2_8, hpr_g10_2_8⟩
  | 9 => exact ⟨ivs_g10_2_9, hpr_g10_2_9⟩
  | 10 => exact ⟨ivs_g10_2_10, hpr_g10_2_10⟩
  | 11 => exact ⟨ivs_g10_2_11, hpr_g10_2_11⟩
  | 12 => exact ⟨ivs_g10_2_12, hpr_g10_2_12⟩
  | 13 => exact ⟨ivs_g10_2_13, hpr_g10_2_13⟩
  | 14 => exact ⟨ivs_g10_2_14, hpr_g10_2_14⟩
  | 15 => exact ⟨ivs_g10_2_15, hpr_g10_2_15⟩
  | 16 => exact ⟨ivs_g10_2_16, hpr_g10_2_16⟩
  | 17 => exact ⟨ivs_g10_2_17, hpr_g10_2_17⟩
  | 18 => exact ⟨ivs_g10_2_18, hpr_g10_2_18⟩
  | 19 => exact ⟨ivs_g10_2_19, hpr_g10_2_19⟩
  | 20 => exact ⟨ivs_g10_2_20, hpr_g10_2_20⟩
  | 21 => exact ⟨ivs_g10_2_21, hpr_g10_2_21⟩
  | 22 => exact ⟨ivs_g10_2_22, hpr_g10_2_22⟩
  | 23 => exact ⟨ivs_g10_2_23, hpr_g10_2_23⟩
  | 24 => exact ⟨ivs_g10_2_24, hpr_g10_2_24⟩
  | 25 => exact ⟨ivs_g10_2_25, hpr_g10_2_25⟩
  | 26 => exact ⟨ivs_g10_2_26, hpr_g10_2_26⟩
  | 27 => exact ⟨ivs_g10_2_27, hpr_g10_2_27⟩
  | 28 => exact ⟨ivs_g10_2_28, hpr_g10_2_28⟩
  | 29 => exact ⟨ivs_g10_2_29, hpr_g10_2_29⟩
  | 30 => exact ⟨ivs_g10_2_30, hpr_g10_2_30⟩
  | 31 => exact ⟨ivs_g10_2_31, hpr_g10_2_31⟩
  | 32 => exact ⟨ivs_g10_2_32, hpr_g10_2_32⟩
  | 33 => exact ⟨ivs_g10_2_33, hpr_g10_2_33⟩
  | 34 => exact ⟨ivs_g10_2_34, hpr_g10_2_34⟩
  | 35 => exact ⟨ivs_g10_2_35, hpr_g10_2_35⟩
  | 36 => exact ⟨ivs_g10_2_36, hpr_g10_2_36⟩
  | 37 => exact ⟨ivs_g10_2_37, hpr_g10_2_37⟩
  | 38 => exact ⟨ivs_g10_2_38, hpr_g10_2_38⟩
  | 39 => exact ⟨ivs_g10_2_39, hpr_g10_2_39⟩
  | 40 => exact ⟨ivs_g10_2_40, hpr_g10_2_40⟩
  | 41 => exact ⟨ivs_g10_2_41, hpr_g10_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
