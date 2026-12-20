import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup16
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
private abbrev pB_g9_4_7 := baseRank_59_27
private abbrev pT_g9_4_7 := tailRank_59_27
private theorem hpT_g9_4_7 : buildWUTables 59 27 = (pB_g9_4_7, pT_g9_4_7) := rank_eq_59_27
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
private abbrev pB_g9_4_39 := baseRank_54_24
private abbrev pT_g9_4_39 := tailRank_54_24
private theorem hpT_g9_4_39 : buildWUTables 54 24 = (pB_g9_4_39, pT_g9_4_39) := rank_eq_54_24
private abbrev pB_g9_4_51 := baseRank_84_39
private abbrev pT_g9_4_51 := tailRank_84_39
private theorem hpT_g9_4_51 : buildWUTables 84 39 = (pB_g9_4_51, pT_g9_4_51) := rank_eq_84_39
private abbrev pB_g9_4_54 := baseRank_82_39
private abbrev pT_g9_4_54 := tailRank_82_39
private theorem hpT_g9_4_54 : buildWUTables 82 39 = (pB_g9_4_54, pT_g9_4_54) := rank_eq_82_39
private abbrev pB_g9_4_58 := baseRank_82_38
private abbrev pT_g9_4_58 := tailRank_82_38
private theorem hpT_g9_4_58 : buildWUTables 82 38 = (pB_g9_4_58, pT_g9_4_58) := rank_eq_82_38
private def pTbl_g9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_4_0, pT_g9_4_0)
  | 5 => (pB_g9_4_5, pT_g9_4_5)
  | 7 => (pB_g9_4_7, pT_g9_4_7)
  | 13 => (pB_g9_4_13, pT_g9_4_13)
  | 14 => (pB_g9_4_14, pT_g9_4_14)
  | 19 => (pB_g9_4_19, pT_g9_4_19)
  | 20 => (pB_g9_4_20, pT_g9_4_20)
  | 36 => (pB_g9_4_36, pT_g9_4_36)
  | 39 => (pB_g9_4_39, pT_g9_4_39)
  | 51 => (pB_g9_4_51, pT_g9_4_51)
  | 54 => (pB_g9_4_54, pT_g9_4_54)
  | 58 => (pB_g9_4_58, pT_g9_4_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_4_5_5 : statsWU 279 79 39 = (394420, 62587320, 20258920, 11886315740) := groupStats_279_79_39
private theorem hst_g9_4_5_36 : statsWU 300 91 43 = (550858, 94771292, 32503086, 19400598910) := groupStats_300_91_43
private theorem hst_g9_4_5_51 : statsWU 295 84 39 = (467360, 78465420, 25465520, 15758412740) := groupStats_295_84_39
private def ivs_g9_4_5 : List AQInterval := [⟨5, 237, 4, 639746, 1412516, 27184774332, 25815488417, 0⟩, ⟨51, 257, 4, 1412517, 1856388, 0, 0, 0⟩, ⟨36, 269, 4, 1856389, 2212613, 0, 0, 0⟩, ⟨5, 248, 3, 2212614, 2729009, 42029156617, 41296437631, 0⟩, ⟨5, 245, 2, 2729010, 6000000, 0, 0, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (394420, 62587320, 20258920, 11886315740)
  | 36 => (550858, 94771292, 32503086, 19400598910)
  | 51 => (467360, 78465420, 25465520, 15758412740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_5 : checkProfileCanon false 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_5_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_5_36.symm | inr hi => subst hi; exact hst_g9_4_5_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_6_5 : statsWU 278 79 39 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_39
private theorem hst_g9_4_6_36 : statsWU 299 91 43 = (548702, 94124492, 32372824, 19206558910) := groupStats_299_91_43
private theorem hst_g9_4_6_51 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) := groupStats_294_84_39
private def ivs_g9_4_6 : List AQInterval := [⟨5, 240, 4, 770817, 1536488, 9652651768, 8527499624, 0⟩, ⟨51, 260, 4, 1536489, 1944426, 0, 0, 0⟩, ⟨36, 271, 4, 1944427, 2280272, 0, 0, 0⟩, ⟨5, 249, 3, 2280273, 2761938, 39244502067, 38331000359, 0⟩, ⟨5, 246, 2, 2761939, 6000000, 0, 0, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (392780, 62129760, 20172820, 11758656500)
  | 36 => (548702, 94124492, 32372824, 19206558910)
  | 51 => (465520, 77922620, 25363020, 15598286740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_6 : checkProfileCanon false 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_6_36.symm | inr hi => subst hi; exact hst_g9_4_6_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_7_5 : statsWU 277 79 39 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_39
private theorem hst_g9_4_7_36 : statsWU 298 91 43 = (546546, 93479848, 32242562, 19013810354) := groupStats_298_91_43
private theorem hst_g9_4_7_51 : statsWU 293 84 39 = (463680, 77381660, 25260520, 15439244500) := groupStats_293_84_39
private def ivs_g9_4_7 : List AQInterval := [⟨5, 244, 4, 901888, 1640659, 875867457, 0, 0⟩, ⟨51, 262, 4, 1640660, 1992793, 0, 0, 0⟩, ⟨36, 272, 4, 1992794, 2309356, 0, 0, 0⟩, ⟨5, 250, 3, 2309357, 2764903, 52815090878, 51667991311, 0⟩, ⟨51, 252, 2, 2764904, 4179859, 229328820667, 228673845644, 0⟩, ⟨5, 248, 2, 4179860, 6000000, 0, 0, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391140, 61673840, 20086720, 11631910740)
  | 36 => (546546, 93479848, 32242562, 19013810354)
  | 51 => (463680, 77381660, 25260520, 15439244500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_7 : checkProfileCanon false 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_7_36.symm | inr hi => subst hi; exact hst_g9_4_7_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_8_5 : statsWU 276 79 39 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_39
private theorem hst_g9_4_8_36 : statsWU 297 91 43 = (544390, 92837360, 32112300, 18822348930) := groupStats_297_91_43
private theorem hst_g9_4_8_51 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) := groupStats_292_84_39
private def ivs_g9_4_8 : List AQInterval := [⟨51, 257, 4, 1032959, 1759125, 37912914701, 36226446811, 0⟩, ⟨36, 266, 4, 1759126, 2069293, 10838617283, 9506538875, 0⟩, ⟨36, 274, 4, 2069294, 2365573, 0, 0, 0⟩, ⟨5, 251, 3, 2365574, 2819089, 47824553988, 46507506809, 0⟩, ⟨51, 270, 3, 2819090, 3366676, 25386975458, 24522771750, 0⟩, ⟨5, 249, 2, 3366677, 6000000, 0, 0, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389500, 61219560, 20000620, 11506075180)
  | 36 => (544390, 92837360, 32112300, 18822348930)
  | 51 => (461840, 76842540, 25158020, 15281282340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_8 : checkProfileCanon false 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_8_36.symm | inr hi => subst hi; exact hst_g9_4_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_9_5 : statsWU 275 79 39 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_39
private theorem hst_g9_4_9_36 : statsWU 296 91 43 = (542234, 92197028, 31982038, 18632170326) := groupStats_296_91_43
private theorem hst_g9_4_9_51 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) := groupStats_291_84_39
private def ivs_g9_4_9 : List AQInterval := [⟨51, 260, 4, 1164030, 1890318, 16802342435, 15453743644, 0⟩, ⟨36, 269, 4, 1890319, 2190779, 0, 0, 0⟩, ⟨5, 246, 3, 2190780, 2533531, 50967011739, 49356346184, 0⟩, ⟨5, 254, 3, 2533532, 3035038, 20699026970, 19676579535, 0⟩, ⟨36, 277, 3, 3035039, 3603167, 52248844783, 51225255417, 0⟩, ⟨5, 251, 2, 3603168, 6000000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (387860, 60766920, 19914520, 11381146540)
  | 36 => (542234, 92197028, 31982038, 18632170326)
  | 51 => (460000, 76305260, 25055520, 15124396580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_9 : checkProfileCanon false 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_9_36.symm | inr hi => subst hi; exact hst_g9_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_10_5 : statsWU 274 79 39 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_39
private theorem hst_g9_4_10_36 : statsWU 295 91 43 = (540078, 91558852, 31851776, 18443270230) := groupStats_295_91_43
private theorem hst_g9_4_10_51 : statsWU 290 84 39 = (458160, 75769820, 24953020, 14968583540) := groupStats_290_84_39
private def ivs_g9_4_10 : List AQInterval := [⟨51, 263, 4, 1295101, 1996572, 0, 0, 0⟩, ⟨36, 272, 4, 1996573, 2290788, 0, 0, 0⟩, ⟨5, 249, 3, 2290789, 2676942, 56838014067, 52739889180, 0⟩, ⟨5, 257, 3, 2676943, 3167852, 18939494710, 17988072813, 0⟩, ⟨36, 280, 3, 3167853, 3720887, 57798256184, 56781293196, 0⟩, ⟨5, 252, 2, 3720888, 6000000, 0, 0, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386220, 60315920, 19828420, 11257121540)
  | 36 => (540078, 91558852, 31851776, 18443270230)
  | 51 => (458160, 75769820, 24953020, 14968583540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_10 : checkProfileCanon false 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_10_36.symm | inr hi => subst hi; exact hst_g9_4_10_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_11_5 : statsWU 273 79 39 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_39
private theorem hst_g9_4_11_36 : statsWU 294 91 43 = (537922, 90922832, 31721514, 18255644330) := groupStats_294_91_43
private theorem hst_g9_4_11_51 : statsWU 289 84 39 = (456320, 75236220, 24850520, 14813839540) := groupStats_289_84_39
private def ivs_g9_4_11 : List AQInterval := [⟨51, 265, 4, 1426172, 2014978, 0, 0, 0⟩, ⟨36, 273, 4, 2014979, 2316118, 0, 0, 0⟩, ⟨5, 249, 3, 2316119, 2705358, 44190428562, 43033612289, 0⟩, ⟨5, 257, 3, 2705359, 3203034, 3910669890, 3186995030, 0⟩, ⟨51, 277, 3, 3203035, 3718671, 0, 0, 0⟩, ⟨5, 253, 2, 3718672, 6000000, 0, 0, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384580, 59866560, 19742320, 11133996900)
  | 36 => (537922, 90922832, 31721514, 18255644330)
  | 51 => (456320, 75236220, 24850520, 14813839540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_11 : checkProfileCanon false 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_11_36.symm | inr hi => subst hi; exact hst_g9_4_11_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_12_5 : statsWU 272 79 39 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_39
private theorem hst_g9_4_12_36 : statsWU 293 91 43 = (535766, 90288968, 31591252, 18069288314) := groupStats_293_91_43
private theorem hst_g9_4_12_51 : statsWU 288 84 39 = (454480, 74704460, 24748020, 14660160900) := groupStats_288_84_39
private def ivs_g9_4_12 : List AQInterval := [⟨36, 269, 4, 1557243, 2053819, 51472967530, 49824328727, 0⟩, ⟨36, 274, 4, 2053820, 2337362, 0, 0, 0⟩, ⟨5, 249, 3, 2337363, 2711581, 37655824023, 36445994739, 0⟩, ⟨5, 257, 3, 2711582, 3196575, 4080236204, 3279410276, 0⟩, ⟨51, 277, 3, 3196576, 3713050, 0, 0, 0⟩, ⟨5, 225, 1, 3713051, 6000000, 289566806345, 289249643148, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382940, 59418840, 19656220, 11011769340)
  | 36 => (535766, 90288968, 31591252, 18069288314)
  | 51 => (454480, 74704460, 24748020, 14660160900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_12 : checkProfileCanon false 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_12_36.symm | inr hi => subst hi; exact hst_g9_4_12_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_13_5 : statsWU 271 79 39 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_39
private theorem hst_g9_4_13_36 : statsWU 292 91 43 = (533610, 89657260, 31460990, 17884197870) := groupStats_292_91_43
private theorem hst_g9_4_13_51 : statsWU 287 84 39 = (452640, 74174540, 24645520, 14507543940) := groupStats_287_84_39
private def ivs_g9_4_13 : List AQInterval := [⟨36, 273, 4, 1688314, 2221540, 26821522454, 25502067856, 0⟩, ⟨5, 246, 3, 2221541, 2477502, 56847835150, 54978328782, 0⟩, ⟨5, 252, 3, 2477503, 2894428, 24716421892, 23789317514, 0⟩, ⟨51, 271, 3, 2894429, 3350799, 33252829097, 31746593260, 0⟩, ⟨36, 283, 3, 3350800, 3871519, 37715733214, 36465598475, 0⟩, ⟨5, 226, 1, 3871520, 6000000, 337304695570, 336983268014, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (381300, 58972760, 19570120, 10890435580)
  | 36 => (533610, 89657260, 31460990, 17884197870)
  | 51 => (452640, 74174540, 24645520, 14507543940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_13 : checkProfileCanon false 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_13_36.symm | inr hi => subst hi; exact hst_g9_4_13_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_14_5 : statsWU 270 79 39 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_39
private theorem hst_g9_4_14_36 : statsWU 291 91 43 = (531454, 89027708, 31330728, 17700368686) := groupStats_291_91_43
private theorem hst_g9_4_14_51 : statsWU 286 84 39 = (450800, 73646460, 24543020, 14355984980) := groupStats_286_84_39
private def ivs_g9_4_14 : List AQInterval := [⟨36, 276, 4, 1819385, 2358353, 989334597, 0, 0⟩, ⟨5, 249, 3, 2358354, 2698926, 35715907935, 34437409119, 0⟩, ⟨5, 256, 3, 2698927, 3139676, 0, 0, 0⟩, ⟨51, 276, 3, 3139677, 3630911, 12747767625, 11889233942, 0⟩, ⟨36, 289, 3, 3630912, 4187949, 19275320948, 17809887934, 0⟩, ⟨5, 258, 2, 4187950, 6000000, 0, 0, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379660, 58528320, 19484020, 10769992340)
  | 36 => (531454, 89027708, 31330728, 17700368686)
  | 51 => (450800, 73646460, 24543020, 14355984980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_14 : checkProfileCanon false 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_14_36.symm | inr hi => subst hi; exact hst_g9_4_14_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_15_5 : statsWU 269 79 39 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_39
private theorem hst_g9_4_15_7 : statsWU 202 59 27 = (160314, 18484312, 6115466, 2545856698) := groupStats_202_59_27
private theorem hst_g9_4_15_13 : statsWU 202 71 32 = (221100, 26107840, 10088760, 3624428500) := groupStats_202_71_32
private theorem hst_g9_4_15_14 : statsWU 259 70 32 = (289575, 42427671, 13142217, 7469396649) := groupStats_259_70_32
private theorem hst_g9_4_15_39 : statsWU 202 54 24 = (136400, 15566650, 4759700, 2137609650) := groupStats_202_54_24
private def ivs_g9_4_15 : List AQInterval := [⟨14, 243, 3, 1950456, 2658139, 7802460017, 7104297366, 0⟩, ⟨39, 190, 2, 2658140, 3098748, 10891624117, 10655084021, 0⟩, ⟨7, 195, 2, 3098749, 3661339, 5962143828, 5705230788, 0⟩, ⟨13, 202, 2, 3661340, 4399141, 12654514744, 12320574379, 0⟩, ⟨5, 259, 2, 4399142, 6000000, 0, 0, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14) || ((i == 39)))))
private def pSt_g9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378020, 58085520, 19397920, 10650436340)
  | 7 => (160314, 18484312, 6115466, 2545856698)
  | 13 => (221100, 26107840, 10088760, 3624428500)
  | 14 => (289575, 42427671, 13142217, 7469396649)
  | 39 => (136400, 15566650, 4759700, 2137609650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_15 : checkProfileCanon false 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_14.symm | inr hi => subst hi; exact hpT_g9_4_39.symm)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_15_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_15_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_15_14.symm | inr hi => subst hi; exact hst_g9_4_15_39.symm)
    (by decide +kernel)

private theorem hst_g9_4_16_5 : statsWU 268 79 39 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_39
private theorem hst_g9_4_16_7 : statsWU 201 59 27 = (159390, 18297664, 6079388, 2508153802) := groupStats_201_59_27
private theorem hst_g9_4_16_13 : statsWU 201 71 32 = (219780, 25841200, 10026764, 3570567220) := groupStats_201_71_32
private theorem hst_g9_4_16_14 : statsWU 258 70 32 = (288288, 42094338, 13082564, 7383063402) := groupStats_258_70_32
private def ivs_g9_4_16 : List AQInterval := [⟨14, 245, 3, 2081527, 2730088, 0, 0, 0⟩, ⟨5, 257, 3, 2730089, 3152617, 9687895187, 8646512345, 0⟩, ⟨7, 196, 2, 3152618, 3700320, 7863911408, 7597163975, 0⟩, ⟨13, 203, 2, 3700321, 4437393, 17109983238, 16765133548, 0⟩, ⟨5, 260, 2, 4437394, 6000000, 0, 0, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14))))
private def pSt_g9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376380, 57644360, 19311820, 10531764300)
  | 7 => (159390, 18297664, 6079388, 2508153802)
  | 13 => (219780, 25841200, 10026764, 3570567220)
  | 14 => (288288, 42094338, 13082564, 7383063402)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_16 : checkProfileCanon false 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_16_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_16_13.symm | inr hi => subst hi; exact hst_g9_4_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_17_5 : statsWU 267 79 39 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_39
private theorem hst_g9_4_17_7 : statsWU 200 59 27 = (158466, 18111940, 6043310, 2470823278) := groupStats_200_59_27
private theorem hst_g9_4_17_13 : statsWU 200 71 32 = (218460, 25575880, 9964768, 3517237900) := groupStats_200_71_32
private theorem hst_g9_4_17_19 : statsWU 250 75 34 = (313845, 44932265, 15214255, 7663894735) := groupStats_250_75_34
private theorem hst_g9_4_17_36 : statsWU 288 91 43 = (524986, 87151988, 30939942, 17156405574) := groupStats_288_91_43
private def ivs_g9_4_17 : List AQInterval := [⟨19, 240, 3, 2212598, 2776555, 19345424107, 18132518564, 0⟩, ⟨5, 258, 3, 2776556, 3187958, 10130810391, 8918812264, 0⟩, ⟨7, 196, 2, 3187959, 3708496, 4636040889, 4362295708, 0⟩, ⟨13, 203, 2, 3708497, 4414230, 18688788181, 18341781883, 0⟩, ⟨36, 274, 2, 4414231, 5426764, 194712116318, 193994759665, 0⟩, ⟨5, 262, 2, 5426765, 6000000, 0, 0, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374740, 57204840, 19225720, 10413972940)
  | 7 => (158466, 18111940, 6043310, 2470823278)
  | 13 => (218460, 25575880, 9964768, 3517237900)
  | 19 => (313845, 44932265, 15214255, 7663894735)
  | 36 => (524986, 87151988, 30939942, 17156405574)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_17 : checkProfileCanon false 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_19.symm | inr hi => subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_17_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_17_19.symm | inr hi => subst hi; exact hst_g9_4_17_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_18_5 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_39
private theorem hst_g9_4_18_7 : statsWU 199 59 27 = (157542, 17927140, 6007232, 2433863278) := groupStats_199_59_27
private theorem hst_g9_4_18_13 : statsWU 199 71 32 = (217140, 25311880, 9902772, 3464437900) := groupStats_199_71_32
private theorem hst_g9_4_18_19 : statsWU 249 75 34 = (312375, 44564765, 15141280, 7572019735) := groupStats_249_75_34
private theorem hst_g9_4_18_36 : statsWU 287 91 43 = (522830, 86531060, 30809680, 16977578310) := groupStats_287_91_43
private def ivs_g9_4_18 : List AQInterval := [⟨19, 242, 3, 2343669, 2911358, 4070120353, 3245756324, 0⟩, ⟨5, 260, 3, 2911359, 3290487, 0, 0, 0⟩, ⟨7, 197, 2, 3290488, 3794206, 0, 0, 0⟩, ⟨13, 204, 2, 3794207, 4535815, 9315249945, 9037031214, 0⟩, ⟨36, 275, 2, 4535816, 5444305, 191215946542, 190158593288, 0⟩, ⟨5, 263, 2, 5444306, 6000000, 0, 0, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373100, 56766960, 19139620, 10297058980)
  | 7 => (157542, 17927140, 6007232, 2433863278)
  | 13 => (217140, 25311880, 9902772, 3464437900)
  | 19 => (312375, 44564765, 15141280, 7572019735)
  | 36 => (522830, 86531060, 30809680, 16977578310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_18 : checkProfileCanon false 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_19.symm | inr hi => subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_18_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_18_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_18_19.symm | inr hi => subst hi; exact hst_g9_4_18_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_19_0 : statsWU 172 62 28 = (144130, 14541905, 5734750, 1721713035) := groupStats_172_62_28
private theorem hst_g9_4_19_5 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_39
private theorem hst_g9_4_19_7 : statsWU 198 59 27 = (156618, 17743264, 5971154, 2397271954) := groupStats_198_59_27
private theorem hst_g9_4_19_13 : statsWU 198 71 32 = (215820, 25049200, 9840776, 3412164580) := groupStats_198_71_32
private theorem hst_g9_4_19_51 : statsWU 281 84 39 = (441600, 71033660, 24030520, 13613931380) := groupStats_281_84_39
private def ivs_g9_4_19 : List AQInterval := [⟨5, 256, 3, 2474740, 2982346, 38388736650, 37269897872, 0⟩, ⟨51, 272, 3, 2982347, 3371395, 28239134472, 27182867619, 0⟩, ⟨7, 198, 2, 3371396, 3843633, 0, 0, 0⟩, ⟨13, 205, 2, 3843634, 4575805, 12512933873, 12175758129, 0⟩, ⟨0, 165, 1, 4575806, 6000000, 67717172319, 67598533288, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 7) || ((i == 13) || ((i == 51)))))
private def pSt_g9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144130, 14541905, 5734750, 1721713035)
  | 5 => (371460, 56330720, 19053520, 10181019140)
  | 7 => (156618, 17743264, 5971154, 2397271954)
  | 13 => (215820, 25049200, 9840776, 3412164580)
  | 51 => (441600, 71033660, 24030520, 13613931380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_19 : checkProfileCanon false 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_19_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_19_13.symm | inr hi => subst hi; exact hst_g9_4_19_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_20_5 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_39
private theorem hst_g9_4_20_20 : statsWU 203 74 34 = (239645, 28583765, 11401180, 3995147625) := groupStats_203_74_34
private theorem hst_g9_4_20_36 : statsWU 285 91 43 = (518518, 85295672, 30549156, 16623638570) := groupStats_285_91_43
private theorem hst_g9_4_20_51 : statsWU 280 84 39 = (439760, 70516620, 23928020, 13468643140) := groupStats_280_84_39
private def ivs_g9_4_20 : List AQInterval := [⟨5, 259, 3, 2605811, 3145822, 24346955933, 23460068164, 0⟩, ⟨51, 275, 3, 3145823, 3553210, 7755336519, 6898937982, 0⟩, ⟨36, 286, 3, 3553211, 4045218, 4288276190, 3163183613, 0⟩, ⟨20, 212, 2, 4045219, 4870581, 13206959329, 12829939769, 0⟩, ⟨36, 280, 2, 4870582, 5862023, 164149748800, 163154762088, 0⟩, ⟨5, 265, 2, 5862024, 6000000, 0, 0, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | 20 => (239645, 28583765, 11401180, 3995147625)
  | 36 => (518518, 85295672, 30549156, 16623638570)
  | 51 => (439760, 70516620, 23928020, 13468643140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_20 : checkProfileCanon false 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_20_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_20_36.symm | inr hi => subst hi; exact hst_g9_4_20_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_21_5 : statsWU 263 79 39 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_39
private theorem hst_g9_4_21_13 : statsWU 196 71 32 = (213180, 24527800, 9716784, 3309187420) := groupStats_196_71_32
private theorem hst_g9_4_21_20 : statsWU 202 74 34 = (238210, 28292460, 11330830, 3936012710) := groupStats_202_74_34
private theorem hst_g9_4_21_36 : statsWU 284 91 43 = (516362, 84681212, 30418894, 16448517470) := groupStats_284_91_43
private theorem hst_g9_4_21_51 : statsWU 279 84 39 = (437920, 70001420, 23825520, 13324387140) := groupStats_279_84_39
private def ivs_g9_4_21 : List AQInterval := [⟨5, 261, 3, 2736882, 3281383, 6973159467, 6247644087, 0⟩, ⟨51, 278, 3, 3281384, 3695378, 4116478073, 3239045253, 0⟩, ⟨13, 201, 2, 3695379, 4203060, 17136906505, 16800201163, 0⟩, ⟨20, 214, 2, 4203061, 5073258, 0, 0, 0⟩, ⟨36, 280, 2, 5073259, 6000000, 95149771296, 94466166927, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | 13 => (213180, 24527800, 9716784, 3309187420)
  | 20 => (238210, 28292460, 11330830, 3936012710)
  | 36 => (516362, 84681212, 30418894, 16448517470)
  | 51 => (437920, 70001420, 23825520, 13324387140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_21 : checkProfileCanon false 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_21_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_21_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_21_36.symm | inr hi => subst hi; exact hst_g9_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_22_5 : statsWU 262 79 39 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_39
private theorem hst_g9_4_22_13 : statsWU 195 71 32 = (211860, 24269080, 9654788, 3258478300) := groupStats_195_71_32
private theorem hst_g9_4_22_20 : statsWU 201 74 34 = (236775, 28002590, 11260480, 3877458970) := groupStats_201_74_34
private theorem hst_g9_4_22_36 : statsWU 283 91 43 = (514206, 84068908, 30288632, 16274623134) := groupStats_283_91_43
private theorem hst_g9_4_22_51 : statsWU 278 84 39 = (436080, 69488060, 23723020, 13181159700) := groupStats_278_84_39
private def ivs_g9_4_22 : List AQInterval := [⟨5, 264, 3, 2867953, 3376094, 502542839, 0, 0⟩, ⟨51, 280, 3, 3376095, 3784430, 557568697, 0, 0⟩, ⟨13, 203, 2, 3784431, 4344916, 17893216327, 17520096682, 0⟩, ⟨20, 216, 2, 4344917, 5198705, 0, 0, 0⟩, ⟨36, 281, 2, 5198706, 6000000, 87097196043, 86422183753, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | 13 => (211860, 24269080, 9654788, 3258478300)
  | 20 => (236775, 28002590, 11260480, 3877458970)
  | 36 => (514206, 84068908, 30288632, 16274623134)
  | 51 => (436080, 69488060, 23723020, 13181159700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_22 : checkProfileCanon false 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_22_36.symm | inr hi => subst hi; exact hst_g9_4_22_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_23_5 : statsWU 261 79 39 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_39
private theorem hst_g9_4_23_19 : statsWU 244 75 34 = (305025, 42749315, 14776405, 7123588885) := groupStats_244_75_34
private theorem hst_g9_4_23_20 : statsWU 200 74 34 = (235340, 27714155, 11190130, 3819483535) := groupStats_200_74_34
private theorem hst_g9_4_23_36 : statsWU 282 91 43 = (512050, 83458760, 30158370, 16101951250) := groupStats_282_91_43
private theorem hst_g9_4_23_51 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) := groupStats_277_84_39
private def ivs_g9_4_23 : List AQInterval := [⟨51, 276, 3, 2999024, 3498315, 35608328202, 34530497764, 0⟩, ⟨36, 285, 3, 3498316, 3943018, 23779647183, 22775630750, 0⟩, ⟨20, 209, 2, 3943019, 4601809, 14673701404, 14177418763, 0⟩, ⟨19, 249, 2, 4601810, 5378948, 35079893227, 34369018389, 0⟩, ⟨5, 268, 2, 5378949, 6000000, 0, 0, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364900, 54602160, 18709120, 9725535380)
  | 19 => (305025, 42749315, 14776405, 7123588885)
  | 20 => (235340, 27714155, 11190130, 3819483535)
  | 36 => (512050, 83458760, 30158370, 16101951250)
  | 51 => (434240, 68976540, 23620520, 13038957140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_23 : checkProfileCanon false 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_23_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_23_36.symm | inr hi => subst hi; exact hst_g9_4_23_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_24_5 : statsWU 260 79 39 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_39
private theorem hst_g9_4_24_14 : statsWU 250 70 32 = (277992, 39474006, 12605340, 6716134854) := groupStats_250_70_32
private theorem hst_g9_4_24_20 : statsWU 199 74 34 = (233905, 27427155, 11119780, 3762083535) := groupStats_199_74_34
private theorem hst_g9_4_24_36 : statsWU 281 91 43 = (509894, 82850768, 30028108, 15930497506) := groupStats_281_91_43
private theorem hst_g9_4_24_51 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) := groupStats_276_84_39
private def ivs_g9_4_24 : List AQInterval := [⟨51, 279, 3, 3130095, 3664410, 19804377238, 18947032101, 0⟩, ⟨36, 288, 3, 3664411, 4125655, 0, 0, 0⟩, ⟨20, 212, 2, 4125656, 4883191, 2419731578, 2114966334, 0⟩, ⟨14, 256, 2, 4883192, 5445079, 6690859751, 6319573454, 0⟩, ⟨5, 268, 2, 5445080, 6000000, 0, 0, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363260, 54174120, 18623020, 9613816940)
  | 14 => (277992, 39474006, 12605340, 6716134854)
  | 20 => (233905, 27427155, 11119780, 3762083535)
  | 36 => (509894, 82850768, 30028108, 15930497506)
  | 51 => (432400, 68466860, 23518020, 12897775780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_24 : checkProfileCanon false 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_24_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_24_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_24_36.symm | inr hi => subst hi; exact hst_g9_4_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_25_5 : statsWU 259 79 39 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_39
private theorem hst_g9_4_25_20 : statsWU 198 74 34 = (232470, 27141590, 11049430, 3705256100) := groupStats_198_74_34
private theorem hst_g9_4_25_36 : statsWU 280 91 43 = (507738, 82244932, 29897846, 15760257590) := groupStats_280_91_43
private theorem hst_g9_4_25_51 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) := groupStats_275_84_39
private def ivs_g9_4_25 : List AQInterval := [⟨51, 281, 3, 3261166, 3795133, 854173604, 1641013, 0⟩, ⟨36, 291, 3, 3795134, 4252302, 0, 0, 0⟩, ⟨20, 214, 2, 4252303, 5025646, 0, 0, 0⟩, ⟨5, 265, 2, 5025647, 5593224, 53275201263, 52291540729, 0⟩, ⟨5, 268, 2, 5593225, 6000000, 0, 0, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (361620, 53747720, 18536920, 9502952940)
  | 20 => (232470, 27141590, 11049430, 3705256100)
  | 36 => (507738, 82244932, 29897846, 15760257590)
  | 51 => (430560, 67959020, 23415520, 12757611940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_25 : checkProfileCanon false 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_51.symm)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_25_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_25_36.symm | inr hi => subst hi; exact hst_g9_4_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_4_26_5 : statsWU 258 79 39 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_39
private theorem hst_g9_4_26_13 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := groupStats_191_71_32
private theorem hst_g9_4_26_20 : statsWU 197 74 34 = (231035, 26857460, 10979080, 3648998360) := groupStats_197_74_34
private theorem hst_g9_4_26_36 : statsWU 279 91 43 = (505582, 81641252, 29767584, 15591227190) := groupStats_279_91_43
private def ivs_g9_4_26 : List AQInterval := [⟨36, 286, 3, 3392237, 3904859, 45483324605, 44167375386, 0⟩, ⟨13, 203, 2, 3904860, 4352432, 4343555509, 4077385476, 0⟩, ⟨20, 216, 2, 4352433, 5132625, 2519582555, 2228221378, 0⟩, ⟨5, 267, 2, 5132626, 5765397, 47941231918, 47108843023, 0⟩, ⟨5, 268, 2, 5765398, 6000000, 0, 0, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36))))
private def pSt_g9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359980, 53322960, 18450820, 9392940100)
  | 13 => (206580, 23247400, 9406804, 3060776620)
  | 20 => (231035, 26857460, 10979080, 3648998360)
  | 36 => (505582, 81641252, 29767584, 15591227190)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_26 : checkProfileCanon false 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_26_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_26_20.symm | inr hi => subst hi; exact hst_g9_4_26_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_27_5 : statsWU 257 79 39 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_39
private theorem hst_g9_4_27_19 : statsWU 240 75 34 = (299145, 41323415, 14484505, 6777800785) := groupStats_240_75_34
private theorem hst_g9_4_27_20 : statsWU 196 74 34 = (229600, 26574765, 10908730, 3593307445) := groupStats_196_74_34
private theorem hst_g9_4_27_36 : statsWU 278 91 43 = (503426, 81039728, 29637322, 15423401994) := groupStats_278_91_43
private def ivs_g9_4_27 : List AQInterval := [⟨36, 290, 3, 3523308, 4100339, 32099063824, 30854991705, 0⟩, ⟨20, 211, 2, 4100340, 4712539, 11233511435, 10845476279, 0⟩, ⟨19, 250, 2, 4712540, 5436820, 29161686394, 28595924806, 0⟩, ⟨5, 268, 2, 5436821, 6000000, 0, 0, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36))))
private def pSt_g9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358340, 52899840, 18364720, 9283775140)
  | 19 => (299145, 41323415, 14484505, 6777800785)
  | 20 => (229600, 26574765, 10908730, 3593307445)
  | 36 => (503426, 81039728, 29637322, 15423401994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_27 : checkProfileCanon false 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => subst hi; exact hpT_g9_4_36.symm)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_27_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_27_20.symm | inr hi => subst hi; exact hst_g9_4_27_36.symm)
    (by decide +kernel)

private theorem hst_g9_4_28_5 : statsWU 256 79 39 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_39
private theorem hst_g9_4_28_20 : statsWU 195 74 34 = (228165, 26293505, 10838380, 3538180485) := groupStats_195_74_34
private theorem hst_g9_4_28_36 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) := groupStats_277_91_43
private theorem hst_g9_4_28_58 : statsWU 246 82 38 = (361530, 51620400, 19138210, 8702185050) := groupStats_246_82_38
private def ivs_g9_4_28 : List AQInterval := [⟨36, 292, 3, 3654379, 4255577, 5282311695, 4281888283, 0⟩, ⟨20, 214, 2, 4255578, 4937507, 7645986534, 7343127733, 0⟩, ⟨58, 257, 2, 4937508, 5558282, 46363995528, 45551228712, 0⟩, ⟨5, 268, 2, 5558283, 6000000, 0, 0, 0⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 58))))
private def pSt_g9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356700, 52478360, 18278620, 9175454780)
  | 20 => (228165, 26293505, 10838380, 3538180485)
  | 36 => (501270, 80440360, 29507060, 15256777690)
  | 58 => (361530, 51620400, 19138210, 8702185050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_28 : checkProfileCanon false 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_28_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_28_36.symm | inr hi => subst hi; exact hst_g9_4_28_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_29_5 : statsWU 255 79 39 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_39
private theorem hst_g9_4_29_20 : statsWU 194 74 34 = (226730, 26013680, 10768030, 3483614610) := groupStats_194_74_34
private theorem hst_g9_4_29_36 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) := groupStats_276_91_43
private theorem hst_g9_4_29_58 : statsWU 245 82 38 = (359775, 51188670, 19042790, 8595979470) := groupStats_245_82_38
private def ivs_g9_4_29 : List AQInterval := [⟨36, 296, 3, 3785450, 4360228, 4695517254, 3702314208, 0⟩, ⟨20, 215, 2, 4360229, 5035061, 0, 0, 0⟩, ⟨58, 259, 2, 5035062, 5735621, 41262225302, 40606062568, 0⟩, ⟨5, 269, 2, 5735622, 6000000, 0, 0, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 58))))
private def pSt_g9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (355060, 52058520, 18192520, 9067975740)
  | 20 => (226730, 26013680, 10768030, 3483614610)
  | 36 => (499114, 79843148, 29376798, 15091349966)
  | 58 => (359775, 51188670, 19042790, 8595979470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_29 : checkProfileCanon false 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_29_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_29_36.symm | inr hi => subst hi; exact hst_g9_4_29_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_30_5 : statsWU 254 79 39 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_39
private theorem hst_g9_4_30_20 : statsWU 193 74 34 = (225295, 25735290, 10697680, 3429606950) := groupStats_193_74_34
private theorem hst_g9_4_30_36 : statsWU 275 91 43 = (496958, 79248092, 29246536, 14927114510) := groupStats_275_91_43
private theorem hst_g9_4_30_58 : statsWU 244 82 38 = (358020, 50758695, 18947370, 8490635595) := groupStats_244_82_38
private def ivs_g9_4_30 : List AQInterval := [⟨36, 297, 3, 3916521, 4371908, 0, 0, 0⟩, ⟨20, 216, 2, 4371909, 5022690, 7930926332, 7643995456, 0⟩, ⟨58, 259, 2, 5022691, 5694494, 48845983916, 47858524100, 0⟩, ⟨5, 269, 2, 5694495, 6000000, 0, 0, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 58))))
private def pSt_g9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353420, 51640320, 18106420, 8961334740)
  | 20 => (225295, 25735290, 10697680, 3429606950)
  | 36 => (496958, 79248092, 29246536, 14927114510)
  | 58 => (358020, 50758695, 18947370, 8490635595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_30 : checkProfileCanon false 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_36.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_30_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_30_36.symm | inr hi => subst hi; exact hst_g9_4_30_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_31_5 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_39
private theorem hst_g9_4_31_13 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) := groupStats_186_71_32
private theorem hst_g9_4_31_20 : statsWU 192 74 34 = (223860, 25458335, 10627330, 3376154635) := groupStats_192_74_34
private def ivs_g9_4_31 : List AQInterval := [⟨13, 207, 2, 4047592, 4451284, 11528906780, 11047979995, 0⟩, ⟨20, 217, 2, 4451285, 5125337, 0, 0, 0⟩, ⟨5, 265, 2, 5125338, 5599599, 39124752115, 38418082734, 0⟩, ⟨5, 269, 2, 5599600, 6000000, 0, 0, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20)))
private def pSt_g9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 13 => (199980, 22000000, 9096824, 2825004820)
  | 20 => (223860, 25458335, 10627330, 3376154635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_31 : checkProfileCanon false 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_13.symm | inr hi => subst hi; exact hpT_g9_4_20.symm)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_31_13.symm | inr hi => subst hi; exact hst_g9_4_31_20.symm)
    (by decide +kernel)

private theorem hst_g9_4_32_5 : statsWU 252 79 39 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_39
private theorem hst_g9_4_32_19 : statsWU 235 75 34 = (291795, 39574115, 14119630, 6361452685) := groupStats_235_75_34
private theorem hst_g9_4_32_20 : statsWU 191 74 34 = (222425, 25182815, 10556980, 3323254795) := groupStats_191_74_34
private def ivs_g9_4_32 : List AQInterval := [⟨20, 214, 2, 4178663, 4773049, 15535247764, 15089433782, 0⟩, ⟨19, 249, 2, 4773050, 5342798, 19007642360, 18408495671, 0⟩, ⟨5, 269, 2, 5342799, 5973998, 24080002259, 23326763788, 0⟩, ⟨5, 269, 2, 5973999, 6000000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20)))
private def pSt_g9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 19 => (291795, 39574115, 14119630, 6361452685)
  | 20 => (222425, 25182815, 10556980, 3323254795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_32 : checkProfileCanon false 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_19.symm | inr hi => subst hi; exact hpT_g9_4_20.symm)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_32_19.symm | inr hi => subst hi; exact hst_g9_4_32_20.symm)
    (by decide +kernel)

private theorem hst_g9_4_33_5 : statsWU 251 79 39 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_39
private theorem hst_g9_4_33_20 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) := groupStats_190_74_34
private theorem hst_g9_4_33_58 : statsWU 241 82 38 = (352755, 49479300, 18661110, 8179739100) := groupStats_241_82_38
private def ivs_g9_4_33 : List AQInterval := [⟨20, 217, 2, 4309734, 5037421, 4116693277, 3817726393, 0⟩, ⟨58, 259, 2, 5037422, 5681069, 48551229292, 47516482624, 0⟩, ⟨5, 269, 2, 5681070, 6000000, 0, 0, 0⟩]
private def mask_g9_4_33 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 20 => (220990, 24908730, 10486630, 3270904560)
  | 58 => (352755, 49479300, 18661110, 8179739100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_33 : checkProfileCanon false 33 9 4 ivs_g9_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_33) (mask := mask_g9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_33_20.symm | inr hi => subst hi; exact hst_g9_4_33_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_34_5 : statsWU 250 79 39 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_39
private theorem hst_g9_4_34_20 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) := groupStats_189_74_34
private def ivs_g9_4_34 : List AQInterval := [⟨20, 220, 2, 4440805, 5198637, 0, 0, 0⟩, ⟨5, 266, 2, 5198638, 5659465, 37304270512, 36497591462, 0⟩, ⟨5, 269, 2, 5659466, 6000000, 0, 0, 0⟩]
private def mask_g9_4_34 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346860, 49983920, 17762020, 8543085540)
  | 20 => (219555, 24636080, 10416280, 3219101060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_34 : checkProfileCanon false 34 9 4 ivs_g9_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_34) (mask := mask_g9_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_20.symm)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_34_5.symm | inr hi => subst hi; exact hst_g9_4_34_20.symm)
    (by decide +kernel)

private theorem hst_g9_4_35_5 : statsWU 249 79 39 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_39
private theorem hst_g9_4_35_20 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) := groupStats_188_74_34
private theorem hst_g9_4_35_58 : statsWU 239 82 38 = (349245, 48635145, 18470270, 7976718945) := groupStats_239_82_38
private def ivs_g9_4_35 : List AQInterval := [⟨20, 221, 2, 4571876, 5177043, 0, 0, 0⟩, ⟨58, 261, 2, 5177044, 5903421, 31140191050, 30356028924, 0⟩, ⟨5, 269, 2, 5903422, 6000000, 0, 0, 0⟩]
private def mask_g9_4_35 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345220, 49573920, 17675920, 8440585540)
  | 20 => (218120, 24364865, 10345930, 3167841425)
  | 58 => (349245, 48635145, 18470270, 7976718945)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_35 : checkProfileCanon false 35 9 4 ivs_g9_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_35) (mask := mask_g9_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_35_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_35_20.symm | inr hi => subst hi; exact hst_g9_4_35_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_36_5 : statsWU 248 79 39 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_39
private theorem hst_g9_4_36_20 : statsWU 187 74 34 = (216685, 24095085, 10275580, 3117122785) := groupStats_187_74_34
private theorem hst_g9_4_36_58 : statsWU 238 82 38 = (347490, 48215700, 18374850, 7876471590) := groupStats_238_82_38
private def ivs_g9_4_36 : List AQInterval := [⟨20, 220, 2, 4702947, 5063746, 0, 0, 0⟩, ⟨58, 259, 2, 5063747, 5699564, 42272228037, 41573720703, 0⟩, ⟨5, 269, 2, 5699565, 6000000, 0, 0, 0⟩]
private def mask_g9_4_36 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (216685, 24095085, 10275580, 3117122785)
  | 58 => (347490, 48215700, 18374850, 7876471590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_36 : checkProfileCanon false 36 9 4 ivs_g9_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_36) (mask := mask_g9_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_20.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_36_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_36_20.symm | inr hi => subst hi; exact hst_g9_4_36_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_37_5 : statsWU 247 79 39 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_39
private theorem hst_g9_4_37_19 : statsWU 230 75 34 = (284445, 37861565, 13754755, 5962413835) := groupStats_230_75_34
private theorem hst_g9_4_37_58 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) := groupStats_237_82_38
private def ivs_g9_4_37 : List AQInterval := [⟨19, 249, 2, 4834018, 5209521, 26500838742, 25835165688, 0⟩, ⟨58, 261, 2, 5209522, 5920999, 23933752145, 23361048063, 0⟩, ⟨5, 269, 2, 5921000, 6000000, 0, 0, 0⟩]
private def mask_g9_4_37 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 58)))
private def pSt_g9_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 19 => (284445, 37861565, 13754755, 5962413835)
  | 58 => (345735, 47798010, 18279430, 7777061370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_37 : checkProfileCanon false 37 9 4 ivs_g9_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_37) (mask := mask_g9_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_19.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_37_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_37_19.symm | inr hi => subst hi; exact hst_g9_4_37_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_38_5 : statsWU 246 79 39 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_39
private theorem hst_g9_4_38_54 : statsWU 236 82 39 = (344960, 47517800, 18262400, 7700420200) := groupStats_236_82_39
private def ivs_g9_4_38 : List AQInterval := [⟨54, 257, 2, 4965089, 5537246, 53413675497, 52557996137, 0⟩, ⟨5, 270, 2, 5537247, 6000000, 533182847, 53768668, 0⟩]
private def mask_g9_4_38 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g9_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 54 => (344960, 47517800, 18262400, 7700420200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_38 : checkProfileCanon false 38 9 4 ivs_g9_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_38) (mask := mask_g9_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_54.symm)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_38_5.symm | inr hi => subst hi; exact hst_g9_4_38_54.symm)
    (by decide +kernel)

private theorem hst_g9_4_39_5 : statsWU 245 79 39 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_39
private theorem hst_g9_4_39_58 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) := groupStats_235_82_38
private def ivs_g9_4_39 : List AQInterval := [⟨58, 261, 2, 5096160, 5776767, 50162097284, 48782021016, 0⟩, ⟨5, 270, 2, 5776768, 6000000, 0, 0, 0⟩]
private def mask_g9_4_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (342225, 46967895, 18088590, 7580738295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_39 : checkProfileCanon false 39 9 4 ivs_g9_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_39) (mask := mask_g9_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_5.symm | inr hi => subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_39_5.symm | inr hi => subst hi; exact hst_g9_4_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_40_58 : statsWU 234 82 38 = (340470, 46555470, 17993170, 7483818420) := groupStats_234_82_38
private def ivs_g9_4_40 : List AQInterval := [⟨58, 263, 2, 5227231, 6000000, 29216073776, 28550344012, 0⟩]
private def mask_g9_4_40 (i : Nat) : Bool := (i == 58)
private def pSt_g9_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (340470, 46555470, 17993170, 7483818420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_40 : checkProfileCanon false 40 9 4 ivs_g9_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_40) (mask := mask_g9_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_58.symm)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_4_41_5 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_39
private def ivs_g9_4_41 : List AQInterval := [⟨5, 268, 2, 5358302, 5698457, 41286344369, 33921917060, 0⟩, ⟨5, 270, 2, 5698458, 6000000, 0, 0, 0⟩]
private def mask_g9_4_41 (i : Nat) : Bool := (i == 5)
private def pSt_g9_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_41 : checkProfileCanon false 41 9 4 ivs_g9_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_41) (mask := mask_g9_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_5.symm)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_41_5.symm)
    (by decide +kernel)

theorem groupLo_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 4 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
