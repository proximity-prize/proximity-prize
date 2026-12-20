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

private abbrev pB_g9_4_0 := baseRank_91_43
private abbrev pT_g9_4_0 := tailRank_91_43
private theorem hpT_g9_4_0 : buildWUTables 91 43 = (pB_g9_4_0, pT_g9_4_0) := rank_eq_91_43
private abbrev pB_g9_4_2 := baseRank_84_39
private abbrev pT_g9_4_2 := tailRank_84_39
private theorem hpT_g9_4_2 : buildWUTables 84 39 = (pB_g9_4_2, pT_g9_4_2) := rank_eq_84_39
private abbrev pB_g9_4_7 := baseRank_74_34
private abbrev pT_g9_4_7 := tailRank_74_34
private theorem hpT_g9_4_7 : buildWUTables 74 34 = (pB_g9_4_7, pT_g9_4_7) := rank_eq_74_34
private abbrev pB_g9_4_8 := baseRank_71_32
private abbrev pT_g9_4_8 := tailRank_71_32
private theorem hpT_g9_4_8 : buildWUTables 71 32 = (pB_g9_4_8, pT_g9_4_8) := rank_eq_71_32
private abbrev pB_g9_4_11 := baseRank_79_39
private abbrev pT_g9_4_11 := tailRank_79_39
private theorem hpT_g9_4_11 : buildWUTables 79 39 = (pB_g9_4_11, pT_g9_4_11) := rank_eq_79_39
private abbrev pB_g9_4_16 := baseRank_75_34
private abbrev pT_g9_4_16 := tailRank_75_34
private theorem hpT_g9_4_16 : buildWUTables 75 34 = (pB_g9_4_16, pT_g9_4_16) := rank_eq_75_34
private abbrev pB_g9_4_21 := baseRank_82_38
private abbrev pT_g9_4_21 := tailRank_82_38
private theorem hpT_g9_4_21 : buildWUTables 82 38 = (pB_g9_4_21, pT_g9_4_21) := rank_eq_82_38
private abbrev pB_g9_4_14 := baseRank_70_32
private abbrev pT_g9_4_14 := tailRank_70_32
private theorem hpT_g9_4_14 : buildWUTables 70 32 = (pB_g9_4_14, pT_g9_4_14) := rank_eq_70_32
private def pTbl_g9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 14 => (pB_g9_4_14, pT_g9_4_14)
  | 0 => (pB_g9_4_0, pT_g9_4_0)
  | 2 => (pB_g9_4_2, pT_g9_4_2)
  | 7 => (pB_g9_4_7, pT_g9_4_7)
  | 8 => (pB_g9_4_8, pT_g9_4_8)
  | 11 => (pB_g9_4_11, pT_g9_4_11)
  | 16 => (pB_g9_4_16, pT_g9_4_16)
  | 21 => (pB_g9_4_21, pT_g9_4_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_4_5_2 : statsWU 295 84 39 = (467360, 78465420, 25465520, 15758412740) := groupStats_295_84_39
private def ivs_g9_4_5 : List AQInterval := [⟨2, 246, 4, 639746, 1206748, 169863934604, 169181698441, 0⟩, ⟨2, 246, 4, 1206749, 1528457, 1425710046, 834021246, 0⟩, ⟨2, 257, 4, 1528458, 1965569, 0, 0, 0⟩, ⟨2, 252, 3, 1965570, 2445973, 150584465778, 150115497618, 0⟩, ⟨2, 254, 3, 2445974, 2730299, 0, 0, 0⟩, ⟨2, 250, 2, 2730300, 6000000, 0, 0, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467360, 78465420, 25465520, 15758412740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_5 : checkProfileCanon false 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_5_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_6_2 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) := groupStats_294_84_39
private def ivs_g9_4_6 : List AQInterval := [⟨2, 250, 4, 770817, 1541926, 106651168903, 105990391781, 0⟩, ⟨2, 251, 4, 1541927, 1735760, 0, 0, 0⟩, ⟨2, 261, 4, 1735761, 2081119, 0, 0, 0⟩, ⟨2, 256, 3, 2081120, 2573940, 189992419214, 189500076091, 0⟩, ⟨2, 256, 3, 2573941, 2768379, 0, 0, 0⟩, ⟨2, 252, 2, 2768380, 6000000, 0, 0, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465520, 77922620, 25363020, 15598286740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_6 : checkProfileCanon false 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_6_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_7_0 : statsWU 298 91 43 = (546546, 93479848, 32242562, 19013810354) := groupStats_298_91_43
private theorem hst_g9_4_7_11 : statsWU 277 79 39 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_39
private def ivs_g9_4_7 : List AQInterval := [⟨11, 244, 4, 901888, 1731031, 0, 0, 0⟩, ⟨0, 265, 4, 1731032, 2173999, 0, 0, 0⟩, ⟨0, 267, 4, 2174000, 2255165, 0, 0, 0⟩, ⟨11, 248, 3, 2255166, 2926071, 26265022573, 25871770253, 0⟩, ⟨11, 249, 3, 2926072, 3023966, 0, 0, 0⟩, ⟨11, 245, 2, 3023967, 6000000, 0, 0, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (546546, 93479848, 32242562, 19013810354)
  | 11 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_7 : checkProfileCanon false 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_7_0.symm | inr hi => subst hi; exact hst_g9_4_7_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_8_0 : statsWU 297 91 43 = (544390, 92837360, 32112300, 18822348930) := groupStats_297_91_43
private theorem hst_g9_4_8_2 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) := groupStats_292_84_39
private theorem hst_g9_4_8_11 : statsWU 276 79 39 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_39
private def ivs_g9_4_8 : List AQInterval := [⟨2, 257, 4, 1032959, 1858325, 46510377556, 45860496893, 0⟩, ⟨2, 258, 4, 1858326, 1969387, 0, 0, 0⟩, ⟨0, 270, 4, 1969388, 2358297, 0, 0, 0⟩, ⟨11, 251, 3, 2358298, 3060819, 29591004556, 29189939276, 0⟩, ⟨11, 251, 3, 3060820, 3128319, 0, 0, 0⟩, ⟨11, 247, 2, 3128320, 6000000, 0, 0, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (544390, 92837360, 32112300, 18822348930)
  | 2 => (461840, 76842540, 25158020, 15281282340)
  | 11 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_8 : checkProfileCanon false 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_8_2.symm | inr hi => subst hi; exact hst_g9_4_8_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_9_2 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) := groupStats_291_84_39
private theorem hst_g9_4_9_11 : statsWU 275 79 39 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_39
private def ivs_g9_4_9 : List AQInterval := [⟨2, 260, 4, 1164030, 1993693, 15831986238, 15189358368, 0⟩, ⟨2, 261, 4, 1993694, 2048205, 0, 0, 0⟩, ⟨11, 244, 3, 2048206, 2534487, 71274992608, 70860909698, 0⟩, ⟨11, 243, 3, 2534488, 2596311, 21095052788, 20714822068, 0⟩, ⟨11, 255, 3, 2596312, 3329616, 0, 0, 0⟩, ⟨11, 248, 2, 3329617, 6000000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460000, 76305260, 25055520, 15124396580)
  | 11 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_9 : checkProfileCanon false 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_9_2.symm | inr hi => subst hi; exact hst_g9_4_9_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_10_2 : statsWU 290 84 39 = (458160, 75769820, 24953020, 14968583540) := groupStats_290_84_39
private theorem hst_g9_4_10_11 : statsWU 274 79 39 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_39
private def ivs_g9_4_10 : List AQInterval := [⟨2, 264, 4, 1295101, 2106741, 0, 0, 0⟩, ⟨2, 265, 4, 2106742, 2124364, 0, 0, 0⟩, ⟨11, 244, 3, 2124365, 2628827, 38319028600, 37925776280, 0⟩, ⟨11, 245, 3, 2628828, 2715395, 23119040680, 22733601320, 0⟩, ⟨11, 257, 3, 2715396, 3413762, 0, 0, 0⟩, ⟨11, 250, 2, 3413763, 6000000, 0, 0, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458160, 75769820, 24953020, 14968583540)
  | 11 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_10 : checkProfileCanon false 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_10_2.symm | inr hi => subst hi; exact hst_g9_4_10_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_11_0 : statsWU 294 91 43 = (537922, 90922832, 31721514, 18255644330) := groupStats_294_91_43
private theorem hst_g9_4_11_2 : statsWU 289 84 39 = (456320, 75236220, 24850520, 14813839540) := groupStats_289_84_39
private theorem hst_g9_4_11_11 : statsWU 273 79 39 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_39
private def ivs_g9_4_11 : List AQInterval := [⟨2, 266, 4, 1426172, 2112178, 0, 0, 0⟩, ⟨11, 243, 3, 2112179, 2549507, 37271034636, 36880386636, 0⟩, ⟨11, 245, 3, 2549508, 2702592, 6979058850, 6604036770, 0⟩, ⟨11, 257, 3, 2702593, 3402626, 0, 0, 0⟩, ⟨0, 265, 2, 3402627, 4923566, 418706286284, 418291595170, 0⟩, ⟨0, 262, 2, 4923567, 6000000, 0, 0, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537922, 90922832, 31721514, 18255644330)
  | 2 => (456320, 75236220, 24850520, 14813839540)
  | 11 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_11 : checkProfileCanon false 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_11_2.symm | inr hi => subst hi; exact hst_g9_4_11_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_12_0 : statsWU 293 91 43 = (535766, 90288968, 31591252, 18069288314) := groupStats_293_91_43
private theorem hst_g9_4_12_11 : statsWU 272 79 39 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_39
private def ivs_g9_4_12 : List AQInterval := [⟨0, 267, 4, 1557243, 1877345, 109860503182, 109093836632, 0⟩, ⟨0, 270, 4, 1877346, 2310270, 0, 0, 0⟩, ⟨11, 247, 3, 2310271, 2805945, 25199028600, 24808380600, 0⟩, ⟨11, 247, 3, 2805946, 2826420, 8981046731, 8600816011, 0⟩, ⟨11, 259, 3, 2826421, 3480837, 0, 0, 0⟩, ⟨0, 264, 2, 3480838, 4743700, 414082291307, 413670167989, 0⟩, ⟨0, 264, 2, 4743701, 6000000, 0, 0, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535766, 90288968, 31591252, 18069288314)
  | 11 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_12 : checkProfileCanon false 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_12_0.symm | inr hi => subst hi; exact hst_g9_4_12_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_13_0 : statsWU 292 91 43 = (533610, 89657260, 31460990, 17884197870) := groupStats_292_91_43
private theorem hst_g9_4_13_2 : statsWU 287 84 39 = (452640, 74174540, 24645520, 14507543940) := groupStats_287_84_39
private theorem hst_g9_4_13_11 : statsWU 271 79 39 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_39
private def ivs_g9_4_13 : List AQInterval := [⟨0, 271, 4, 1688314, 2091919, 75364503182, 74602116292, 0⟩, ⟨0, 274, 4, 2091920, 2427863, 0, 0, 0⟩, ⟨11, 250, 3, 2427864, 2991036, 12079028600, 11690984920, 0⟩, ⟨11, 251, 3, 2991037, 3064796, 0, 0, 0⟩, ⟨2, 273, 3, 3064797, 3706868, 0, 0, 0⟩, ⟨0, 268, 2, 3706869, 5048919, 402565481276, 402150804454, 0⟩, ⟨0, 266, 2, 5048920, 6000000, 0, 0, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533610, 89657260, 31460990, 17884197870)
  | 2 => (452640, 74174540, 24645520, 14507543940)
  | 11 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_13 : checkProfileCanon false 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_13_2.symm | inr hi => subst hi; exact hst_g9_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_14_0 : statsWU 291 91 43 = (531454, 89027708, 31330728, 17700368686) := groupStats_291_91_43
private theorem hst_g9_4_14_2 : statsWU 286 84 39 = (450800, 73646460, 24543020, 14355984980) := groupStats_286_84_39
private theorem hst_g9_4_14_11 : statsWU 270 79 39 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_39
private def ivs_g9_4_14 : List AQInterval := [⟨0, 277, 4, 1819385, 2476686, 0, 0, 0⟩, ⟨11, 252, 3, 2476687, 3082096, 14231016556, 13837764236, 0⟩, ⟨11, 253, 3, 3082097, 3165314, 0, 0, 0⟩, ⟨2, 277, 3, 3165315, 3893862, 0, 0, 0⟩, ⟨0, 270, 2, 3893863, 5210126, 381867881276, 381455772250, 0⟩, ⟨0, 268, 2, 5210127, 6000000, 0, 0, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531454, 89027708, 31330728, 17700368686)
  | 2 => (450800, 73646460, 24543020, 14355984980)
  | 11 => (379660, 58528320, 19484020, 10769992340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_14 : checkProfileCanon false 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_14_2.symm | inr hi => subst hi; exact hst_g9_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_15_0 : statsWU 290 91 43 = (529298, 88400312, 31200466, 17517796450) := groupStats_290_91_43
private theorem hst_g9_4_15_2 : statsWU 285 84 39 = (448960, 73120220, 24440520, 14205480340) := groupStats_285_84_39
private theorem hst_g9_4_15_11 : statsWU 269 79 39 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_39
private def ivs_g9_4_15 : List AQInterval := [⟨0, 277, 4, 1950456, 2445150, 0, 0, 0⟩, ⟨11, 250, 3, 2445151, 2961694, 12079028600, 11690984920, 0⟩, ⟨11, 252, 3, 2961695, 3094399, 0, 0, 0⟩, ⟨2, 275, 3, 3094400, 3786656, 0, 0, 0⟩, ⟨11, 249, 2, 3786657, 4646888, 102977350389, 102699013689, 0⟩, ⟨11, 249, 2, 4646889, 5247912, 0, 0, 0⟩, ⟨11, 256, 2, 5247913, 6000000, 0, 0, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529298, 88400312, 31200466, 17517796450)
  | 2 => (448960, 73120220, 24440520, 14205480340)
  | 11 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_15 : checkProfileCanon false 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_15_2.symm | inr hi => subst hi; exact hst_g9_4_15_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_16_0 : statsWU 289 91 43 = (527142, 87775072, 31070204, 17336476850) := groupStats_289_91_43
private theorem hst_g9_4_16_2 : statsWU 284 84 39 = (447120, 72595820, 24338020, 14056026340) := groupStats_284_84_39
private theorem hst_g9_4_16_11 : statsWU 268 79 39 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_39
private def ivs_g9_4_16 : List AQInterval := [⟨0, 276, 4, 2081527, 2398204, 222132716, 0, 0⟩, ⟨11, 252, 3, 2398205, 2923118, 47000980720, 46586996663, 0⟩, ⟨11, 252, 3, 2923119, 3079445, 0, 0, 0⟩, ⟨2, 273, 3, 3079446, 3673113, 0, 0, 0⟩, ⟨0, 290, 3, 3673114, 4454966, 0, 0, 0⟩, ⟨0, 267, 2, 4454967, 6000000, 0, 0, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527142, 87775072, 31070204, 17336476850)
  | 2 => (447120, 72595820, 24338020, 14056026340)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_16 : checkProfileCanon false 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_16_2.symm | inr hi => subst hi; exact hst_g9_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_17_0 : statsWU 288 91 43 = (524986, 87151988, 30939942, 17156405574) := groupStats_288_91_43
private theorem hst_g9_4_17_11 : statsWU 267 79 39 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_39
private def ivs_g9_4_17 : List AQInterval := [⟨11, 250, 3, 2212598, 2721503, 60822974801, 60403897234, 0⟩, ⟨11, 250, 3, 2721504, 2937176, 0, 0, 0⟩, ⟨11, 259, 3, 2937177, 3416320, 0, 0, 0⟩, ⟨0, 284, 3, 3416321, 4116681, 31352255892, 30814755210, 0⟩, ⟨0, 284, 3, 4116682, 4154446, 0, 0, 0⟩, ⟨11, 256, 2, 4154447, 5228375, 88771338366, 88491048426, 0⟩, ⟨11, 256, 2, 5228376, 5784091, 0, 0, 0⟩, ⟨11, 259, 2, 5784092, 6000000, 0, 0, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524986, 87151988, 30939942, 17156405574)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_17 : checkProfileCanon false 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_17_0.symm | inr hi => subst hi; exact hst_g9_4_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_18_0 : statsWU 287 91 43 = (522830, 86531060, 30809680, 16977578310) := groupStats_287_91_43
private theorem hst_g9_4_18_2 : statsWU 282 84 39 = (443440, 71552540, 24133020, 13760255540) := groupStats_282_84_39
private theorem hst_g9_4_18_11 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_39
private def ivs_g9_4_18 : List AQInterval := [⟨11, 255, 3, 2343669, 2969966, 49814963018, 49393392688, 0⟩, ⟨11, 254, 3, 2969967, 3161754, 17022573, 0, 0⟩, ⟨2, 274, 3, 3161755, 3701383, 0, 0, 0⟩, ⟨0, 290, 3, 3701384, 4434929, 0, 0, 0⟩, ⟨0, 274, 2, 4434930, 5698664, 251202311535, 250818426033, 0⟩, ⟨0, 274, 2, 5698665, 6000000, 0, 0, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522830, 86531060, 30809680, 16977578310)
  | 2 => (443440, 71552540, 24133020, 13760255540)
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_18 : checkProfileCanon false 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_18_2.symm | inr hi => subst hi; exact hst_g9_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_19_0 : statsWU 286 91 43 = (520674, 85912288, 30679418, 16799990746) := groupStats_286_91_43
private theorem hst_g9_4_19_2 : statsWU 281 84 39 = (441600, 71033660, 24030520, 13613931380) := groupStats_281_84_39
private theorem hst_g9_4_19_11 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_39
private def ivs_g9_4_19 : List AQInterval := [⟨11, 255, 3, 2474740, 3145859, 17352998575, 16951988081, 0⟩, ⟨11, 257, 3, 3145860, 3296003, 0, 0, 0⟩, ⟨2, 279, 3, 3296004, 3928860, 0, 0, 0⟩, ⟨0, 294, 3, 3928861, 4594523, 0, 0, 0⟩, ⟨0, 277, 2, 4594524, 5941521, 234959106459, 234575220957, 0⟩, ⟨0, 276, 2, 5941522, 6000000, 0, 0, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520674, 85912288, 30679418, 16799990746)
  | 2 => (441600, 71033660, 24030520, 13613931380)
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_19 : checkProfileCanon false 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_19_2.symm | inr hi => subst hi; exact hst_g9_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_20_0 : statsWU 285 91 43 = (518518, 85295672, 30549156, 16623638570) := groupStats_285_91_43
private theorem hst_g9_4_20_11 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_39
private def ivs_g9_4_20 : List AQInterval := [⟨11, 257, 3, 2605811, 3273190, 3161004556, 2765185631, 0⟩, ⟨11, 260, 3, 3273191, 3411881, 0, 0, 0⟩, ⟨0, 282, 3, 3411882, 4009340, 0, 0, 0⟩, ⟨0, 296, 3, 4009341, 4660865, 0, 0, 0⟩, ⟨0, 277, 2, 4660866, 5874639, 234955906459, 234572021354, 0⟩, ⟨0, 277, 2, 5874640, 6000000, 0, 0, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518518, 85295672, 30549156, 16623638570)
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_20 : checkProfileCanon false 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_20_0.symm | inr hi => subst hi; exact hst_g9_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_21_0 : statsWU 284 91 43 = (516362, 84681212, 30418894, 16448517470) := groupStats_284_91_43
private theorem hst_g9_4_21_11 : statsWU 263 79 39 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_39
private def ivs_g9_4_21 : List AQInterval := [⟨11, 263, 3, 2736882, 3450274, 9398968900, 8987756300, 0⟩, ⟨11, 263, 3, 3450275, 3504586, 0, 0, 0⟩, ⟨0, 285, 3, 3504587, 4163615, 0, 0, 0⟩, ⟨0, 298, 3, 4163616, 4719295, 0, 0, 0⟩, ⟨11, 262, 2, 4719296, 5789546, 45747346374, 45478775874, 0⟩, ⟨11, 263, 2, 5789547, 6000000, 0, 0, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516362, 84681212, 30418894, 16448517470)
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_21 : checkProfileCanon false 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_21_0.symm | inr hi => subst hi; exact hst_g9_4_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_22_0 : statsWU 283 91 43 = (514206, 84068908, 30288632, 16274623134) := groupStats_283_91_43
private theorem hst_g9_4_22_11 : statsWU 262 79 39 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_39
private def ivs_g9_4_22 : List AQInterval := [⟨11, 265, 3, 2867953, 3534773, 0, 0, 0⟩, ⟨0, 285, 3, 3534774, 4151582, 0, 0, 0⟩, ⟨0, 287, 3, 4151583, 4253327, 0, 0, 0⟩, ⟨0, 300, 3, 4253328, 4762409, 0, 0, 0⟩, ⟨11, 263, 2, 4762410, 5827783, 47571342366, 47300818626, 0⟩, ⟨11, 263, 2, 5827784, 6000000, 0, 0, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514206, 84068908, 30288632, 16274623134)
  | 11 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_22 : checkProfileCanon false 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_22_0.symm | inr hi => subst hi; exact hst_g9_4_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_23_0 : statsWU 282 91 43 = (512050, 83458760, 30158370, 16101951250) := groupStats_282_91_43
private theorem hst_g9_4_23_2 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) := groupStats_277_84_39
private theorem hst_g9_4_23_11 : statsWU 261 79 39 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_39
private def ivs_g9_4_23 : List AQInterval := [⟨2, 275, 3, 2999024, 3654303, 19778032453, 19312062437, 0⟩, ⟨2, 278, 3, 3654304, 3829328, 0, 0, 0⟩, ⟨0, 292, 3, 3829329, 4465504, 0, 0, 0⟩, ⟨11, 255, 2, 4465505, 5059291, 60033358437, 59766741177, 0⟩, ⟨11, 255, 2, 5059292, 5132233, 33295374588, 33040476768, 0⟩, ⟨11, 263, 2, 5132234, 6000000, 0, 0, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512050, 83458760, 30158370, 16101951250)
  | 2 => (434240, 68976540, 23620520, 13038957140)
  | 11 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_23 : checkProfileCanon false 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_23_2.symm | inr hi => subst hi; exact hst_g9_4_23_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_24_0 : statsWU 281 91 43 = (509894, 82850768, 30028108, 15930497506) := groupStats_281_91_43
private theorem hst_g9_4_24_2 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) := groupStats_276_84_39
private theorem hst_g9_4_24_11 : statsWU 260 79 39 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_39
private def ivs_g9_4_24 : List AQInterval := [⟨2, 277, 3, 3130095, 3767546, 0, 0, 0⟩, ⟨2, 280, 3, 3767547, 3902219, 0, 0, 0⟩, ⟨0, 293, 3, 3902220, 4493437, 0, 0, 0⟩, ⟨11, 256, 2, 4493438, 5129850, 61819354410, 61550783910, 0⟩, ⟨11, 257, 2, 5129851, 5356112, 10119382680, 9872297820, 0⟩, ⟨11, 264, 2, 5356113, 6000000, 0, 0, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509894, 82850768, 30028108, 15930497506)
  | 2 => (432400, 68466860, 23518020, 12897775780)
  | 11 => (363260, 54174120, 18623020, 9613816940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_24 : checkProfileCanon false 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_24_2.symm | inr hi => subst hi; exact hst_g9_4_24_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_25_0 : statsWU 280 91 43 = (507738, 82244932, 29897846, 15760257590) := groupStats_280_91_43
private theorem hst_g9_4_25_2 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) := groupStats_275_84_39
private theorem hst_g9_4_25_11 : statsWU 259 79 39 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_39
private def ivs_g9_4_25 : List AQInterval := [⟨2, 283, 3, 3261166, 3971901, 6424399478, 5946995068, 0⟩, ⟨0, 295, 3, 3971902, 4556023, 0, 0, 0⟩, ⟨11, 258, 2, 4556024, 5173901, 78923338366, 78645003254, 0⟩, ⟨11, 258, 2, 5173902, 5459109, 11865378633, 11616340533, 0⟩, ⟨11, 264, 2, 5459110, 6000000, 0, 0, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507738, 82244932, 29897846, 15760257590)
  | 2 => (430560, 67959020, 23415520, 12757611940)
  | 11 => (361620, 53747720, 18536920, 9502952940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_25 : checkProfileCanon false 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_2.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_25_2.symm | inr hi => subst hi; exact hst_g9_4_25_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_26_0 : statsWU 279 91 43 = (505582, 81641252, 29767584, 15591227190) := groupStats_279_91_43
private theorem hst_g9_4_26_11 : statsWU 258 79 39 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_39
private def ivs_g9_4_26 : List AQInterval := [⟨0, 286, 3, 3392237, 4096193, 34437040740, 33893142006, 0⟩, ⟨0, 288, 3, 4096194, 4249753, 0, 0, 0⟩, ⟨0, 299, 3, 4249754, 4665827, 0, 0, 0⟩, ⟨11, 260, 2, 4665828, 5483246, 55587346374, 55316822634, 0⟩, ⟨11, 260, 2, 5483247, 5664212, 0, 0, 0⟩, ⟨11, 264, 2, 5664213, 6000000, 9057362469, 8802464649, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505582, 81641252, 29767584, 15591227190)
  | 11 => (359980, 53322960, 18450820, 9392940100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_26 : checkProfileCanon false 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_26_0.symm | inr hi => subst hi; exact hst_g9_4_26_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_27_0 : statsWU 278 91 43 = (503426, 81039728, 29637322, 15423401994) := groupStats_278_91_43
private theorem hst_g9_4_27_11 : statsWU 257 79 39 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_39
private def ivs_g9_4_27 : List AQInterval := [⟨0, 289, 3, 3523308, 4272171, 6840240740, 6299765734, 0⟩, ⟨0, 291, 3, 4272172, 4368464, 0, 0, 0⟩, ⟨0, 300, 3, 4368465, 4658704, 0, 0, 0⟩, ⟨11, 259, 2, 4658705, 5391070, 53777350389, 53508779889, 0⟩, ⟨11, 260, 2, 5391071, 5644872, 2025378633, 1778293773, 0⟩, ⟨11, 264, 2, 5644873, 6000000, 9057362469, 8802464649, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503426, 81039728, 29637322, 15423401994)
  | 11 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_27 : checkProfileCanon false 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_27_0.symm | inr hi => subst hi; exact hst_g9_4_27_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_28_0 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) := groupStats_277_91_43
private theorem hst_g9_4_28_11 : statsWU 256 79 39 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_39
private def ivs_g9_4_28 : List AQInterval := [⟨0, 293, 3, 3654379, 4432114, 0, 0, 0⟩, ⟨0, 294, 3, 4432115, 4469343, 0, 0, 0⟩, ⟨0, 300, 3, 4469344, 4626299, 0, 0, 0⟩, ⟨11, 258, 2, 4626300, 5097307, 78861338366, 78583015561, 0⟩, ⟨11, 259, 2, 5097308, 5504736, 13615374588, 13364383248, 0⟩, ⟨11, 264, 2, 5504737, 6000000, 0, 0, 0⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501270, 80440360, 29507060, 15256777690)
  | 11 => (356700, 52478360, 18278620, 9175454780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_28 : checkProfileCanon false 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_28_0.symm | inr hi => subst hi; exact hst_g9_4_28_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_29_0 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) := groupStats_276_91_43
private theorem hst_g9_4_29_11 : statsWU 255 79 39 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_39
private theorem hst_g9_4_29_14 : statsWU 245 70 32 = (271557, 37878126, 12307075, 6320343744) := groupStats_245_70_32
private def ivs_g9_4_29 : List AQInterval := [⟨0, 297, 3, 3785450, 4540966, 0, 0, 0⟩, ⟨14, 249, 2, 4540967, 5265431, 15909895320, 15707563476, 0⟩, ⟨11, 264, 2, 5265432, 6000000, 0, 0, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 14))))
private def pSt_g9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499114, 79843148, 29376798, 15091349966)
  | 11 => (355060, 52058520, 18192520, 9067975740)
  | 14 => (271557, 37878126, 12307075, 6320343744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_29 : checkProfileCanon false 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_4_11.symm | inr hi => subst hi; exact hpT_g9_4_14.symm)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_29_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_4_29_11.symm | inr hi => subst hi; exact hst_g9_4_29_14.symm)
    (by decide +kernel)

private theorem hst_g9_4_30_8 : statsWU 187 71 32 = (201300, 22246840, 9158820, 2871163900) := groupStats_187_71_32
private theorem hst_g9_4_30_11 : statsWU 254 79 39 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_39
private def ivs_g9_4_30 : List AQInterval := [⟨8, 206, 2, 3916521, 4522444, 30441191049, 30275060841, 0⟩, ⟨8, 206, 2, 4522445, 4817505, 0, 0, 0⟩, ⟨11, 260, 2, 4817506, 5479886, 42139354410, 41874690390, 0⟩, ⟨11, 260, 2, 5479887, 5566613, 15369370545, 15116425965, 0⟩, ⟨11, 265, 2, 5566614, 6000000, 10833358437, 10576507377, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (201300, 22246840, 9158820, 2871163900)
  | 11 => (353420, 51640320, 18106420, 8961334740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_30 : checkProfileCanon false 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_8.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_30_8.symm | inr hi => subst hi; exact hst_g9_4_30_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_31_8 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) := groupStats_186_71_32
private theorem hst_g9_4_31_11 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_39
private def ivs_g9_4_31 : List AQInterval := [⟨8, 208, 2, 4047592, 4908642, 0, 0, 0⟩, ⟨8, 209, 2, 4908643, 4969853, 0, 0, 0⟩, ⟨11, 264, 2, 4969854, 5829013, 35899346374, 35632730702, 0⟩, ⟨11, 264, 2, 5829014, 5968823, 0, 0, 0⟩, ⟨11, 265, 2, 5968824, 6000000, 0, 0, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199980, 22000000, 9096824, 2825004820)
  | 11 => (351780, 51223760, 18020320, 8855528500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_31 : checkProfileCanon false 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_8.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_31_8.symm | inr hi => subst hi; exact hst_g9_4_31_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_32_7 : statsWU 191 74 34 = (222425, 25182815, 10556980, 3323254795) := groupStats_191_74_34
private theorem hst_g9_4_32_11 : statsWU 252 79 39 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_39
private def ivs_g9_4_32 : List AQInterval := [⟨7, 213, 2, 4178663, 5101031, 0, 0, 0⟩, ⟨7, 216, 2, 5101032, 5301741, 0, 0, 0⟩, ⟨11, 265, 2, 5301742, 6000000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (222425, 25182815, 10556980, 3323254795)
  | 11 => (350140, 50808840, 17934220, 8750553740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_32 : checkProfileCanon false 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_32_7.symm | inr hi => subst hi; exact hst_g9_4_32_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_33_7 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) := groupStats_190_74_34
private theorem hst_g9_4_33_11 : statsWU 251 79 39 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_39
private def ivs_g9_4_33 : List AQInterval := [⟨7, 218, 2, 4309734, 5381037, 0, 0, 0⟩, ⟨7, 219, 2, 5381038, 5436804, 0, 0, 0⟩, ⟨11, 265, 2, 5436805, 6000000, 0, 0, 0⟩]
private def mask_g9_4_33 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (220990, 24908730, 10486630, 3270904560)
  | 11 => (348500, 50395560, 17848120, 8646407180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_33 : checkProfileCanon false 33 9 4 ivs_g9_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_33) (mask := mask_g9_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_33_7.symm | inr hi => subst hi; exact hst_g9_4_33_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_34_7 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) := groupStats_189_74_34
private theorem hst_g9_4_34_11 : statsWU 250 79 39 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_39
private def ivs_g9_4_34 : List AQInterval := [⟨7, 221, 2, 4440805, 5476099, 0, 0, 0⟩, ⟨11, 265, 2, 5476100, 6000000, 0, 0, 0⟩]
private def mask_g9_4_34 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219555, 24636080, 10416280, 3219101060)
  | 11 => (346860, 49983920, 17762020, 8543085540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_34 : checkProfileCanon false 34 9 4 ivs_g9_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_34) (mask := mask_g9_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_34_7.symm | inr hi => subst hi; exact hst_g9_4_34_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_35_7 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) := groupStats_188_74_34
private theorem hst_g9_4_35_11 : statsWU 249 79 39 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_39
private def ivs_g9_4_35 : List AQInterval := [⟨7, 222, 2, 4571876, 5424753, 0, 0, 0⟩, ⟨11, 266, 2, 5424754, 6000000, 0, 0, 0⟩]
private def mask_g9_4_35 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218120, 24364865, 10345930, 3167841425)
  | 11 => (345220, 49573920, 17675920, 8440585540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_35 : checkProfileCanon false 35 9 4 ivs_g9_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_35) (mask := mask_g9_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_4_7.symm | inr hi => subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_4_35_7.symm | inr hi => subst hi; exact hst_g9_4_35_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_36_16 : statsWU 231 75 34 = (285915, 38201135, 13827730, 6040854505) := groupStats_231_75_34
private def ivs_g9_4_36 : List AQInterval := [⟨16, 249, 2, 4702947, 5431022, 56649033938, 56417279233, 0⟩, ⟨16, 249, 2, 5431023, 5706285, 0, 0, 0⟩, ⟨16, 253, 2, 5706286, 6000000, 0, 0, 0⟩]
private def mask_g9_4_36 (i : Nat) : Bool := (i == 16)
private def pSt_g9_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285915, 38201135, 13827730, 6040854505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_36 : checkProfileCanon false 36 9 4 ivs_g9_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_36) (mask := mask_g9_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_16.symm)
    (by intro i hi; unfold mask_g9_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_36_16.symm)
    (by decide +kernel)

private theorem hst_g9_4_37_21 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) := groupStats_237_82_38
private def ivs_g9_4_37 : List AQInterval := [⟨21, 255, 2, 4834018, 5278108, 69711325852, 69429851264, 0⟩, ⟨21, 256, 2, 5278109, 5697399, 1493363766, 1240482309, 0⟩, ⟨21, 260, 2, 5697400, 6000000, 9297346810, 9036184727, 0⟩]
private def mask_g9_4_37 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345735, 47798010, 18279430, 7777061370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_37 : checkProfileCanon false 37 9 4 ivs_g9_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_37) (mask := mask_g9_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_37_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_38_21 : statsWU 236 82 38 = (343980, 47382075, 18184010, 7678484775) := groupStats_236_82_38
private def ivs_g9_4_38 : List AQInterval := [⟨21, 257, 2, 4965089, 5688590, 31669342595, 31402066315, 0⟩, ⟨21, 260, 2, 5688591, 6000000, 9141346810, 8880215693, 0⟩]
private def mask_g9_4_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343980, 47382075, 18184010, 7678484775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_38 : checkProfileCanon false 38 9 4 ivs_g9_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_38) (mask := mask_g9_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_21.symm)
    (by intro i hi; unfold mask_g9_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_4_39_11 : statsWU 245 79 39 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_39
private def ivs_g9_4_39 : List AQInterval := [⟨11, 263, 2, 5096160, 5486790, 46843342366, 46572963134, 0⟩, ⟨11, 264, 2, 5486791, 5787573, 0, 0, 0⟩, ⟨11, 267, 2, 5787574, 6000000, 953358437, 698468557, 0⟩]
private def mask_g9_4_39 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338660, 47950320, 17331520, 8038736340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_39 : checkProfileCanon false 39 9 4 ivs_g9_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_39) (mask := mask_g9_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_39_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_40_11 : statsWU 244 79 39 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_39
private def ivs_g9_4_40 : List AQInterval := [⟨11, 267, 2, 5227231, 5838946, 40307334374, 40035079714, 0⟩, ⟨11, 267, 2, 5838947, 6000000, 923358437, 668474512, 0⟩]
private def mask_g9_4_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_40 : checkProfileCanon false 40 9 4 ivs_g9_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_40) (mask := mask_g9_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_4_41_11 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_39
private def ivs_g9_4_41 : List AQInterval := [⟨11, 268, 2, 5358302, 6000000, 15787346374, 15524722934, 0⟩]
private def mask_g9_4_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_41 : checkProfileCanon false 41 9 4 ivs_g9_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_41) (mask := mask_g9_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_11.symm)
    (by intro i hi; unfold mask_g9_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_41_11.symm)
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
