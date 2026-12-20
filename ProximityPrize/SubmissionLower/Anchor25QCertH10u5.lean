import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g10_5_0 := baseRank_90_42
private abbrev pT_g10_5_0 := tailRank_90_42
private theorem hpT_g10_5_0 : buildWUTables 90 42 = (pB_g10_5_0, pT_g10_5_0) := rank_eq_90_42
private abbrev pB_g10_5_2 := baseRank_83_38
private abbrev pT_g10_5_2 := tailRank_83_38
private theorem hpT_g10_5_2 : buildWUTables 83 38 = (pB_g10_5_2, pT_g10_5_2) := rank_eq_83_38
private abbrev pB_g10_5_11 := baseRank_78_38
private abbrev pT_g10_5_11 := tailRank_78_38
private theorem hpT_g10_5_11 : buildWUTables 78 38 = (pB_g10_5_11, pT_g10_5_11) := rank_eq_78_38
private abbrev pB_g10_5_14 := baseRank_69_31
private abbrev pT_g10_5_14 := tailRank_69_31
private theorem hpT_g10_5_14 : buildWUTables 69 31 = (pB_g10_5_14, pT_g10_5_14) := rank_eq_69_31
private abbrev pB_g10_5_16 := baseRank_74_33
private abbrev pT_g10_5_16 := tailRank_74_33
private theorem hpT_g10_5_16 : buildWUTables 74 33 = (pB_g10_5_16, pT_g10_5_16) := rank_eq_74_33
private abbrev pB_g10_5_20 := baseRank_64_29
private abbrev pT_g10_5_20 := tailRank_64_29
private theorem hpT_g10_5_20 : buildWUTables 64 29 = (pB_g10_5_20, pT_g10_5_20) := rank_eq_64_29
private abbrev pB_g10_5_22 := baseRank_64_31
private abbrev pT_g10_5_22 := tailRank_64_31
private theorem hpT_g10_5_22 : buildWUTables 64 31 = (pB_g10_5_22, pT_g10_5_22) := rank_eq_64_31
private def pTbl_g10_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_5_0, pT_g10_5_0)
  | 2 => (pB_g10_5_2, pT_g10_5_2)
  | 11 => (pB_g10_5_11, pT_g10_5_11)
  | 14 => (pB_g10_5_14, pT_g10_5_14)
  | 16 => (pB_g10_5_16, pT_g10_5_16)
  | 20 => (pB_g10_5_20, pT_g10_5_20)
  | 22 => (pB_g10_5_22, pT_g10_5_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_5_5_2 : statsWU 295 83 38 = (456573, 76546691, 24564774, 15366740519) := groupStats_295_83_38
private def ivs_g10_5_5 : List AQInterval := [⟨2, 252, 4, 631902, 2004272, 0, 0, 0⟩, ⟨2, 236, 2, 2004273, 4512384, 318502769749, 317982383712, 0⟩, ⟨2, 247, 2, 4512385, 6560000, 0, 0, 0⟩]
private def mask_g10_5_5 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456573, 76546691, 24564774, 15366740519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_5 : checkProfileCanon true 5 10 5 ivs_g10_5_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_5) (mask := mask_g10_5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_5_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_6_2 : statsWU 294 83 38 = (454779, 76017461, 24466117, 15210617669) := groupStats_294_83_38
private def ivs_g10_5_6 : List AQInterval := [⟨2, 248, 4, 762973, 1823513, 0, 0, 0⟩, ⟨2, 252, 3, 1823514, 3581634, 67694240166, 66813178128, 0⟩, ⟨2, 244, 2, 3581635, 6560000, 0, 0, 0⟩]
private def mask_g10_5_6 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454779, 76017461, 24466117, 15210617669)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_6 : checkProfileCanon true 6 10 5 ivs_g10_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_6) (mask := mask_g10_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_6_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_7_2 : statsWU 293 83 38 = (452985, 75490025, 24367460, 15055551485) := groupStats_293_83_38
private def ivs_g10_5_7 : List AQInterval := [⟨2, 246, 4, 894044, 1552282, 0, 0, 0⟩, ⟨2, 244, 3, 1552283, 2959835, 126229136729, 124775773794, 0⟩, ⟨2, 246, 2, 2959836, 6560000, 0, 0, 0⟩]
private def mask_g10_5_7 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (452985, 75490025, 24367460, 15055551485)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_7 : checkProfileCanon true 7 10 5 ivs_g10_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_7) (mask := mask_g10_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_7_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_8_0 : statsWU 297 90 42 = (533071, 90782202, 31086076, 18397738254) := groupStats_297_90_42
private def ivs_g10_5_8 : List AQInterval := [⟨0, 261, 4, 1025115, 2374331, 15077126507, 14005336793, 0⟩, ⟨0, 239, 2, 2374332, 4390262, 376787640014, 376029999654, 0⟩, ⟨0, 250, 2, 4390263, 6560000, 0, 0, 0⟩]
private def mask_g10_5_8 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533071, 90782202, 31086076, 18397738254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_8 : checkProfileCanon true 8 10 5 ivs_g10_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_8) (mask := mask_g10_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_8_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_9_0 : statsWU 296 90 42 = (530964, 90156423, 30960258, 18211881891) := groupStats_296_90_42
private def ivs_g10_5_9 : List AQInterval := [⟨0, 265, 4, 1156186, 2408451, 0, 0, 0⟩, ⟨0, 265, 3, 2408452, 4199476, 55887530013, 54901926084, 0⟩, ⟨0, 249, 2, 4199477, 6560000, 0, 0, 0⟩]
private def mask_g10_5_9 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530964, 90156423, 30960258, 18211881891)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_9 : checkProfileCanon true 9 10 5 ivs_g10_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_9) (mask := mask_g10_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_9_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_10_0 : statsWU 295 90 42 = (528857, 89532751, 30834440, 18027274979) := groupStats_295_90_42
private def ivs_g10_5_10 : List AQInterval := [⟨0, 259, 4, 1287257, 1987724, 0, 0, 0⟩, ⟨0, 251, 3, 1987725, 3132481, 168519926606, 166468268871, 0⟩, ⟨0, 250, 2, 3132482, 6560000, 0, 0, 0⟩]
private def mask_g10_5_10 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528857, 89532751, 30834440, 18027274979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_10 : checkProfileCanon true 10 10 5 ivs_g10_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_10) (mask := mask_g10_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_10_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_11_11 : statsWU 273 78 38 = (375765, 58406140, 19046170, 10857471170) := groupStats_273_78_38
private def ivs_g10_5_11 : List AQInterval := [⟨11, 239, 3, 1418328, 2954658, 60770127828, 59488374389, 0⟩, ⟨11, 238, 2, 2954659, 5761311, 82952609460, 82526335715, 0⟩, ⟨11, 250, 2, 5761312, 6560000, 0, 0, 0⟩]
private def mask_g10_5_11 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375765, 58406140, 19046170, 10857471170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_11 : checkProfileCanon true 11 10 5 ivs_g10_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_11) (mask := mask_g10_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_11_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_12_11 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) := groupStats_272_78_38
private def ivs_g10_5_12 : List AQInterval := [⟨11, 242, 3, 1549399, 3183446, 43051041026, 42041026217, 0⟩, ⟨11, 206, 1, 3183447, 6560000, 239788508016, 239618261490, 0⟩]
private def mask_g10_5_12 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374166, 57969613, 18963308, 10738299299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_12 : checkProfileCanon true 12 10 5 ivs_g10_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_12) (mask := mask_g10_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_13_11 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) := groupStats_271_78_38
private def ivs_g10_5_13 : List AQInterval := [⟨11, 245, 3, 1680470, 3362926, 29633018945, 28806935416, 0⟩, ⟨11, 206, 1, 3362927, 6560000, 226936202815, 226780910803, 0⟩]
private def mask_g10_5_13 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372567, 57534685, 18880446, 10619998883)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_13 : checkProfileCanon true 13 10 5 ivs_g10_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_13) (mask := mask_g10_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_14_2 : statsWU 286 83 38 = (440427, 71848205, 23676861, 13999373453) := groupStats_286_83_38
private def ivs_g10_5_14 : List AQInterval := [⟨2, 256, 3, 1811541, 3178438, 127036554471, 125346971464, 0⟩, ⟨2, 249, 2, 3178439, 5507820, 196018065982, 195441934794, 0⟩, ⟨2, 258, 2, 5507821, 6560000, 0, 0, 0⟩]
private def mask_g10_5_14 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440427, 71848205, 23676861, 13999373453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_14 : checkProfileCanon true 14 10 5 ivs_g10_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_14) (mask := mask_g10_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_14_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_15_2 : statsWU 285 83 38 = (438633, 71335121, 23578204, 13852631429) := groupStats_285_83_38
private def ivs_g10_5_15 : List AQInterval := [⟨2, 259, 3, 1942612, 3455900, 87324499562, 86050570477, 0⟩, ⟨2, 254, 2, 3455901, 6050144, 150729995271, 150201521409, 0⟩, ⟨2, 264, 2, 6050145, 6560000, 0, 0, 0⟩]
private def mask_g10_5_15 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438633, 71335121, 23578204, 13852631429)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_15 : checkProfileCanon true 15 10 5 ivs_g10_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_15) (mask := mask_g10_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_15_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_16_2 : statsWU 284 83 38 = (436839, 70823831, 23479547, 13706913779) := groupStats_284_83_38
private def ivs_g10_5_16 : List AQInterval := [⟨2, 262, 3, 2073683, 3658811, 59224678889, 58134338076, 0⟩, ⟨2, 258, 2, 3658812, 6357266, 140848977246, 140310771919, 0⟩, ⟨2, 268, 2, 6357267, 6560000, 0, 0, 0⟩]
private def mask_g10_5_16 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436839, 70823831, 23479547, 13706913779)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_16 : checkProfileCanon true 16 10 5 ivs_g10_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_16) (mask := mask_g10_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_16_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_17_2 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) := groupStats_283_83_38
private def ivs_g10_5_17 : List AQInterval := [⟨2, 265, 3, 2204754, 3820111, 38339821562, 37381750581, 0⟩, ⟨2, 260, 2, 3820112, 6560000, 115750726168, 115217455803, 0⟩]
private def mask_g10_5_17 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435045, 70314335, 23380890, 13562216915)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_17 : checkProfileCanon true 17 10 5 ivs_g10_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_17) (mask := mask_g10_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_17_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_18_2 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) := groupStats_282_83_38
private def ivs_g10_5_18 : List AQInterval := [⟨2, 268, 3, 2335825, 3962121, 20612707078, 19803660550, 0⟩, ⟨2, 257, 2, 3962122, 6560000, 24525640551, 24102558448, 0⟩]
private def mask_g10_5_18 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433251, 69806633, 23282233, 13418537249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_18 : checkProfileCanon true 18 10 5 ivs_g10_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_18) (mask := mask_g10_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_18_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_19_2 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) := groupStats_281_83_38
private def ivs_g10_5_19 : List AQInterval := [⟨2, 271, 3, 2466896, 4088425, 4887255006, 4193230578, 0⟩, ⟨2, 257, 2, 4088426, 6560000, 0, 0, 0⟩]
private def mask_g10_5_19 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431457, 69300725, 23183576, 13275871193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_19 : checkProfileCanon true 19 10 5 ivs_g10_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_19) (mask := mask_g10_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_19_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_20_2 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) := groupStats_280_83_38
private def ivs_g10_5_20 : List AQInterval := [⟨2, 275, 3, 2597967, 4151281, 2346775443, 1663982995, 0⟩, ⟨2, 258, 2, 4151282, 6560000, 0, 0, 0⟩]
private def mask_g10_5_20 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429663, 68796611, 23084919, 13134215159)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_20 : checkProfileCanon true 20 10 5 ivs_g10_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_20) (mask := mask_g10_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_20_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_21_2 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) := groupStats_279_83_38
private def ivs_g10_5_21 : List AQInterval := [⟨2, 275, 3, 2729038, 4012652, 0, 0, 0⟩, ⟨2, 261, 2, 4012653, 6474869, 113999248812, 113361282609, 0⟩, ⟨2, 269, 2, 6474870, 6560000, 0, 0, 0⟩]
private def mask_g10_5_21 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427869, 68294291, 22986262, 12993565559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_21 : checkProfileCanon true 21 10 5 ivs_g10_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_21) (mask := mask_g10_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_21_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_22_0 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) := groupStats_283_90_42
private def ivs_g10_5_22 : List AQInterval := [⟨0, 280, 3, 2860109, 4381395, 39979062933, 38656369069, 0⟩, ⟨0, 260, 2, 4381396, 6560000, 0, 0, 0⟩]
private def mask_g10_5_22 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503573, 82213033, 29324624, 15907915317)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_22 : checkProfileCanon true 22 10 5 ivs_g10_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_22) (mask := mask_g10_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_22_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_23_0 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) := groupStats_282_90_42
private def ivs_g10_5_23 : List AQInterval := [⟨0, 282, 3, 2991180, 4538379, 6659345082, 5846003541, 0⟩, ⟨0, 261, 2, 4538380, 6560000, 0, 0, 0⟩]
private def mask_g10_5_23 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501466, 81616752, 29198806, 15739167794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_23 : checkProfileCanon true 23 10 5 ivs_g10_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_23) (mask := mask_g10_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_23_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_24_0 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) := groupStats_281_90_42
private def ivs_g10_5_24 : List AQInterval := [⟨0, 286, 3, 3122251, 4631093, 0, 0, 0⟩, ⟨0, 261, 2, 4631094, 6560000, 0, 0, 0⟩]
private def mask_g10_5_24 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499359, 81022578, 29072988, 15571610726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_24 : checkProfileCanon true 24 10 5 ivs_g10_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_24) (mask := mask_g10_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_24_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_25_0 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) := groupStats_280_90_42
private def ivs_g10_5_25 : List AQInterval := [⟨0, 287, 3, 3253322, 4500014, 0, 0, 0⟩, ⟨0, 262, 2, 4500015, 6560000, 0, 0, 0⟩]
private def mask_g10_5_25 (i : Nat) : Bool := (i == 0)
private def pSt_g10_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497252, 80430511, 28947170, 15405239899)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_25 : checkProfileCanon true 25 10 5 ivs_g10_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_25) (mask := mask_g10_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_0.symm)
    (by intro i hi; unfold mask_g10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_25_0.symm)
    (by decide +kernel)

private theorem hst_g10_5_26_0 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) := groupStats_279_90_42
private theorem hst_g10_5_26_11 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) := groupStats_258_78_38
private def ivs_g10_5_26 : List AQInterval := [⟨0, 283, 3, 3384393, 3953631, 0, 0, 0⟩, ⟨11, 246, 2, 3953632, 5876576, 52919921428, 52306954906, 0⟩, ⟨11, 251, 2, 5876577, 6560000, 0, 0, 0⟩]
private def mask_g10_5_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495145, 79840551, 28821352, 15240051099)
  | 11 => (351780, 52026130, 17803240, 9159940790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_26 : checkProfileCanon true 26 10 5 ivs_g10_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_26) (mask := mask_g10_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_0.symm | inr hi => subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_26_0.symm | inr hi => subst hi; exact hst_g10_5_26_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_27_20 : statsWU 228 64 29 = (212760, 27560070, 8810365, 4277489850) := groupStats_228_64_29
private def ivs_g10_5_27 : List AQInterval := [⟨20, 228, 2, 3515464, 5990214, 15610860328, 15301785121, 0⟩, ⟨20, 234, 2, 5990215, 6560000, 0, 0, 0⟩]
private def mask_g10_5_27 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212760, 27560070, 8810365, 4277489850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_27 : checkProfileCanon true 27 10 5 ivs_g10_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_27) (mask := mask_g10_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_27_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_28_20 : statsWU 227 64 29 = (211680, 27313830, 8764640, 4221347130) := groupStats_227_64_29
private def ivs_g10_5_28 : List AQInterval := [⟨20, 229, 2, 3646535, 6110477, 4250626947, 4000722408, 0⟩, ⟨20, 237, 2, 6110478, 6560000, 0, 0, 0⟩]
private def mask_g10_5_28 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211680, 27313830, 8764640, 4221347130)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_28 : checkProfileCanon true 28 10 5 ivs_g10_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_28) (mask := mask_g10_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_29_20 : statsWU 226 64 29 = (210600, 27068670, 8718915, 4165695810) := groupStats_226_64_29
private def ivs_g10_5_29 : List AQInterval := [⟨20, 231, 2, 3777606, 6138628, 0, 0, 0⟩, ⟨20, 198, 1, 6138629, 6560000, 0, 0, 0⟩]
private def mask_g10_5_29 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (210600, 27068670, 8718915, 4165695810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_29 : checkProfileCanon true 29 10 5 ivs_g10_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_29) (mask := mask_g10_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_30_20 : statsWU 225 64 29 = (209520, 26824590, 8673190, 4110533730) := groupStats_225_64_29
private def ivs_g10_5_30 : List AQInterval := [⟨20, 233, 2, 3908677, 5904044, 0, 0, 0⟩, ⟨20, 196, 1, 5904045, 6560000, 0, 0, 0⟩]
private def mask_g10_5_30 (i : Nat) : Bool := (i == 20)
private def pSt_g10_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (209520, 26824590, 8673190, 4110533730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_30 : checkProfileCanon true 30 10 5 ivs_g10_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_30) (mask := mask_g10_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_20.symm)
    (by intro i hi; unfold mask_g10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_5_31_14 : statsWU 243 69 31 = (261456, 36144784, 11665296, 5980703456) := groupStats_243_69_31
private theorem hst_g10_5_31_22 : statsWU 228 64 31 = (214336, 27764944, 8908656, 4309220656) := groupStats_228_64_31
private def ivs_g10_5_31 : List AQInterval := [⟨22, 234, 2, 4039748, 4293589, 0, 0, 0⟩, ⟨14, 242, 2, 4293590, 6560000, 0, 0, 0⟩]
private def mask_g10_5_31 (i : Nat) : Bool := (i == 14) || ((i == 22))
private def pSt_g10_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261456, 36144784, 11665296, 5980703456)
  | 22 => (214336, 27764944, 8908656, 4309220656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_31 : checkProfileCanon true 31 10 5 ivs_g10_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_31) (mask := mask_g10_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_5_14.symm | inr hi => subst hi; exact hpT_g10_5_22.symm)
    (by intro i hi; unfold mask_g10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_5_31_14.symm | inr hi => subst hi; exact hst_g10_5_31_22.symm)
    (by decide +kernel)

private theorem hst_g10_5_32_16 : statsWU 235 74 33 = (284172, 38473771, 13553505, 6181138579) := groupStats_235_74_33
private def ivs_g10_5_32 : List AQInterval := [⟨16, 240, 2, 4170819, 6560000, 36780868674, 36150756133, 0⟩]
private def mask_g10_5_32 (i : Nat) : Bool := (i == 16)
private def pSt_g10_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (284172, 38473771, 13553505, 6181138579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_32 : checkProfileCanon true 32 10 5 ivs_g10_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_32) (mask := mask_g10_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_32_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_33_16 : statsWU 234 74 33 = (282744, 38138191, 13483652, 6102277279) := groupStats_234_74_33
private def ivs_g10_5_33 : List AQInterval := [⟨16, 239, 2, 4301890, 6560000, 22702341349, 22277382815, 0⟩]
private def mask_g10_5_33 (i : Nat) : Bool := (i == 16)
private def pSt_g10_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (282744, 38138191, 13483652, 6102277279)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_33 : checkProfileCanon true 33 10 5 ivs_g10_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_33) (mask := mask_g10_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_16.symm)
    (by intro i hi; unfold mask_g10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_5_34_14 : statsWU 240 69 31 = (257712, 35238736, 11494464, 5761437344) := groupStats_240_69_31
private def ivs_g10_5_34 : List AQInterval := [⟨14, 249, 2, 4432961, 6515005, 11615413506, 10907358222, 0⟩, ⟨14, 250, 2, 6515006, 6560000, 0, 0, 0⟩]
private def mask_g10_5_34 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257712, 35238736, 11494464, 5761437344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_34 : checkProfileCanon true 34 10 5 ivs_g10_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_34) (mask := mask_g10_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_34_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_35_14 : statsWU 239 69 31 = (256464, 34939216, 11437520, 5689552544) := groupStats_239_69_31
private def ivs_g10_5_35 : List AQInterval := [⟨14, 251, 2, 4564032, 6548427, 4524603434, 4214874479, 0⟩, ⟨14, 251, 2, 6548428, 6560000, 0, 0, 0⟩]
private def mask_g10_5_35 (i : Nat) : Bool := (i == 14)
private def pSt_g10_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256464, 34939216, 11437520, 5689552544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_35 : checkProfileCanon true 35 10 5 ivs_g10_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_35) (mask := mask_g10_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_14.symm)
    (by intro i hi; unfold mask_g10_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_35_14.symm)
    (by decide +kernel)

private theorem hst_g10_5_36_11 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) := groupStats_248_78_38
private def ivs_g10_5_36 : List AQInterval := [⟨11, 261, 2, 4695103, 6506142, 36331586733, 35445731424, 0⟩, ⟨11, 258, 2, 6506143, 6560000, 0, 0, 0⟩]
private def mask_g10_5_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335790, 47972665, 16974620, 8132255495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_36 : checkProfileCanon true 36 10 5 ivs_g10_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_36) (mask := mask_g10_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_37_11 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) := groupStats_247_78_38
private def ivs_g10_5_37 : List AQInterval := [⟨11, 259, 2, 4826174, 6560000, 11135069099, 10748192214, 0⟩]
private def mask_g10_5_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 47576113, 16891758, 8033910599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_37 : checkProfileCanon true 37 10 5 ivs_g10_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_37) (mask := mask_g10_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_38_11 : statsWU 246 78 38 = (332592, 47181160, 16808896, 7936357208) := groupStats_246_78_38
private def ivs_g10_5_38 : List AQInterval := [⟨11, 259, 2, 4957245, 6560000, 0, 0, 0⟩]
private def mask_g10_5_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332592, 47181160, 16808896, 7936357208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_38 : checkProfileCanon true 38 10 5 ivs_g10_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_38) (mask := mask_g10_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_11.symm)
    (by intro i hi; unfold mask_g10_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_5_39_2 : statsWU 261 83 38 = (395577, 59559305, 21210436, 10629882653) := groupStats_261_83_38
private def ivs_g10_5_39 : List AQInterval := [⟨2, 272, 2, 5088316, 6560000, 66022028059, 64836459203, 0⟩]
private def mask_g10_5_39 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395577, 59559305, 21210436, 10629882653)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_39 : checkProfileCanon true 39 10 5 ivs_g10_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_39) (mask := mask_g10_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_39_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_40_2 : statsWU 260 83 38 = (393783, 59091071, 21111779, 10507673579) := groupStats_260_83_38
private def ivs_g10_5_40 : List AQInterval := [⟨2, 271, 2, 5219387, 6560000, 38446705433, 37690401946, 0⟩]
private def mask_g10_5_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393783, 59091071, 21111779, 10507673579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_40 : checkProfileCanon true 40 10 5 ivs_g10_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_40) (mask := mask_g10_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_41_2 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) := groupStats_259_83_38
private def ivs_g10_5_41 : List AQInterval := [⟨2, 271, 2, 5350458, 6560000, 19796276830, 19257747512, 0⟩]
private def mask_g10_5_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391989, 58624631, 21013122, 10386399179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_41 : checkProfileCanon true 41 10 5 ivs_g10_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_41) (mask := mask_g10_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_41_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_42_2 : statsWU 258 83 38 = (390195, 58159985, 20914465, 10266055865) := groupStats_258_83_38
private def ivs_g10_5_42 : List AQInterval := [⟨2, 271, 2, 5481529, 6560000, 6958954626, 6556791190, 0⟩]
private def mask_g10_5_42 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390195, 58159985, 20914465, 10266055865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_42 : checkProfileCanon true 42 10 5 ivs_g10_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_42) (mask := mask_g10_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_42_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_43_2 : statsWU 257 83 38 = (388401, 57697133, 20815808, 10146640049) := groupStats_257_83_38
private def ivs_g10_5_43 : List AQInterval := [⟨2, 272, 2, 5612600, 6560000, 0, 0, 0⟩]
private def mask_g10_5_43 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388401, 57697133, 20815808, 10146640049)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_43 : checkProfileCanon true 43 10 5 ivs_g10_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_43) (mask := mask_g10_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_43_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_44_2 : statsWU 256 83 38 = (386607, 57236075, 20717151, 10028148143) := groupStats_256_83_38
private def ivs_g10_5_44 : List AQInterval := [⟨2, 273, 2, 5743671, 6560000, 0, 0, 0⟩]
private def mask_g10_5_44 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386607, 57236075, 20717151, 10028148143)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_44 : checkProfileCanon true 44 10 5 ivs_g10_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_44) (mask := mask_g10_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_44_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_45_2 : statsWU 255 83 38 = (384813, 56776811, 20618494, 9910576559) := groupStats_255_83_38
private def ivs_g10_5_45 : List AQInterval := [⟨2, 274, 2, 5874742, 6560000, 0, 0, 0⟩]
private def mask_g10_5_45 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384813, 56776811, 20618494, 9910576559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_45 : checkProfileCanon true 45 10 5 ivs_g10_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_45) (mask := mask_g10_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_45_2.symm)
    (by decide +kernel)

private theorem hst_g10_5_46_2 : statsWU 254 83 38 = (383019, 56319341, 20519837, 9793921709) := groupStats_254_83_38
private def ivs_g10_5_46 : List AQInterval := [⟨2, 276, 2, 6005813, 6560000, 0, 0, 0⟩]
private def mask_g10_5_46 (i : Nat) : Bool := (i == 2)
private def pSt_g10_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383019, 56319341, 20519837, 9793921709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_5_46 : checkProfileCanon true 46 10 5 ivs_g10_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_5) (ySt := yStLit) (pSt := pSt_g10_5_46) (mask := mask_g10_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_5_2.symm)
    (by intro i hi; unfold mask_g10_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_5_46_2.symm)
    (by decide +kernel)

theorem groupHi_10_5_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g10_5_5, hpr_g10_5_5⟩
  | 6 => exact ⟨ivs_g10_5_6, hpr_g10_5_6⟩
  | 7 => exact ⟨ivs_g10_5_7, hpr_g10_5_7⟩
  | 8 => exact ⟨ivs_g10_5_8, hpr_g10_5_8⟩
  | 9 => exact ⟨ivs_g10_5_9, hpr_g10_5_9⟩
  | 10 => exact ⟨ivs_g10_5_10, hpr_g10_5_10⟩
  | 11 => exact ⟨ivs_g10_5_11, hpr_g10_5_11⟩
  | 12 => exact ⟨ivs_g10_5_12, hpr_g10_5_12⟩
  | 13 => exact ⟨ivs_g10_5_13, hpr_g10_5_13⟩
  | 14 => exact ⟨ivs_g10_5_14, hpr_g10_5_14⟩
  | 15 => exact ⟨ivs_g10_5_15, hpr_g10_5_15⟩
  | 16 => exact ⟨ivs_g10_5_16, hpr_g10_5_16⟩
  | 17 => exact ⟨ivs_g10_5_17, hpr_g10_5_17⟩
  | 18 => exact ⟨ivs_g10_5_18, hpr_g10_5_18⟩
  | 19 => exact ⟨ivs_g10_5_19, hpr_g10_5_19⟩
  | 20 => exact ⟨ivs_g10_5_20, hpr_g10_5_20⟩
  | 21 => exact ⟨ivs_g10_5_21, hpr_g10_5_21⟩
  | 22 => exact ⟨ivs_g10_5_22, hpr_g10_5_22⟩
  | 23 => exact ⟨ivs_g10_5_23, hpr_g10_5_23⟩
  | 24 => exact ⟨ivs_g10_5_24, hpr_g10_5_24⟩
  | 25 => exact ⟨ivs_g10_5_25, hpr_g10_5_25⟩
  | 26 => exact ⟨ivs_g10_5_26, hpr_g10_5_26⟩
  | 27 => exact ⟨ivs_g10_5_27, hpr_g10_5_27⟩
  | 28 => exact ⟨ivs_g10_5_28, hpr_g10_5_28⟩
  | 29 => exact ⟨ivs_g10_5_29, hpr_g10_5_29⟩
  | 30 => exact ⟨ivs_g10_5_30, hpr_g10_5_30⟩
  | 31 => exact ⟨ivs_g10_5_31, hpr_g10_5_31⟩
  | 32 => exact ⟨ivs_g10_5_32, hpr_g10_5_32⟩
  | 33 => exact ⟨ivs_g10_5_33, hpr_g10_5_33⟩
  | 34 => exact ⟨ivs_g10_5_34, hpr_g10_5_34⟩
  | 35 => exact ⟨ivs_g10_5_35, hpr_g10_5_35⟩
  | 36 => exact ⟨ivs_g10_5_36, hpr_g10_5_36⟩
  | 37 => exact ⟨ivs_g10_5_37, hpr_g10_5_37⟩
  | 38 => exact ⟨ivs_g10_5_38, hpr_g10_5_38⟩
  | 39 => exact ⟨ivs_g10_5_39, hpr_g10_5_39⟩
  | 40 => exact ⟨ivs_g10_5_40, hpr_g10_5_40⟩
  | 41 => exact ⟨ivs_g10_5_41, hpr_g10_5_41⟩
  | 42 => exact ⟨ivs_g10_5_42, hpr_g10_5_42⟩
  | 43 => exact ⟨ivs_g10_5_43, hpr_g10_5_43⟩
  | 44 => exact ⟨ivs_g10_5_44, hpr_g10_5_44⟩
  | 45 => exact ⟨ivs_g10_5_45, hpr_g10_5_45⟩
  | 46 => exact ⟨ivs_g10_5_46, hpr_g10_5_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
