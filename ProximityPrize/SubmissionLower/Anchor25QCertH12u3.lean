import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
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

private abbrev pB_g12_3_0 := baseRank_59_29
private abbrev pT_g12_3_0 := tailRank_59_29
private theorem hpT_g12_3_0 : buildWUTables 59 29 = (pB_g12_3_0, pT_g12_3_0) := rank_eq_59_29
private abbrev pB_g12_3_5 := baseRank_76_40
private abbrev pT_g12_3_5 := tailRank_76_40
private theorem hpT_g12_3_5 : buildWUTables 76 40 = (pB_g12_3_5, pT_g12_3_5) := rank_eq_76_40
private abbrev pB_g12_3_14 := baseRank_67_33
private abbrev pT_g12_3_14 := tailRank_67_33
private theorem hpT_g12_3_14 : buildWUTables 67 33 = (pB_g12_3_14, pT_g12_3_14) := rank_eq_67_33
private abbrev pB_g12_3_36 := baseRank_88_44
private abbrev pT_g12_3_36 := tailRank_88_44
private theorem hpT_g12_3_36 : buildWUTables 88 44 = (pB_g12_3_36, pT_g12_3_36) := rank_eq_88_44
private abbrev pB_g12_3_51 := baseRank_81_40
private abbrev pT_g12_3_51 := tailRank_81_40
private theorem hpT_g12_3_51 : buildWUTables 81 40 = (pB_g12_3_51, pT_g12_3_51) := rank_eq_81_40
private abbrev pB_g12_3_55 := baseRank_59_28
private abbrev pT_g12_3_55 := tailRank_59_28
private theorem hpT_g12_3_55 : buildWUTables 59 28 = (pB_g12_3_55, pT_g12_3_55) := rank_eq_59_28
private def pTbl_g12_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_3_0, pT_g12_3_0)
  | 5 => (pB_g12_3_5, pT_g12_3_5)
  | 14 => (pB_g12_3_14, pT_g12_3_14)
  | 36 => (pB_g12_3_36, pT_g12_3_36)
  | 51 => (pB_g12_3_51, pT_g12_3_51)
  | 55 => (pB_g12_3_55, pT_g12_3_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_3_9_51 : statsWU 291 81 40 = (433083, 71536472, 22820231, 14161106932) := groupStats_291_81_40
private def ivs_g12_3_9 : List AQInterval := [⟨51, 253, 3, 1148766, 3062471, 10591706828, 9746351717, 0⟩, ⟨51, 218, 1, 3062472, 6950000, 303773591314, 303531521700, 0⟩]
private def mask_g12_3_9 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433083, 71536472, 22820231, 14161106932)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_9 : checkProfileCanon true 9 12 3 ivs_g12_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_9) (mask := mask_g12_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_9_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_10_51 : statsWU 290 81 40 = (431361, 71035370, 22727530, 14015286250) := groupStats_290_81_40
private def ivs_g12_3_10 : List AQInterval := [⟨51, 256, 3, 1279837, 3172427, 1170898868, 333808848, 0⟩, ⟨51, 219, 1, 3172428, 6950000, 311041923128, 310782678133, 0⟩]
private def mask_g12_3_10 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431361, 71035370, 22727530, 14015286250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_10 : checkProfileCanon true 10 12 3 ivs_g12_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_10) (mask := mask_g12_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_10_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_11_51 : statsWU 289 81 40 = (429639, 70535990, 22634829, 13870466050) := groupStats_289_81_40
private def ivs_g12_3_11 : List AQInterval := [⟨51, 260, 3, 1410908, 3218939, 0, 0, 0⟩, ⟨51, 224, 1, 3218940, 6950000, 344989419251, 344470651935, 0⟩]
private def mask_g12_3_11 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429639, 70535990, 22634829, 13870466050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_11 : checkProfileCanon true 11 12 3 ivs_g12_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_11) (mask := mask_g12_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_11_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_12_51 : statsWU 288 81 40 = (427917, 70038332, 22542128, 13726642888) := groupStats_288_81_40
private def ivs_g12_3_12 : List AQInterval := [⟨51, 260, 3, 1541979, 3096518, 0, 0, 0⟩, ⟨51, 253, 2, 3096519, 5669355, 88386024544, 87684911527, 0⟩, ⟨51, 264, 2, 5669356, 6950000, 0, 0, 0⟩]
private def mask_g12_3_12 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (427917, 70038332, 22542128, 13726642888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_12 : checkProfileCanon true 12 12 3 ivs_g12_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_12) (mask := mask_g12_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_12_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_13_51 : statsWU 287 81 40 = (426195, 69542396, 22449427, 13583813320) := groupStats_287_81_40
private def ivs_g12_3_13 : List AQInterval := [⟨51, 256, 3, 1673050, 2871886, 0, 0, 0⟩, ⟨51, 246, 2, 2871887, 4938834, 109023363067, 107895583131, 0⟩, ⟨51, 265, 2, 4938835, 6950000, 0, 0, 0⟩]
private def mask_g12_3_13 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (426195, 69542396, 22449427, 13583813320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_13 : checkProfileCanon true 13 12 3 ivs_g12_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_13) (mask := mask_g12_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_13_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_14_36 : statsWU 291 88 44 = (502200, 83776950, 28697460, 16634034450) := groupStats_291_88_44
private def ivs_g12_3_14 : List AQInterval := [⟨36, 265, 3, 1804121, 3394855, 24547669416, 23392865630, 0⟩, ⟨36, 258, 2, 3394856, 5907499, 106725013016, 105938940409, 0⟩, ⟨36, 267, 2, 5907500, 6950000, 0, 0, 0⟩]
private def mask_g12_3_14 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502200, 83776950, 28697460, 16634034450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_14 : checkProfileCanon true 14 12 3 ivs_g12_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_14) (mask := mask_g12_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_14_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_15_36 : statsWU 290 88 44 = (500175, 83187675, 28578990, 16462555425) := groupStats_290_88_44
private def ivs_g12_3_15 : List AQInterval := [⟨36, 267, 3, 1935192, 3529324, 4095060301, 3106128798, 0⟩, ⟨36, 260, 2, 3529325, 6078352, 94755793194, 93874521609, 0⟩, ⟨36, 268, 2, 6078353, 6950000, 0, 0, 0⟩]
private def mask_g12_3_15 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500175, 83187675, 28578990, 16462555425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_15 : checkProfileCanon true 15 12 3 ivs_g12_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_15) (mask := mask_g12_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_15_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_16_36 : statsWU 289 88 44 = (498150, 82600425, 28460520, 16292252925) := groupStats_289_88_44
private def ivs_g12_3_16 : List AQInterval := [⟨36, 271, 3, 2066263, 3571221, 0, 0, 0⟩, ⟨36, 260, 2, 3571222, 6046798, 92576121474, 91748217648, 0⟩, ⟨36, 268, 2, 6046799, 6950000, 0, 0, 0⟩]
private def mask_g12_3_16 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498150, 82600425, 28460520, 16292252925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_16 : checkProfileCanon true 16 12 3 ivs_g12_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_16) (mask := mask_g12_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_16_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_17_5 : statsWU 267 76 40 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_40
private theorem hst_g12_3_17_36 : statsWU 288 88 44 = (496125, 82015200, 28342050, 16123122900) := groupStats_288_88_44
private def ivs_g12_3_17 : List AQInterval := [⟨36, 266, 3, 2197334, 3155486, 0, 0, 0⟩, ⟨5, 243, 2, 3155487, 5533277, 41781831674, 41115039093, 0⟩, ⟨5, 261, 2, 5533278, 6950000, 0, 0, 0⟩]
private def mask_g12_3_17 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (349830, 53156415, 17282590, 9663422535)
  | 36 => (496125, 82015200, 28342050, 16123122900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_17 : checkProfileCanon true 17 12 3 ivs_g12_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_17) (mask := mask_g12_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_3_5.symm | inr hi => subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_3_17_5.symm | inr hi => subst hi; exact hst_g12_3_17_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_18_14 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) := groupStats_256_67_33
private def ivs_g12_3_18 : List AQInterval := [⟨14, 229, 2, 2328405, 4993241, 53570636393, 52607708189, 0⟩, ⟨14, 249, 2, 4993242, 6950000, 0, 0, 0⟩]
private def mask_g12_3_18 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265965, 38380475, 11599525, 6671970025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_18 : checkProfileCanon true 18 12 3 ivs_g12_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_18) (mask := mask_g12_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_18_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_19_14 : statsWU 255 67 33 = (264775, 38075835, 11546570, 6593982185) := groupStats_255_67_33
private def ivs_g12_3_19 : List AQInterval := [⟨14, 231, 2, 2459476, 5272913, 39952350126, 39204518058, 0⟩, ⟨14, 250, 2, 5272914, 6950000, 0, 0, 0⟩]
private def mask_g12_3_19 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264775, 38075835, 11546570, 6593982185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_19 : checkProfileCanon true 19 12 3 ivs_g12_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_19) (mask := mask_g12_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_19_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_20_14 : statsWU 254 67 33 = (263585, 37772385, 11493615, 6516602435) := groupStats_254_67_33
private def ivs_g12_3_20 : List AQInterval := [⟨14, 233, 2, 2590547, 5464195, 30457081806, 29940932120, 0⟩, ⟨14, 252, 2, 5464196, 6950000, 0, 0, 0⟩]
private def mask_g12_3_20 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263585, 37772385, 11493615, 6516602435)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_20 : checkProfileCanon true 20 12 3 ivs_g12_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_20) (mask := mask_g12_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_20_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_21_14 : statsWU 253 67 33 = (262395, 37470125, 11440660, 6439828395) := groupStats_253_67_33
private def ivs_g12_3_21 : List AQInterval := [⟨14, 235, 2, 2721618, 5624073, 22506557001, 22004388861, 0⟩, ⟨14, 254, 2, 5624074, 6950000, 0, 0, 0⟩]
private def mask_g12_3_21 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262395, 37470125, 11440660, 6439828395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_21 : checkProfileCanon true 21 12 3 ivs_g12_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_21) (mask := mask_g12_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_22_14 : statsWU 252 67 33 = (261205, 37169055, 11387705, 6363657685) := groupStats_252_67_33
private def ivs_g12_3_22 : List AQInterval := [⟨14, 237, 2, 2852689, 5755851, 15886992239, 15397831010, 0⟩, ⟨14, 258, 2, 5755852, 6950000, 0, 0, 0⟩]
private def mask_g12_3_22 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261205, 37169055, 11387705, 6363657685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_22 : checkProfileCanon true 22 12 3 ivs_g12_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_22) (mask := mask_g12_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_23_14 : statsWU 251 67 33 = (260015, 36869175, 11334750, 6288087925) := groupStats_251_67_33
private def ivs_g12_3_23 : List AQInterval := [⟨14, 239, 2, 2983760, 5870108, 9998189709, 9573405535, 0⟩, ⟨14, 210, 1, 5870109, 6950000, 0, 0, 0⟩]
private def mask_g12_3_23 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260015, 36869175, 11334750, 6288087925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_23 : checkProfileCanon true 23 12 3 ivs_g12_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_23) (mask := mask_g12_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_24_14 : statsWU 250 67 33 = (258825, 36570485, 11281795, 6213116735) := groupStats_250_67_33
private def ivs_g12_3_24 : List AQInterval := [⟨14, 240, 2, 3114831, 5970276, 1545932648, 1173313910, 0⟩, ⟨14, 211, 1, 5970277, 6950000, 0, 0, 0⟩]
private def mask_g12_3_24 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258825, 36570485, 11281795, 6213116735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_24 : checkProfileCanon true 24 12 3 ivs_g12_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_24) (mask := mask_g12_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_25_14 : statsWU 249 67 33 = (257635, 36272985, 11228840, 6138741735) := groupStats_249_67_33
private def ivs_g12_3_25 : List AQInterval := [⟨14, 243, 2, 3245902, 6036361, 0, 0, 0⟩, ⟨14, 211, 1, 6036362, 6950000, 0, 0, 0⟩]
private def mask_g12_3_25 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257635, 36272985, 11228840, 6138741735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_25 : checkProfileCanon true 25 12 3 ivs_g12_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_25) (mask := mask_g12_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_25_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_26_14 : statsWU 248 67 33 = (256445, 35976675, 11175885, 6064960545) := groupStats_248_67_33
private def ivs_g12_3_26 : List AQInterval := [⟨14, 245, 2, 3376973, 5963902, 0, 0, 0⟩, ⟨14, 211, 1, 5963903, 6950000, 0, 0, 0⟩]
private def mask_g12_3_26 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256445, 35976675, 11175885, 6064960545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_26 : checkProfileCanon true 26 12 3 ivs_g12_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_26) (mask := mask_g12_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_26_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_27_14 : statsWU 247 67 33 = (255255, 35681555, 11122930, 5991770785) := groupStats_247_67_33
private def ivs_g12_3_27 : List AQInterval := [⟨14, 243, 2, 3508044, 5548421, 0, 0, 0⟩, ⟨14, 208, 1, 5548422, 6950000, 6735814585, 6616949242, 0⟩]
private def mask_g12_3_27 (i : Nat) : Bool := (i == 14)
private def pSt_g12_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255255, 35681555, 11122930, 5991770785)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_27 : checkProfileCanon true 27 12 3 ivs_g12_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_27) (mask := mask_g12_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_14.symm)
    (by intro i hi; unfold mask_g12_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_27_14.symm)
    (by decide +kernel)

private theorem hst_g12_3_28_5 : statsWU 256 76 40 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_40
private def ivs_g12_3_28 : List AQInterval := [⟨5, 252, 2, 3639115, 5526796, 33537059091, 32864200829, 0⟩, ⟨5, 217, 1, 5526797, 6950000, 136726809526, 136479853041, 0⟩]
private def mask_g12_3_28 (i : Nat) : Bool := (i == 5)
private def pSt_g12_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_28 : checkProfileCanon true 28 12 3 ivs_g12_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_28) (mask := mask_g12_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_5.symm)
    (by intro i hi; unfold mask_g12_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_28_5.symm)
    (by decide +kernel)

private theorem hst_g12_3_29_5 : statsWU 255 76 40 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_40
private def ivs_g12_3_29 : List AQInterval := [⟨5, 254, 2, 3770186, 5714730, 21601652321, 21033921614, 0⟩, ⟨5, 217, 1, 5714731, 6950000, 119552850538, 119322739006, 0⟩]
private def mask_g12_3_29 (i : Nat) : Bool := (i == 5)
private def pSt_g12_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_29 : checkProfileCanon true 29 12 3 ivs_g12_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_29) (mask := mask_g12_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_5.symm)
    (by intro i hi; unfold mask_g12_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_29_5.symm)
    (by decide +kernel)

private theorem hst_g12_3_30_5 : statsWU 254 76 40 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_40
private def ivs_g12_3_30 : List AQInterval := [⟨5, 256, 2, 3901257, 5876151, 11361184244, 10874137774, 0⟩, ⟨5, 218, 1, 5876152, 6950000, 100941301787, 100741157898, 0⟩]
private def mask_g12_3_30 (i : Nat) : Bool := (i == 5)
private def pSt_g12_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_30 : checkProfileCanon true 30 12 3 ivs_g12_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_30) (mask := mask_g12_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_5.symm)
    (by intro i hi; unfold mask_g12_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_30_5.symm)
    (by decide +kernel)

private theorem hst_g12_3_31_5 : statsWU 253 76 40 = (328536, 47609328, 16207152, 8218060344) := groupStats_253_76_40
private def ivs_g12_3_31 : List AQInterval := [⟨5, 258, 2, 4032328, 6007631, 2936557696, 2346004602, 0⟩, ⟨5, 219, 1, 6007632, 6950000, 89636006441, 89435317095, 0⟩]
private def mask_g12_3_31 (i : Nat) : Bool := (i == 5)
private def pSt_g12_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328536, 47609328, 16207152, 8218060344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_31 : checkProfileCanon true 31 12 3 ivs_g12_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_31) (mask := mask_g12_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_5.symm)
    (by intro i hi; unfold mask_g12_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_31_5.symm)
    (by decide +kernel)

private theorem hst_g12_3_32_5 : statsWU 252 76 40 = (327015, 47224515, 16130335, 8120702655) := groupStats_252_76_40
private def ivs_g12_3_32 : List AQInterval := [⟨5, 261, 2, 4163399, 6051590, 2490520585, 2006623937, 0⟩, ⟨5, 219, 1, 6051591, 6950000, 100196625724, 99971508853, 0⟩]
private def mask_g12_3_32 (i : Nat) : Bool := (i == 5)
private def pSt_g12_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (327015, 47224515, 16130335, 8120702655)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_32 : checkProfileCanon true 32 12 3 ivs_g12_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_32) (mask := mask_g12_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_5.symm)
    (by intro i hi; unfold mask_g12_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_32_5.symm)
    (by decide +kernel)

private theorem hst_g12_3_33_51 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g12_3_33 : List AQInterval := [⟨51, 268, 2, 4294470, 5900043, 50544667847, 49440254984, 0⟩, ⟨51, 277, 2, 5900044, 6950000, 0, 0, 0⟩]
private def mask_g12_3_33 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_33 : checkProfileCanon true 33 12 3 ivs_g12_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_33) (mask := mask_g12_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_33_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_34_51 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_40
private def ivs_g12_3_34 : List AQInterval := [⟨51, 272, 2, 4425541, 6206921, 38914528346, 38052630074, 0⟩, ⟨51, 278, 2, 6206922, 6950000, 0, 0, 0⟩]
private def mask_g12_3_34 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_34 : checkProfileCanon true 34 12 3 ivs_g12_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_34) (mask := mask_g12_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_35_51 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_40
private def ivs_g12_3_35 : List AQInterval := [⟨51, 274, 2, 4556612, 6410021, 24208107267, 23513164931, 0⟩, ⟨51, 280, 2, 6410022, 6950000, 0, 0, 0⟩]
private def mask_g12_3_35 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_35 : checkProfileCanon true 35 12 3 ivs_g12_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_35) (mask := mask_g12_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_35_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_36_51 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_40
private def ivs_g12_3_36 : List AQInterval := [⟨51, 276, 2, 4687683, 6569503, 12829754155, 12156582612, 0⟩, ⟨51, 281, 2, 6569504, 6950000, 0, 0, 0⟩]
private def mask_g12_3_36 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386589, 58611140, 20317304, 10565044000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_36 : checkProfileCanon true 36 12 3 ivs_g12_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_36) (mask := mask_g12_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_36_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_37_51 : statsWU 263 81 40 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_40
private def ivs_g12_3_37 : List AQInterval := [⟨51, 278, 2, 4818754, 6708795, 2948170992, 2376154621, 0⟩, ⟨51, 283, 2, 6708796, 6950000, 0, 0, 0⟩]
private def mask_g12_3_37 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384867, 58156532, 20224603, 10445027488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_37 : checkProfileCanon true 37 12 3 ivs_g12_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_37) (mask := mask_g12_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_37_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_38_51 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_40
private def ivs_g12_3_38 : List AQInterval := [⟨51, 281, 2, 4949825, 6768961, 2464758150, 1891606798, 0⟩, ⟨51, 285, 2, 6768962, 6950000, 0, 0, 0⟩]
private def mask_g12_3_38 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383145, 57703646, 20131902, 10325918470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_38 : checkProfileCanon true 38 12 3 ivs_g12_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_38) (mask := mask_g12_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_38_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_39_51 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_40
private def ivs_g12_3_39 : List AQInterval := [⟨51, 283, 2, 5080896, 6736051, 0, 0, 0⟩, ⟨51, 239, 1, 6736052, 6950000, 176133175326, 173857776954, 0⟩]
private def mask_g12_3_39 (i : Nat) : Bool := (i == 51)
private def pSt_g12_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381423, 57252482, 20039201, 10207713502)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_39 : checkProfileCanon true 39 12 3 ivs_g12_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_39) (mask := mask_g12_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_51.symm)
    (by intro i hi; unfold mask_g12_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_39_51.symm)
    (by decide +kernel)

private theorem hst_g12_3_40_36 : statsWU 265 88 44 = (449550, 69113925, 25617240, 12547420425) := groupStats_265_88_44
private def ivs_g12_3_40 : List AQInterval := [⟨36, 281, 2, 5211967, 6950000, 0, 0, 0⟩]
private def mask_g12_3_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449550, 69113925, 25617240, 12547420425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_40 : checkProfileCanon true 40 12 3 ivs_g12_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_40) (mask := mask_g12_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_41_36 : statsWU 264 88 44 = (447525, 68577300, 25498770, 12405214800) := groupStats_264_88_44
private def ivs_g12_3_41 : List AQInterval := [⟨36, 283, 2, 5343038, 6950000, 0, 0, 0⟩]
private def mask_g12_3_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447525, 68577300, 25498770, 12405214800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_41 : checkProfileCanon true 41 12 3 ivs_g12_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_41) (mask := mask_g12_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_41_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_42_36 : statsWU 263 88 44 = (445500, 68042700, 25380300, 12264080400) := groupStats_263_88_44
private def ivs_g12_3_42 : List AQInterval := [⟨36, 284, 2, 5474109, 6950000, 0, 0, 0⟩]
private def mask_g12_3_42 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445500, 68042700, 25380300, 12264080400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_42 : checkProfileCanon true 42 12 3 ivs_g12_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_42) (mask := mask_g12_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_42_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_43_36 : statsWU 262 88 44 = (443475, 67510125, 25261830, 12124013175) := groupStats_262_88_44
private def ivs_g12_3_43 : List AQInterval := [⟨36, 285, 2, 5605180, 6950000, 0, 0, 0⟩]
private def mask_g12_3_43 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443475, 67510125, 25261830, 12124013175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_43 : checkProfileCanon true 43 12 3 ivs_g12_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_43) (mask := mask_g12_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_43_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_44_36 : statsWU 261 88 44 = (441450, 66979575, 25143360, 11985009075) := groupStats_261_88_44
private def ivs_g12_3_44 : List AQInterval := [⟨36, 288, 2, 5736251, 6950000, 0, 0, 0⟩]
private def mask_g12_3_44 (i : Nat) : Bool := (i == 36)
private def pSt_g12_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (441450, 66979575, 25143360, 11985009075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_44 : checkProfileCanon true 44 12 3 ivs_g12_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_44) (mask := mask_g12_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_36.symm)
    (by intro i hi; unfold mask_g12_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_44_36.symm)
    (by decide +kernel)

private theorem hst_g12_3_45_36 : statsWU 260 88 44 = (439425, 66451050, 25024890, 11847064050) := groupStats_260_88_44
private theorem hst_g12_3_45_55 : statsWU 165 59 28 = (126672, 12246816, 4811970, 1390501744) := groupStats_165_59_28
private def ivs_g12_3_45 : List AQInterval := [⟨36, 290, 2, 5867322, 6573980, 0, 0, 0⟩, ⟨55, 178, 1, 6573981, 6950000, 0, 0, 0⟩]
private def mask_g12_3_45 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g12_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439425, 66451050, 25024890, 11847064050)
  | 55 => (126672, 12246816, 4811970, 1390501744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_45 : checkProfileCanon true 45 12 3 ivs_g12_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_45) (mask := mask_g12_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_3_36.symm | inr hi => subst hi; exact hpT_g12_3_55.symm)
    (by intro i hi; unfold mask_g12_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_3_45_36.symm | inr hi => subst hi; exact hst_g12_3_45_55.symm)
    (by decide +kernel)

private theorem hst_g12_3_46_36 : statsWU 259 88 44 = (437400, 65924550, 24906420, 11710174050) := groupStats_259_88_44
private theorem hst_g12_3_46_55 : statsWU 164 59 28 = (125744, 12093696, 4775662, 1365236944) := groupStats_164_59_28
private def ivs_g12_3_46 : List AQInterval := [⟨36, 293, 2, 5998393, 6343828, 0, 0, 0⟩, ⟨55, 180, 1, 6343829, 6950000, 4025555888, 3942645497, 0⟩]
private def mask_g12_3_46 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g12_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (437400, 65924550, 24906420, 11710174050)
  | 55 => (125744, 12093696, 4775662, 1365236944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_46 : checkProfileCanon true 46 12 3 ivs_g12_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_46) (mask := mask_g12_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_3_36.symm | inr hi => subst hi; exact hpT_g12_3_55.symm)
    (by intro i hi; unfold mask_g12_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_3_46_36.symm | inr hi => subst hi; exact hst_g12_3_46_55.symm)
    (by decide +kernel)

private theorem hst_g12_3_47_0 : statsWU 144 59 29 = (107415, 9246215, 4063015, 923583155) := groupStats_144_59_29
private def ivs_g12_3_47 : List AQInterval := [⟨0, 172, 1, 6129464, 6950000, 3799205642, 3737005030, 0⟩]
private def mask_g12_3_47 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (107415, 9246215, 4063015, 923583155)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_47 : checkProfileCanon true 47 12 3 ivs_g12_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_47) (mask := mask_g12_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_47_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_48_0 : statsWU 143 59 29 = (106485, 9112295, 4026590, 904298675) := groupStats_143_59_29
private def ivs_g12_3_48 : List AQInterval := [⟨0, 172, 1, 6260535, 6950000, 0, 0, 0⟩]
private def mask_g12_3_48 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (106485, 9112295, 4026590, 904298675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_48 : checkProfileCanon true 48 12 3 ivs_g12_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_48) (mask := mask_g12_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_48_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_49_0 : statsWU 142 59 29 = (105555, 8979305, 3990165, 885281105) := groupStats_142_59_29
private def ivs_g12_3_49 : List AQInterval := [⟨0, 172, 1, 6391606, 6950000, 0, 0, 0⟩]
private def mask_g12_3_49 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (105555, 8979305, 3990165, 885281105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_49 : checkProfileCanon true 49 12 3 ivs_g12_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_49) (mask := mask_g12_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_49_0.symm)
    (by decide +kernel)

private theorem hst_g12_3_50_0 : statsWU 141 59 29 = (104625, 8847245, 3953740, 866528585) := groupStats_141_59_29
private def ivs_g12_3_50 : List AQInterval := [⟨0, 173, 1, 6522677, 6950000, 0, 0, 0⟩]
private def mask_g12_3_50 (i : Nat) : Bool := (i == 0)
private def pSt_g12_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (104625, 8847245, 3953740, 866528585)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_3_50 : checkProfileCanon true 50 12 3 ivs_g12_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_3) (ySt := yStLit) (pSt := pSt_g12_3_50) (mask := mask_g12_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_3_0.symm)
    (by intro i hi; unfold mask_g12_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_3_50_0.symm)
    (by decide +kernel)

theorem groupHi_12_3_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 12 3 ivs = true := by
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
  | 9 => exact ⟨ivs_g12_3_9, hpr_g12_3_9⟩
  | 10 => exact ⟨ivs_g12_3_10, hpr_g12_3_10⟩
  | 11 => exact ⟨ivs_g12_3_11, hpr_g12_3_11⟩
  | 12 => exact ⟨ivs_g12_3_12, hpr_g12_3_12⟩
  | 13 => exact ⟨ivs_g12_3_13, hpr_g12_3_13⟩
  | 14 => exact ⟨ivs_g12_3_14, hpr_g12_3_14⟩
  | 15 => exact ⟨ivs_g12_3_15, hpr_g12_3_15⟩
  | 16 => exact ⟨ivs_g12_3_16, hpr_g12_3_16⟩
  | 17 => exact ⟨ivs_g12_3_17, hpr_g12_3_17⟩
  | 18 => exact ⟨ivs_g12_3_18, hpr_g12_3_18⟩
  | 19 => exact ⟨ivs_g12_3_19, hpr_g12_3_19⟩
  | 20 => exact ⟨ivs_g12_3_20, hpr_g12_3_20⟩
  | 21 => exact ⟨ivs_g12_3_21, hpr_g12_3_21⟩
  | 22 => exact ⟨ivs_g12_3_22, hpr_g12_3_22⟩
  | 23 => exact ⟨ivs_g12_3_23, hpr_g12_3_23⟩
  | 24 => exact ⟨ivs_g12_3_24, hpr_g12_3_24⟩
  | 25 => exact ⟨ivs_g12_3_25, hpr_g12_3_25⟩
  | 26 => exact ⟨ivs_g12_3_26, hpr_g12_3_26⟩
  | 27 => exact ⟨ivs_g12_3_27, hpr_g12_3_27⟩
  | 28 => exact ⟨ivs_g12_3_28, hpr_g12_3_28⟩
  | 29 => exact ⟨ivs_g12_3_29, hpr_g12_3_29⟩
  | 30 => exact ⟨ivs_g12_3_30, hpr_g12_3_30⟩
  | 31 => exact ⟨ivs_g12_3_31, hpr_g12_3_31⟩
  | 32 => exact ⟨ivs_g12_3_32, hpr_g12_3_32⟩
  | 33 => exact ⟨ivs_g12_3_33, hpr_g12_3_33⟩
  | 34 => exact ⟨ivs_g12_3_34, hpr_g12_3_34⟩
  | 35 => exact ⟨ivs_g12_3_35, hpr_g12_3_35⟩
  | 36 => exact ⟨ivs_g12_3_36, hpr_g12_3_36⟩
  | 37 => exact ⟨ivs_g12_3_37, hpr_g12_3_37⟩
  | 38 => exact ⟨ivs_g12_3_38, hpr_g12_3_38⟩
  | 39 => exact ⟨ivs_g12_3_39, hpr_g12_3_39⟩
  | 40 => exact ⟨ivs_g12_3_40, hpr_g12_3_40⟩
  | 41 => exact ⟨ivs_g12_3_41, hpr_g12_3_41⟩
  | 42 => exact ⟨ivs_g12_3_42, hpr_g12_3_42⟩
  | 43 => exact ⟨ivs_g12_3_43, hpr_g12_3_43⟩
  | 44 => exact ⟨ivs_g12_3_44, hpr_g12_3_44⟩
  | 45 => exact ⟨ivs_g12_3_45, hpr_g12_3_45⟩
  | 46 => exact ⟨ivs_g12_3_46, hpr_g12_3_46⟩
  | 47 => exact ⟨ivs_g12_3_47, hpr_g12_3_47⟩
  | 48 => exact ⟨ivs_g12_3_48, hpr_g12_3_48⟩
  | 49 => exact ⟨ivs_g12_3_49, hpr_g12_3_49⟩
  | 50 => exact ⟨ivs_g12_3_50, hpr_g12_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
