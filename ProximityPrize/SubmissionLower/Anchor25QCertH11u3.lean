import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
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

private abbrev pB_g11_3_0 := baseRank_89_44
private abbrev pT_g11_3_0 := tailRank_89_44
private theorem hpT_g11_3_0 : buildWUTables 89 44 = (pB_g11_3_0, pT_g11_3_0) := rank_eq_89_44
private abbrev pB_g11_3_2 := baseRank_82_40
private abbrev pT_g11_3_2 := tailRank_82_40
private theorem hpT_g11_3_2 : buildWUTables 82 40 = (pB_g11_3_2, pT_g11_3_2) := rank_eq_82_40
private abbrev pB_g11_3_11 := baseRank_77_40
private abbrev pT_g11_3_11 := tailRank_77_40
private theorem hpT_g11_3_11 : buildWUTables 77 40 = (pB_g11_3_11, pT_g11_3_11) := rank_eq_77_40
private abbrev pB_g11_3_14 := baseRank_68_33
private abbrev pT_g11_3_14 := tailRank_68_33
private theorem hpT_g11_3_14 : buildWUTables 68 33 = (pB_g11_3_14, pT_g11_3_14) := rank_eq_68_33
private abbrev pB_g11_3_20 := baseRank_63_31
private abbrev pT_g11_3_20 := tailRank_63_31
private theorem hpT_g11_3_20 : buildWUTables 63 31 = (pB_g11_3_20, pT_g11_3_20) := rank_eq_63_31
private def pTbl_g11_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_3_0, pT_g11_3_0)
  | 2 => (pB_g11_3_2, pT_g11_3_2)
  | 11 => (pB_g11_3_11, pT_g11_3_11)
  | 14 => (pB_g11_3_14, pT_g11_3_14)
  | 20 => (pB_g11_3_20, pT_g11_3_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_3_8_11 : statsWU 276 77 40 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_40
private def ivs_g11_3_8 : List AQInterval := [⟨11, 238, 3, 1021765, 2934665, 24310988728, 23559667864, 0⟩, ⟨11, 202, 1, 2934666, 6560000, 166437430440, 166343493498, 0⟩]
private def mask_g11_3_8 (i : Nat) : Bool := (i == 11)
private def pSt_g11_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372060, 58303700, 18631600, 10948332200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_8 : checkProfileCanon true 8 11 3 ivs_g11_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_8) (mask := mask_g11_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_9_2 : statsWU 291 82 40 = (442513, 73197997, 23593491, 14496089437) := groupStats_291_82_40
private def ivs_g11_3_9 : List AQInterval := [⟨2, 245, 3, 1152836, 2611049, 140304614016, 137386199393, 0⟩, ⟨2, 244, 2, 2611050, 5059593, 217245702141, 216611692744, 0⟩, ⟨2, 253, 2, 5059594, 6560000, 0, 0, 0⟩]
private def mask_g11_3_9 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442513, 73197997, 23593491, 14496089437)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_9 : checkProfileCanon true 9 11 3 ivs_g11_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_9) (mask := mask_g11_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_9_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_10_2 : statsWU 290 82 40 = (440750, 72684964, 23497428, 14346796834) := groupStats_290_82_40
private def ivs_g11_3_10 : List AQInterval := [⟨2, 251, 3, 1283907, 2914460, 121736068549, 119740700924, 0⟩, ⟨2, 250, 2, 2914461, 5652158, 179223017617, 178718631172, 0⟩, ⟨2, 260, 2, 5652159, 6560000, 0, 0, 0⟩]
private def mask_g11_3_10 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440750, 72684964, 23497428, 14346796834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_10 : checkProfileCanon true 10 11 3 ivs_g11_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_10) (mask := mask_g11_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_10_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_11_2 : statsWU 289 82 40 = (438987, 72173694, 23401365, 14198528534) := groupStats_289_82_40
private def ivs_g11_3_11 : List AQInterval := [⟨2, 254, 3, 1414978, 3127494, 92824064808, 91812953394, 0⟩, ⟨2, 222, 1, 3127495, 6560000, 495468673514, 495152339296, 0⟩]
private def mask_g11_3_11 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438987, 72173694, 23401365, 14198528534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_11 : checkProfileCanon true 11 11 3 ivs_g11_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_11) (mask := mask_g11_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_11_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_12_2 : statsWU 288 82 40 = (437224, 71664187, 23305302, 14051281011) := groupStats_288_82_40
private def ivs_g11_3_12 : List AQInterval := [⟨2, 257, 3, 1546049, 3304894, 69550971231, 68668290280, 0⟩, ⟨2, 221, 1, 3304895, 6560000, 469059580654, 468778456006, 0⟩]
private def mask_g11_3_12 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437224, 71664187, 23305302, 14051281011)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_12 : checkProfileCanon true 12 11 3 ivs_g11_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_12) (mask := mask_g11_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_12_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_13_2 : statsWU 287 82 40 = (435461, 71156443, 23209239, 13905050739) := groupStats_287_82_40
private def ivs_g11_3_13 : List AQInterval := [⟨2, 260, 3, 1677120, 3462575, 49306026755, 48527246681, 0⟩, ⟨2, 221, 1, 3462576, 6560000, 462092407234, 461827793593, 0⟩]
private def mask_g11_3_13 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435461, 71156443, 23209239, 13905050739)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_13 : checkProfileCanon true 13 11 3 ivs_g11_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_13) (mask := mask_g11_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_13_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_14_2 : statsWU 286 82 40 = (433698, 70650462, 23113176, 13759834192) := groupStats_286_82_40
private def ivs_g11_3_14 : List AQInterval := [⟨2, 262, 3, 1808191, 3599842, 24220473746, 23452186166, 0⟩, ⟨2, 222, 1, 3599843, 6560000, 460863591310, 460516328507, 0⟩]
private def mask_g11_3_14 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433698, 70650462, 23113176, 13759834192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_14 : checkProfileCanon true 14 11 3 ivs_g11_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_14) (mask := mask_g11_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_14_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_15_2 : statsWU 285 82 40 = (431935, 70146244, 23017113, 13615627844) := groupStats_285_82_40
private def ivs_g11_3_15 : List AQInterval := [⟨2, 264, 3, 1939262, 3721536, 1534263318, 843561796, 0⟩, ⟨2, 259, 2, 3721537, 6560000, 55953060375, 55506522185, 0⟩]
private def mask_g11_3_15 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431935, 70146244, 23017113, 13615627844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_15 : checkProfileCanon true 15 11 3 ivs_g11_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_15) (mask := mask_g11_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_15_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_16_2 : statsWU 284 82 40 = (430172, 69643789, 22921050, 13472428169) := groupStats_284_82_40
private def ivs_g11_3_16 : List AQInterval := [⟨2, 268, 3, 2070333, 3795496, 0, 0, 0⟩, ⟨2, 259, 2, 3795497, 6560000, 41895047254, 41455072572, 0⟩]
private def mask_g11_3_16 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430172, 69643789, 22921050, 13472428169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_16 : checkProfileCanon true 16 11 3 ivs_g11_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_16) (mask := mask_g11_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_16_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_17_2 : statsWU 283 82 40 = (428409, 69143097, 22824987, 13330231641) := groupStats_283_82_40
private def ivs_g11_3_17 : List AQInterval := [⟨2, 271, 3, 2201404, 3734831, 0, 0, 0⟩, ⟨2, 260, 2, 3734832, 6383463, 104081871921, 103446548991, 0⟩, ⟨2, 268, 2, 6383464, 6560000, 0, 0, 0⟩]
private def mask_g11_3_17 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428409, 69143097, 22824987, 13330231641)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_17 : checkProfileCanon true 17 11 3 ivs_g11_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_17) (mask := mask_g11_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_17_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_18_2 : statsWU 282 82 40 = (426646, 68644168, 22728924, 13189034734) := groupStats_282_82_40
private def ivs_g11_3_18 : List AQInterval := [⟨2, 266, 3, 2332475, 3497078, 0, 0, 0⟩, ⟨2, 254, 2, 3497079, 5711828, 142988096115, 142210878341, 0⟩, ⟨2, 260, 2, 5711829, 6560000, 0, 0, 0⟩]
private def mask_g11_3_18 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426646, 68644168, 22728924, 13189034734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_18 : checkProfileCanon true 18 11 3 ivs_g11_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_18) (mask := mask_g11_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_18_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_19_0 : statsWU 286 89 44 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_44
private def ivs_g11_3_19 : List AQInterval := [⟨0, 275, 3, 2463546, 4063701, 20951119801, 20137346677, 0⟩, ⟨0, 261, 2, 4063702, 6560000, 21924508419, 21444416906, 0⟩]
private def mask_g11_3_19 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501975, 82594380, 28986210, 16136195790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_19 : checkProfileCanon true 19 11 3 ivs_g11_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_19) (mask := mask_g11_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_19_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_20_0 : statsWU 285 89 44 = (499905, 82002360, 28863735, 15966878070) := groupStats_285_89_44
private def ivs_g11_3_20 : List AQInterval := [⟨0, 278, 3, 2594617, 4196907, 0, 0, 0⟩, ⟨0, 261, 2, 4196908, 6560000, 0, 0, 0⟩]
private def mask_g11_3_20 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499905, 82002360, 28863735, 15966878070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_20 : checkProfileCanon true 20 11 3 ivs_g11_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_20) (mask := mask_g11_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_20_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_21_0 : statsWU 284 89 44 = (497835, 81412410, 28741260, 15798742320) := groupStats_284_89_44
private def ivs_g11_3_21 : List AQInterval := [⟨0, 282, 3, 2725688, 4166501, 0, 0, 0⟩, ⟨0, 262, 2, 4166502, 6560000, 21679947269, 21177498399, 0⟩]
private def mask_g11_3_21 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497835, 81412410, 28741260, 15798742320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_21 : checkProfileCanon true 21 11 3 ivs_g11_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_21) (mask := mask_g11_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_21_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_22_0 : statsWU 283 89 44 = (495765, 80824530, 28618785, 15631784400) := groupStats_283_89_44
private def ivs_g11_3_22 : List AQInterval := [⟨0, 276, 3, 2856759, 3741888, 0, 0, 0⟩, ⟨0, 254, 2, 3741889, 5310609, 188363105124, 186852196348, 0⟩, ⟨0, 262, 2, 5310610, 6560000, 0, 0, 0⟩]
private def mask_g11_3_22 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495765, 80824530, 28618785, 15631784400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_22 : checkProfileCanon true 22 11 3 ivs_g11_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_22) (mask := mask_g11_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_22_0.symm)
    (by decide +kernel)

private theorem hst_g11_3_23_20 : statsWU 232 63 31 = (212784, 27941408, 8715696, 4407700528) := groupStats_232_63_31
private def ivs_g11_3_23 : List AQInterval := [⟨20, 225, 2, 2987830, 5819956, 8212830082, 7928158301, 0⟩, ⟨20, 239, 2, 5819957, 6560000, 0, 0, 0⟩]
private def mask_g11_3_23 (i : Nat) : Bool := (i == 20)
private def pSt_g11_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212784, 27941408, 8715696, 4407700528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_23 : checkProfileCanon true 23 11 3 ivs_g11_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_23) (mask := mask_g11_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_20.symm)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_23_20.symm)
    (by decide +kernel)

private theorem hst_g11_3_24_20 : statsWU 231 63 31 = (211728, 27696416, 8671520, 4350862384) := groupStats_231_63_31
private def ivs_g11_3_24 : List AQInterval := [⟨20, 227, 2, 3118901, 5915159, 1804675787, 1554953513, 0⟩, ⟨20, 197, 1, 5915160, 6560000, 0, 0, 0⟩]
private def mask_g11_3_24 (i : Nat) : Bool := (i == 20)
private def pSt_g11_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211728, 27696416, 8671520, 4350862384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_24 : checkProfileCanon true 24 11 3 ivs_g11_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_24) (mask := mask_g11_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_20.symm)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_24_20.symm)
    (by decide +kernel)

private theorem hst_g11_3_25_20 : statsWU 230 63 31 = (210672, 27452480, 8627344, 4294513168) := groupStats_230_63_31
private def ivs_g11_3_25 : List AQInterval := [⟨20, 229, 2, 3249972, 5897999, 0, 0, 0⟩, ⟨20, 196, 1, 5898000, 6560000, 0, 0, 0⟩]
private def mask_g11_3_25 (i : Nat) : Bool := (i == 20)
private def pSt_g11_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (210672, 27452480, 8627344, 4294513168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_25 : checkProfileCanon true 25 11 3 ivs_g11_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_25) (mask := mask_g11_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_20.symm)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_25_20.symm)
    (by decide +kernel)

private theorem hst_g11_3_26_14 : statsWU 248 68 33 = (263160, 36980610, 11632505, 6237204630) := groupStats_248_68_33
private def ivs_g11_3_26 : List AQInterval := [⟨14, 240, 2, 3381043, 5984607, 46049027591, 45482069125, 0⟩, ⟨14, 244, 2, 5984608, 6560000, 0, 0, 0⟩]
private def mask_g11_3_26 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263160, 36980610, 11632505, 6237204630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_26 : checkProfileCanon true 26 11 3 ivs_g11_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_26) (mask := mask_g11_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_26_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_27_14 : statsWU 247 68 33 = (261936, 36677058, 11577238, 6161923734) := groupStats_247_68_33
private def ivs_g11_3_27 : List AQInterval := [⟨14, 242, 2, 3512114, 6182726, 32391273267, 31943196316, 0⟩, ⟨14, 247, 2, 6182727, 6560000, 0, 0, 0⟩]
private def mask_g11_3_27 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261936, 36677058, 11577238, 6161923734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_27 : checkProfileCanon true 27 11 3 ivs_g11_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_27) (mask := mask_g11_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_27_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_28_14 : statsWU 246 68 33 = (260712, 36374730, 11521971, 6087248718) := groupStats_246_68_33
private def ivs_g11_3_28 : List AQInterval := [⟨14, 244, 2, 3643185, 6338633, 21433600655, 21066814516, 0⟩, ⟨14, 248, 2, 6338634, 6560000, 0, 0, 0⟩]
private def mask_g11_3_28 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260712, 36374730, 11521971, 6087248718)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_28 : checkProfileCanon true 28 11 3 ivs_g11_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_28) (mask := mask_g11_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_29_14 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) := groupStats_245_68_33
private def ivs_g11_3_29 : List AQInterval := [⟨14, 246, 2, 3774256, 6462727, 12410948729, 12053610483, 0⟩, ⟨14, 250, 2, 6462728, 6560000, 0, 0, 0⟩]
private def mask_g11_3_29 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259488, 36073626, 11466704, 6013177134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_29 : checkProfileCanon true 29 11 3 ivs_g11_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_29) (mask := mask_g11_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_30_14 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) := groupStats_244_68_33
private def ivs_g11_3_30 : List AQInterval := [⟨14, 247, 2, 3905327, 6560000, 247079006, 0, 0⟩]
private def mask_g11_3_30 (i : Nat) : Bool := (i == 14)
private def pSt_g11_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258264, 35773746, 11411437, 5939706534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_30 : checkProfileCanon true 30 11 3 ivs_g11_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_30) (mask := mask_g11_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_30_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_31_11 : statsWU 253 77 40 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_40
private def ivs_g11_3_31 : List AQInterval := [⟨11, 254, 2, 4036398, 5772578, 45526133901, 44030522136, 0⟩, ⟨11, 258, 2, 5772579, 6560000, 0, 0, 0⟩]
private def mask_g11_3_31 (i : Nat) : Bool := (i == 11)
private def pSt_g11_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_31 : checkProfileCanon true 31 11 3 ivs_g11_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_31) (mask := mask_g11_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_31_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_32_11 : statsWU 252 77 40 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_40
private def ivs_g11_3_32 : List AQInterval := [⟨11, 257, 2, 4167469, 6113974, 30183626961, 29636983999, 0⟩, ⟨11, 259, 2, 6113975, 6560000, 0, 0, 0⟩]
private def mask_g11_3_32 (i : Nat) : Bool := (i == 11)
private def pSt_g11_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_32 : checkProfileCanon true 32 11 3 ivs_g11_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_32) (mask := mask_g11_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_33_11 : statsWU 251 77 40 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_40
private def ivs_g11_3_33 : List AQInterval := [⟨11, 260, 2, 4298540, 6313077, 23404761855, 22743167132, 0⟩, ⟨11, 260, 2, 6313078, 6560000, 0, 0, 0⟩]
private def mask_g11_3_33 (i : Nat) : Bool := (i == 11)
private def pSt_g11_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_33 : checkProfileCanon true 33 11 3 ivs_g11_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_33) (mask := mask_g11_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_34_11 : statsWU 250 77 40 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_40
private def ivs_g11_3_34 : List AQInterval := [⟨11, 262, 2, 4429611, 6486225, 13843627592, 13241204031, 0⟩, ⟨11, 261, 2, 6486226, 6560000, 0, 0, 0⟩]
private def mask_g11_3_34 (i : Nat) : Bool := (i == 11)
private def pSt_g11_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_34 : checkProfileCanon true 34 11 3 ivs_g11_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_34) (mask := mask_g11_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_35_11 : statsWU 249 77 40 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_40
private def ivs_g11_3_35 : List AQInterval := [⟨11, 262, 2, 4560682, 6560000, 0, 0, 0⟩]
private def mask_g11_3_35 (i : Nat) : Bool := (i == 11)
private def pSt_g11_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_35 : checkProfileCanon true 35 11 3 ivs_g11_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_35) (mask := mask_g11_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_35_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_36_2 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private def ivs_g11_3_36 : List AQInterval := [⟨2, 272, 2, 4691753, 6393870, 83837524146, 82806869613, 0⟩, ⟨2, 269, 2, 6393871, 6560000, 0, 0, 0⟩]
private def mask_g11_3_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_36 : checkProfileCanon true 36 11 3 ivs_g11_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_36) (mask := mask_g11_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_37_2 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g11_3_37 : List AQInterval := [⟨2, 272, 2, 4822824, 6560000, 42951842594, 42419961679, 0⟩]
private def mask_g11_3_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_37 : checkProfileCanon true 37 11 3 ivs_g11_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_37) (mask := mask_g11_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_38_2 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g11_3_38 : List AQInterval := [⟨2, 271, 2, 4953895, 6560000, 18343548215, 17894585357, 0⟩]
private def mask_g11_3_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_38 : checkProfileCanon true 38 11 3 ivs_g11_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_38) (mask := mask_g11_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_39_2 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) := groupStats_261_82_40
private def ivs_g11_3_39 : List AQInterval := [⟨2, 271, 2, 5084966, 6560000, 857190478, 413489945, 0⟩]
private def mask_g11_3_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389623, 58573912, 20711601, 10448567592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_39 : checkProfileCanon true 39 11 3 ivs_g11_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_39) (mask := mask_g11_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_40_2 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) := groupStats_260_82_40
private def ivs_g11_3_40 : List AQInterval := [⟨2, 272, 2, 5216037, 6560000, 0, 0, 0⟩]
private def mask_g11_3_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387860, 58113769, 20615538, 10328470269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_40 : checkProfileCanon true 40 11 3 ivs_g11_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_40) (mask := mask_g11_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_41_2 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) := groupStats_259_82_40
private def ivs_g11_3_41 : List AQInterval := [⟨2, 273, 2, 5347108, 6560000, 0, 0, 0⟩]
private def mask_g11_3_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386097, 57655389, 20519475, 10209291469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_41 : checkProfileCanon true 41 11 3 ivs_g11_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_41) (mask := mask_g11_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_41_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_42_2 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) := groupStats_258_82_40
private def ivs_g11_3_42 : List AQInterval := [⟨2, 274, 2, 5478179, 6560000, 0, 0, 0⟩]
private def mask_g11_3_42 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384334, 57198772, 20423412, 10091027666)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_42 : checkProfileCanon true 42 11 3 ivs_g11_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_42) (mask := mask_g11_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_42_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_43_2 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) := groupStats_257_82_40
private def ivs_g11_3_43 : List AQInterval := [⟨2, 276, 2, 5609250, 6560000, 0, 0, 0⟩]
private def mask_g11_3_43 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382571, 56743918, 20327349, 9973675334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_43 : checkProfileCanon true 43 11 3 ivs_g11_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_43) (mask := mask_g11_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_43_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_44_2 : statsWU 256 82 40 = (380808, 56290827, 20231286, 9857230947) := groupStats_256_82_40
private def ivs_g11_3_44 : List AQInterval := [⟨2, 277, 2, 5740321, 6560000, 0, 0, 0⟩]
private def mask_g11_3_44 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380808, 56290827, 20231286, 9857230947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_44 : checkProfileCanon true 44 11 3 ivs_g11_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_44) (mask := mask_g11_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_44_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_45_2 : statsWU 255 82 40 = (379045, 55839499, 20135223, 9741690979) := groupStats_255_82_40
private def ivs_g11_3_45 : List AQInterval := [⟨2, 281, 2, 5871392, 6560000, 0, 0, 0⟩]
private def mask_g11_3_45 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (379045, 55839499, 20135223, 9741690979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_45 : checkProfileCanon true 45 11 3 ivs_g11_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_45) (mask := mask_g11_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_45_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_46_0 : statsWU 259 89 44 = (446085, 67336410, 25679385, 11967379320) := groupStats_259_89_44
private def ivs_g11_3_46 : List AQInterval := [⟨0, 278, 2, 6002463, 6560000, 0, 0, 0⟩]
private def mask_g11_3_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446085, 67336410, 25679385, 11967379320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_46 : checkProfileCanon true 46 11 3 ivs_g11_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_46) (mask := mask_g11_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_0.symm)
    (by intro i hi; unfold mask_g11_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_46_0.symm)
    (by decide +kernel)

theorem groupHi_11_3_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 11 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g11_3_8, hpr_g11_3_8⟩
  | 9 => exact ⟨ivs_g11_3_9, hpr_g11_3_9⟩
  | 10 => exact ⟨ivs_g11_3_10, hpr_g11_3_10⟩
  | 11 => exact ⟨ivs_g11_3_11, hpr_g11_3_11⟩
  | 12 => exact ⟨ivs_g11_3_12, hpr_g11_3_12⟩
  | 13 => exact ⟨ivs_g11_3_13, hpr_g11_3_13⟩
  | 14 => exact ⟨ivs_g11_3_14, hpr_g11_3_14⟩
  | 15 => exact ⟨ivs_g11_3_15, hpr_g11_3_15⟩
  | 16 => exact ⟨ivs_g11_3_16, hpr_g11_3_16⟩
  | 17 => exact ⟨ivs_g11_3_17, hpr_g11_3_17⟩
  | 18 => exact ⟨ivs_g11_3_18, hpr_g11_3_18⟩
  | 19 => exact ⟨ivs_g11_3_19, hpr_g11_3_19⟩
  | 20 => exact ⟨ivs_g11_3_20, hpr_g11_3_20⟩
  | 21 => exact ⟨ivs_g11_3_21, hpr_g11_3_21⟩
  | 22 => exact ⟨ivs_g11_3_22, hpr_g11_3_22⟩
  | 23 => exact ⟨ivs_g11_3_23, hpr_g11_3_23⟩
  | 24 => exact ⟨ivs_g11_3_24, hpr_g11_3_24⟩
  | 25 => exact ⟨ivs_g11_3_25, hpr_g11_3_25⟩
  | 26 => exact ⟨ivs_g11_3_26, hpr_g11_3_26⟩
  | 27 => exact ⟨ivs_g11_3_27, hpr_g11_3_27⟩
  | 28 => exact ⟨ivs_g11_3_28, hpr_g11_3_28⟩
  | 29 => exact ⟨ivs_g11_3_29, hpr_g11_3_29⟩
  | 30 => exact ⟨ivs_g11_3_30, hpr_g11_3_30⟩
  | 31 => exact ⟨ivs_g11_3_31, hpr_g11_3_31⟩
  | 32 => exact ⟨ivs_g11_3_32, hpr_g11_3_32⟩
  | 33 => exact ⟨ivs_g11_3_33, hpr_g11_3_33⟩
  | 34 => exact ⟨ivs_g11_3_34, hpr_g11_3_34⟩
  | 35 => exact ⟨ivs_g11_3_35, hpr_g11_3_35⟩
  | 36 => exact ⟨ivs_g11_3_36, hpr_g11_3_36⟩
  | 37 => exact ⟨ivs_g11_3_37, hpr_g11_3_37⟩
  | 38 => exact ⟨ivs_g11_3_38, hpr_g11_3_38⟩
  | 39 => exact ⟨ivs_g11_3_39, hpr_g11_3_39⟩
  | 40 => exact ⟨ivs_g11_3_40, hpr_g11_3_40⟩
  | 41 => exact ⟨ivs_g11_3_41, hpr_g11_3_41⟩
  | 42 => exact ⟨ivs_g11_3_42, hpr_g11_3_42⟩
  | 43 => exact ⟨ivs_g11_3_43, hpr_g11_3_43⟩
  | 44 => exact ⟨ivs_g11_3_44, hpr_g11_3_44⟩
  | 45 => exact ⟨ivs_g11_3_45, hpr_g11_3_45⟩
  | 46 => exact ⟨ivs_g11_3_46, hpr_g11_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
