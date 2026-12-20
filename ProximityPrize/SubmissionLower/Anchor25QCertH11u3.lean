import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.AnchorRankGroup25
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
private abbrev pB_g11_3_35 := baseRank_74_37
private abbrev pT_g11_3_35 := tailRank_74_37
private theorem hpT_g11_3_35 : buildWUTables 74 37 = (pB_g11_3_35, pT_g11_3_35) := rank_eq_74_37
private def pTbl_g11_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 35 => (pB_g11_3_35, pT_g11_3_35)
  | 0 => (pB_g11_3_0, pT_g11_3_0)
  | 2 => (pB_g11_3_2, pT_g11_3_2)
  | 11 => (pB_g11_3_11, pT_g11_3_11)
  | 14 => (pB_g11_3_14, pT_g11_3_14)
  | 20 => (pB_g11_3_20, pT_g11_3_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_3_8_11 : statsWU 276 77 40 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_40
private def ivs_g11_3_8 : List AQInterval := [⟨11, 240, 3, 1021981, 2873342, 36678945496, 36253026428, 0⟩, ⟨11, 238, 3, 2873343, 3108319, 0, 0, 0⟩, ⟨11, 203, 1, 3108320, 6560000, 236383712592, 236222689392, 0⟩]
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
private def ivs_g11_3_9 : List AQInterval := [⟨2, 246, 3, 1153052, 2487414, 165797186414, 165294823408, 0⟩, ⟨2, 245, 3, 2487415, 3051034, 0, 0, 0⟩, ⟨2, 244, 2, 3051035, 5887519, 0, 0, 0⟩, ⟨2, 253, 2, 5887520, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_10 : List AQInterval := [⟨2, 250, 3, 1284123, 2886837, 118117199478, 117625938180, 0⟩, ⟨2, 251, 3, 2886838, 3348175, 0, 0, 0⟩, ⟨2, 250, 2, 3348176, 6373553, 0, 0, 0⟩, ⟨2, 253, 2, 6373554, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_11 : List AQInterval := [⟨2, 254, 3, 1415194, 3102278, 96968392936, 96477158237, 0⟩, ⟨2, 254, 3, 3102279, 3462187, 0, 0, 0⟩, ⟨2, 222, 1, 3462188, 6560000, 484060448814, 483860974179, 0⟩]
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
private def ivs_g11_3_12 : List AQInterval := [⟨2, 257, 3, 1546265, 3276472, 74401992936, 73913557881, 0⟩, ⟨2, 257, 3, 3276473, 3566710, 0, 0, 0⟩, ⟨2, 221, 1, 3566711, 6560000, 479958051058, 479759976245, 0⟩]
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
private def ivs_g11_3_13 : List AQInterval := [⟨2, 260, 3, 1677336, 3445330, 51835592936, 51349957525, 0⟩, ⟨2, 260, 3, 3445331, 3660183, 0, 0, 0⟩, ⟨2, 221, 1, 3660184, 6560000, 464572453302, 464377178133, 0⟩]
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
private def ivs_g11_3_14 : List AQInterval := [⟨2, 264, 3, 1808407, 3458917, 57208366978, 56711759678, 0⟩, ⟨2, 262, 3, 3458918, 3697252, 0, 0, 0⟩, ⟨2, 222, 1, 3697253, 6560000, 468674851058, 468478176067, 0⟩]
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
private def ivs_g11_3_15 : List AQInterval := [⟨2, 263, 3, 1939478, 3680829, 0, 0, 0⟩, ⟨2, 264, 3, 3680830, 3720707, 0, 0, 0⟩, ⟨2, 262, 2, 3720708, 6405505, 151116032718, 150792673836, 0⟩, ⟨2, 259, 2, 6405506, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_16 : List AQInterval := [⟨2, 267, 3, 2070549, 3758356, 0, 0, 0⟩, ⟨2, 262, 2, 3758357, 6358152, 151116032718, 150792673836, 0⟩, ⟨2, 259, 2, 6358153, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_17 : List AQInterval := [⟨2, 270, 3, 2201620, 3721238, 0, 0, 0⟩, ⟨2, 261, 2, 3721239, 6255431, 148424837166, 148103578017, 0⟩, ⟨2, 260, 2, 6255432, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_18 : List AQInterval := [⟨2, 266, 3, 2332691, 3480021, 0, 0, 0⟩, ⟨2, 253, 2, 3480022, 5598050, 149596063977, 149285303493, 0⟩, ⟨2, 254, 2, 5598051, 6188796, 0, 0, 0⟩, ⟨2, 260, 2, 6188797, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_19 : List AQInterval := [⟨0, 275, 3, 2463762, 4022034, 28229010696, 27673954674, 0⟩, ⟨0, 275, 3, 4022035, 4146744, 0, 0, 0⟩, ⟨0, 261, 2, 4146745, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_20 : List AQInterval := [⟨0, 277, 3, 2594833, 4153596, 0, 0, 0⟩, ⟨0, 261, 2, 4153597, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_21 : List AQInterval := [⟨0, 281, 3, 2725904, 4148495, 0, 0, 0⟩, ⟨0, 265, 2, 4148496, 6378168, 169768737078, 169405095003, 0⟩, ⟨0, 262, 2, 6378169, 6560000, 0, 0, 0⟩]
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
private theorem hst_g11_3_22_14 : statsWU 252 68 33 = (268056, 38207058, 11853573, 6544435974) := groupStats_252_68_33
private def ivs_g11_3_22 : List AQInterval := [⟨0, 276, 3, 2856975, 3688029, 0, 0, 0⟩, ⟨14, 237, 2, 3688030, 6560000, 0, 0, 0⟩]
private def mask_g11_3_22 (i : Nat) : Bool := (i == 0) || (((i == 14)))
private def pSt_g11_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495765, 80824530, 28618785, 15631784400)
  | 14 => (268056, 38207058, 11853573, 6544435974)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_22 : checkProfileCanon true 22 11 3 ivs_g11_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_22) (mask := mask_g11_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_22_0.symm | inr hi => subst hi; exact hst_g11_3_22_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_23_20 : statsWU 232 63 31 = (212784, 27941408, 8715696, 4407700528) := groupStats_232_63_31
private def ivs_g11_3_23 : List AQInterval := [⟨20, 225, 2, 2988046, 5735310, 12889165261, 12714974762, 0⟩, ⟨20, 225, 2, 5735311, 5938212, 0, 0, 0⟩, ⟨20, 239, 2, 5938213, 6556211, 0, 0, 0⟩, ⟨20, 240, 2, 6556212, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_24 : List AQInterval := [⟨20, 226, 2, 3119117, 5879080, 0, 0, 0⟩, ⟨20, 227, 2, 5879081, 5935126, 0, 0, 0⟩, ⟨20, 197, 1, 5935127, 6560000, 85897417755, 85814409819, 0⟩]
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
private def ivs_g11_3_25 : List AQInterval := [⟨20, 229, 2, 3250188, 5890166, 0, 0, 0⟩, ⟨20, 196, 1, 5890167, 6560000, 92655817755, 92571971355, 0⟩]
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
private def ivs_g11_3_26 : List AQInterval := [⟨14, 240, 2, 3381259, 5603802, 65746666109, 65526554620, 0⟩, ⟨14, 240, 2, 5603803, 6502996, 0, 0, 0⟩, ⟨14, 241, 2, 6502997, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_27 : List AQInterval := [⟨14, 243, 2, 3512330, 5801013, 55365862886, 55145759734, 0⟩, ⟨14, 242, 2, 5801014, 6555474, 0, 0, 0⟩, ⟨14, 243, 2, 6555475, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_28 : List AQInterval := [⟨14, 245, 2, 3643401, 5974469, 43615462886, 43396817518, 0⟩, ⟨14, 244, 2, 5974470, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_29 : List AQInterval := [⟨14, 246, 2, 3774472, 6401613, 16028272573, 15816895481, 0⟩, ⟨14, 246, 2, 6401614, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_30 : List AQInterval := [⟨14, 247, 2, 3905543, 6522895, 2905075813, 2696613098, 0⟩, ⟨14, 247, 2, 6522896, 6560000, 0, 0, 0⟩]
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
private theorem hst_g11_3_31_14 : statsWU 243 68 33 = (257040, 35475090, 11356170, 5866834470) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 68 33 = (41616, 1976658, 1629178, 101765094)) (by decide +kernel : tailPlate 68 33 = (1224, 55267)) (by decide +kernel)
private def ivs_g11_3_31 : List AQInterval := [⟨14, 249, 2, 4036614, 6526612, 0, 0, 0⟩, ⟨11, 260, 2, 6526613, 6560000, 0, 0, 0⟩]
private def mask_g11_3_31 (i : Nat) : Bool := (i == 11) || (((i == 14)))
private def pSt_g11_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | 14 => (257040, 35475090, 11356170, 5866834470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_31 : checkProfileCanon true 31 11 3 ivs_g11_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_31) (mask := mask_g11_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_31_11.symm | inr hi => subst hi; exact hst_g11_3_31_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_32_11 : statsWU 252 77 40 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_40
private def ivs_g11_3_32 : List AQInterval := [⟨11, 255, 2, 4167685, 6004562, 27723342366, 27456758454, 0⟩, ⟨11, 257, 2, 6004563, 6457493, 0, 0, 0⟩, ⟨11, 259, 2, 6457494, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_33 : List AQInterval := [⟨11, 258, 2, 4298756, 6231628, 19651338366, 19384768746, 0⟩, ⟨11, 260, 2, 6231629, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_34 : List AQInterval := [⟨11, 261, 2, 4429827, 6449687, 11577334374, 11310782619, 0⟩, ⟨11, 262, 2, 6449688, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_35 : List AQInterval := [⟨11, 262, 2, 4560898, 6560000, 0, 0, 0⟩]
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

private theorem hst_g11_3_36_35 : statsWU 263 74 37 = (327788, 48994559, 15770399, 8770075879) := scalarA_263_74_37
private def ivs_g11_3_36 : List AQInterval := [⟨35, 268, 2, 4691969, 6560000, 18908147445, 18646737237, 0⟩]
private def mask_g11_3_36 (i : Nat) : Bool := (i == 35)
private def pSt_g11_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 35 => (327788, 48994559, 15770399, 8770075879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_36 : checkProfileCanon true 36 11 3 ivs_g11_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_36) (mask := mask_g11_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g11_3_35.symm)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g11_3_36_35.symm)
    (by decide +kernel)

private theorem hst_g11_3_37_2 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g11_3_37 : List AQInterval := [⟨2, 275, 2, 4823040, 6383789, 95109610607, 94784421952, 0⟩, ⟨2, 272, 2, 6383790, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_38 : List AQInterval := [⟨2, 272, 2, 4954111, 6560000, 21938450549, 21638196670, 0⟩]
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
private def ivs_g11_3_39 : List AQInterval := [⟨2, 273, 2, 5085182, 6560000, 2431255021, 2135196638, 0⟩]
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
private def ivs_g11_3_40 : List AQInterval := [⟨2, 272, 2, 5216253, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_41 : List AQInterval := [⟨2, 273, 2, 5347324, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_42 : List AQInterval := [⟨2, 274, 2, 5478395, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_43 : List AQInterval := [⟨2, 276, 2, 5609466, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_44 : List AQInterval := [⟨2, 278, 2, 5740537, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_45 : List AQInterval := [⟨2, 282, 2, 5871608, 6560000, 0, 0, 0⟩]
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
private def ivs_g11_3_46 : List AQInterval := [⟨0, 278, 2, 6002679, 6560000, 0, 0, 0⟩]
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
