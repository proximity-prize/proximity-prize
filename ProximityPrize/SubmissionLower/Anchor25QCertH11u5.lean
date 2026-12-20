import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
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

private abbrev pB_g11_5_0 := baseRank_89_42
private abbrev pT_g11_5_0 := tailRank_89_42
private theorem hpT_g11_5_0 : buildWUTables 89 42 = (pB_g11_5_0, pT_g11_5_0) := rank_eq_89_42
private abbrev pB_g11_5_2 := baseRank_82_38
private abbrev pT_g11_5_2 := tailRank_82_38
private theorem hpT_g11_5_2 : buildWUTables 82 38 = (pB_g11_5_2, pT_g11_5_2) := rank_eq_82_38
private abbrev pB_g11_5_11 := baseRank_77_38
private abbrev pT_g11_5_11 := tailRank_77_38
private theorem hpT_g11_5_11 : buildWUTables 77 38 = (pB_g11_5_11, pT_g11_5_11) := rank_eq_77_38
private abbrev pB_g11_5_14 := baseRank_68_31
private abbrev pT_g11_5_14 := tailRank_68_31
private theorem hpT_g11_5_14 : buildWUTables 68 31 = (pB_g11_5_14, pT_g11_5_14) := rank_eq_68_31
private abbrev pB_g11_5_16 := baseRank_73_33
private abbrev pT_g11_5_16 := tailRank_73_33
private theorem hpT_g11_5_16 : buildWUTables 73 33 = (pB_g11_5_16, pT_g11_5_16) := rank_eq_73_33
private abbrev pB_g11_5_22 := baseRank_63_31
private abbrev pT_g11_5_22 := tailRank_63_31
private theorem hpT_g11_5_22 : buildWUTables 63 31 = (pB_g11_5_22, pT_g11_5_22) := rank_eq_63_31
private def pTbl_g11_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 16 => (pB_g11_5_16, pT_g11_5_16)
  | 22 => (pB_g11_5_22, pT_g11_5_22)
  | 0 => (pB_g11_5_0, pT_g11_5_0)
  | 2 => (pB_g11_5_2, pT_g11_5_2)
  | 11 => (pB_g11_5_11, pT_g11_5_11)
  | 14 => (pB_g11_5_14, pT_g11_5_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_5_6_11 : statsWU 278 77 38 = (375180, 59169500, 18791240, 11188592480) := groupStats_278_77_38
private def ivs_g11_5_6 : List AQInterval := [⟨11, 234, 3, 759839, 2537419, 61638945496, 61208071868, 0⟩, ⟨11, 232, 3, 2537420, 2915597, 0, 0, 0⟩, ⟨11, 200, 1, 2915598, 6560000, 0, 0, 0⟩]
private def mask_g11_5_6 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375180, 59169500, 18791240, 11188592480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_6 : checkProfileCanon true 6 11 5 ivs_g11_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_6) (mask := mask_g11_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_6_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_7_11 : statsWU 277 77 38 = (373620, 58735820, 18711420, 11068029440) := groupStats_277_77_38
private def ivs_g11_5_7 : List AQInterval := [⟨11, 237, 3, 890910, 2708618, 49158945496, 48730549148, 0⟩, ⟨11, 235, 3, 2708619, 3017747, 0, 0, 0⟩, ⟨11, 201, 1, 3017748, 6560000, 0, 0, 0⟩]
private def mask_g11_5_7 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373620, 58735820, 18711420, 11068029440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_7 : checkProfileCanon true 7 11 5 ivs_g11_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_7) (mask := mask_g11_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_7_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_8_2 : statsWU 292 82 38 = (442260, 73377135, 23527530, 14579853795) := groupStats_292_82_38
private def ivs_g11_5_8 : List AQInterval := [⟨2, 246, 3, 1021981, 2335019, 173816366978, 173305292998, 0⟩, ⟨2, 245, 3, 2335020, 3043660, 0, 0, 0⟩, ⟨2, 245, 2, 3043661, 6022851, 0, 0, 0⟩, ⟨2, 255, 2, 6022852, 6560000, 0, 0, 0⟩]
private def mask_g11_5_8 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442260, 73377135, 23527530, 14579853795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_8 : checkProfileCanon true 8 11 5 ivs_g11_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_8) (mask := mask_g11_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_8_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_9_2 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) := groupStats_291_82_38
private def ivs_g11_5_9 : List AQInterval := [⟨2, 250, 3, 1153052, 2560013, 152686760546, 152175754453, 0⟩, ⟨2, 249, 3, 2560014, 3223707, 0, 0, 0⟩, ⟨2, 220, 1, 3223708, 6560000, 483945251058, 483746681583, 0⟩]
private def mask_g11_5_9 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440505, 72864675, 23432110, 14430215475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_9 : checkProfileCanon true 9 11 5 ivs_g11_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_9) (mask := mask_g11_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_9_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_10_2 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) := groupStats_290_82_38
private def ivs_g11_5_10 : List AQInterval := [⟨2, 253, 3, 1284123, 2969701, 104149179913, 103651884215, 0⟩, ⟨2, 252, 3, 2969702, 3337809, 0, 0, 0⟩, ⟨2, 218, 1, 3337810, 6560000, 475842855546, 475647073011, 0⟩]
private def mask_g11_5_10 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438750, 72353970, 23336690, 14281600320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_10 : checkProfileCanon true 10 11 5 ivs_g11_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_10) (mask := mask_g11_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_10_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_11_2 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) := groupStats_289_82_38
private def ivs_g11_5_11 : List AQInterval := [⟨2, 256, 3, 1415194, 3142211, 81685179913, 81190671155, 0⟩, ⟨2, 255, 3, 3142212, 3441498, 0, 0, 0⟩, ⟨2, 218, 1, 3441499, 6560000, 460559657790, 460366662195, 0⟩]
private def mask_g11_5_11 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436995, 71845020, 23241270, 14134004820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_11 : checkProfileCanon true 11 11 5 ivs_g11_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_11) (mask := mask_g11_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_11_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_12_2 : statsWU 288 82 38 = (435240, 71337825, 23145850, 13987425465) := groupStats_288_82_38
private def ivs_g11_5_12 : List AQInterval := [⟨2, 259, 3, 1546265, 3308618, 59221179913, 58729458095, 0⟩, ⟨2, 258, 3, 3308619, 3532277, 0, 0, 0⟩, ⟨2, 219, 1, 3532278, 6560000, 464610855546, 464416466481, 0⟩]
private def mask_g11_5_12 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435240, 71337825, 23145850, 13987425465)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_12 : checkProfileCanon true 12 11 5 ivs_g11_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_12) (mask := mask_g11_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_12_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_13_2 : statsWU 287 82 38 = (433485, 70832385, 23050430, 13841858745) := groupStats_287_82_38
private def ivs_g11_5_13 : List AQInterval := [⟨2, 261, 3, 1677336, 3443678, 35403586414, 34917400364, 0⟩, ⟨2, 260, 3, 3443679, 3567276, 0, 0, 0⟩, ⟨2, 220, 1, 3567277, 6560000, 468662053302, 468466270767, 0⟩]
private def mask_g11_5_13 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433485, 70832385, 23050430, 13841858745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_13 : checkProfileCanon true 13 11 5 ivs_g11_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_13) (mask := mask_g11_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_13_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_14_2 : statsWU 286 82 38 = (431730, 70328700, 22955010, 13697301150) := groupStats_286_82_38
private def ivs_g11_5_14 : List AQInterval := [⟨2, 261, 3, 1808407, 3550520, 0, 0, 0⟩, ⟨2, 263, 3, 3550521, 3627926, 0, 0, 0⟩, ⟨2, 222, 1, 3627927, 6560000, 461481251058, 461285468523, 0⟩]
private def mask_g11_5_14 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431730, 70328700, 22955010, 13697301150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_14 : checkProfileCanon true 14 11 5 ivs_g11_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_14) (mask := mask_g11_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_14_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_15_2 : statsWU 285 82 38 = (429975, 69826770, 22859590, 13553749170) := groupStats_285_82_38
private def ivs_g11_5_15 : List AQInterval := [⟨2, 266, 3, 1939478, 3655901, 0, 0, 0⟩, ⟨2, 267, 3, 3655902, 3684072, 0, 0, 0⟩, ⟨2, 262, 2, 3684073, 6386356, 139288832718, 138966941148, 0⟩, ⟨2, 260, 2, 6386357, 6560000, 0, 0, 0⟩]
private def mask_g11_5_15 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429975, 69826770, 22859590, 13553749170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_15 : checkProfileCanon true 15 11 5 ivs_g11_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_15) (mask := mask_g11_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_15_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_16_2 : statsWU 284 82 38 = (428220, 69326595, 22764170, 13411199295) := groupStats_284_82_38
private def ivs_g11_5_16 : List AQInterval := [⟨2, 268, 3, 2070549, 3576960, 0, 0, 0⟩, ⟨2, 259, 2, 3576961, 6059784, 153522437166, 153200545596, 0⟩, ⟨2, 258, 2, 6059785, 6560000, 0, 0, 0⟩]
private def mask_g11_5_16 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428220, 69326595, 22764170, 13411199295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_16 : checkProfileCanon true 16 11 5 ivs_g11_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_16) (mask := mask_g11_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_16_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_17_2 : statsWU 283 82 38 = (426465, 68828175, 22668750, 13269648015) := groupStats_283_82_38
private def ivs_g11_5_17 : List AQInterval := [⟨2, 264, 3, 2201620, 3325615, 0, 0, 0⟩, ⟨2, 251, 2, 3325616, 5392564, 155077663977, 154766223432, 0⟩, ⟨2, 252, 2, 5392565, 6000068, 0, 0, 0⟩, ⟨2, 259, 2, 6000069, 6560000, 0, 0, 0⟩]
private def mask_g11_5_17 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426465, 68828175, 22668750, 13269648015)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_17 : checkProfileCanon true 17 11 5 ivs_g11_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_17) (mask := mask_g11_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_17_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_18_0 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) := groupStats_287_89_42
private def ivs_g11_5_18 : List AQInterval := [⟨0, 274, 3, 2332691, 3876676, 45441795820, 44878698563, 0⟩, ⟨0, 273, 3, 3876677, 4054120, 0, 0, 0⟩, ⟨0, 261, 2, 4054121, 6560000, 0, 0, 0⟩]
private def mask_g11_5_18 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502584, 82946312, 28980366, 16259343008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_18 : checkProfileCanon true 18 11 5 ivs_g11_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_18) (mask := mask_g11_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_18_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_19_0 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) := groupStats_286_89_42
private def ivs_g11_5_19 : List AQInterval := [⟨0, 274, 3, 2463762, 4025778, 0, 0, 0⟩, ⟨0, 275, 3, 4025779, 4066002, 0, 0, 0⟩, ⟨0, 260, 2, 4066003, 6499480, 0, 0, 0⟩, ⟨0, 261, 2, 6499481, 6560000, 0, 0, 0⟩]
private def mask_g11_5_19 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500520, 82353944, 28858418, 16089333392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_19 : checkProfileCanon true 19 11 5 ivs_g11_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_19) (mask := mask_g11_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_19_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_20_0 : statsWU 285 89 42 = (498456, 81763640, 28736470, 15920506448) := groupStats_285_89_42
private def ivs_g11_5_20 : List AQInterval := [⟨0, 279, 3, 2594833, 4100671, 0, 0, 0⟩, ⟨0, 265, 2, 4100672, 6409724, 161272737078, 160910149038, 0⟩, ⟨0, 262, 2, 6409725, 6560000, 0, 0, 0⟩]
private def mask_g11_5_20 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498456, 81763640, 28736470, 15920506448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_20 : checkProfileCanon true 20 11 5 ivs_g11_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_20) (mask := mask_g11_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_20_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_21_0 : statsWU 284 89 42 = (496392, 81175400, 28614522, 15752858048) := groupStats_284_89_42
private def ivs_g11_5_21 : List AQInterval := [⟨0, 276, 3, 2725904, 3807354, 0, 0, 0⟩, ⟨0, 260, 2, 3807355, 5826918, 197522342214, 197157295950, 0⟩, ⟨0, 261, 2, 5826919, 6512171, 0, 0, 0⟩, ⟨0, 262, 2, 6512172, 6560000, 0, 0, 0⟩]
private def mask_g11_5_21 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496392, 81175400, 28614522, 15752858048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_21 : checkProfileCanon true 21 11 5 ivs_g11_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_21) (mask := mask_g11_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_21_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_22_0 : statsWU 283 89 42 = (494328, 80589224, 28492574, 15586384064) := groupStats_283_89_42
private theorem hst_g11_5_22_11 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_38
private theorem hst_g11_5_22_16 : statsWU 245 73 33 = (292043, 40940386, 13777769, 6841809154) := groupStats_245_73_33
private def ivs_g11_5_22 : List AQInterval := [⟨0, 276, 3, 2856975, 3340464, 0, 0, 0⟩, ⟨16, 230, 2, 3340465, 6254734, 42959459310, 42739475655, 0⟩, ⟨11, 262, 2, 6254735, 6560000, 0, 0, 0⟩]
private def mask_g11_5_22 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 16))))
private def pSt_g11_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494328, 80589224, 28492574, 15586384064)
  | 11 => (350220, 52417820, 17514120, 9361732640)
  | 16 => (292043, 40940386, 13777769, 6841809154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_22 : checkProfileCanon true 22 11 5 ivs_g11_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_22) (mask := mask_g11_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => subst hi; exact hpT_g11_5_16.symm)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_22_11.symm | inr hi => subst hi; exact hst_g11_5_22_16.symm)
    (by decide +kernel)

private theorem hst_g11_5_23_14 : statsWU 251 68 31 = (265088, 37650096, 11682560, 6424386704) := groupStats_251_68_31
private theorem hst_g11_5_23_22 : statsWU 236 63 31 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_31
private def ivs_g11_5_23 : List AQInterval := [⟨22, 227, 2, 2988046, 5767370, 0, 0, 0⟩, ⟨14, 259, 2, 5767371, 6560000, 0, 0, 0⟩]
private def mask_g11_5_23 (i : Nat) : Bool := (i == 14) || (((i == 22)))
private def pSt_g11_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265088, 37650096, 11682560, 6424386704)
  | 22 => (217008, 28931936, 8892400, 4639984624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_23 : checkProfileCanon true 23 11 5 ivs_g11_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_23) (mask := mask_g11_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_14.symm | inr hi => subst hi; exact hpT_g11_5_22.symm)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_23_14.symm | inr hi => subst hi; exact hst_g11_5_23_22.symm)
    (by decide +kernel)

private theorem hst_g11_5_24_14 : statsWU 250 68 31 = (263872, 37344880, 11627824, 6347777488) := groupStats_250_68_31
private def ivs_g11_5_24 : List AQInterval := [⟨14, 238, 2, 3119117, 5556650, 65871466109, 65651339137, 0⟩, ⟨14, 237, 2, 5556651, 6306996, 0, 0, 0⟩, ⟨14, 242, 2, 6306997, 6560000, 0, 0, 0⟩]
private def mask_g11_5_24 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263872, 37344880, 11627824, 6347777488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_24 : checkProfileCanon true 24 11 5 ivs_g11_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_24) (mask := mask_g11_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_24_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_25_14 : statsWU 249 68 31 = (262656, 37040880, 11573088, 6271777488) := groupStats_249_68_31
private def ivs_g11_5_25 : List AQInterval := [⟨14, 239, 2, 3250188, 5928257, 38620275813, 38407382181, 0⟩, ⟨14, 240, 2, 5928258, 6434548, 0, 0, 0⟩, ⟨14, 242, 2, 6434549, 6560000, 0, 0, 0⟩]
private def mask_g11_5_25 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262656, 37040880, 11573088, 6271777488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_25 : checkProfileCanon true 25 11 5 ivs_g11_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_25) (mask := mask_g11_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_25_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_26_14 : statsWU 248 68 31 = (261440, 36738096, 11518352, 6196384272) := groupStats_248_68_31
private def ivs_g11_5_26 : List AQInterval := [⟨14, 241, 2, 3381259, 6097050, 26946675813, 26735230437, 0⟩, ⟨14, 242, 2, 6097051, 6481193, 0, 0, 0⟩, ⟨14, 244, 2, 6481194, 6560000, 0, 0, 0⟩]
private def mask_g11_5_26 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261440, 36738096, 11518352, 6196384272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_26 : checkProfileCanon true 26 11 5 ivs_g11_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_26) (mask := mask_g11_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_26_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_27_14 : statsWU 247 68 31 = (260224, 36436528, 11463616, 6121595408) := groupStats_247_68_31
private def ivs_g11_5_27 : List AQInterval := [⟨14, 242, 2, 3512330, 6216753, 13980279057, 13771730193, 0⟩, ⟨14, 243, 2, 6216754, 6450093, 0, 0, 0⟩, ⟨14, 245, 2, 6450094, 6560000, 0, 0, 0⟩]
private def mask_g11_5_27 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260224, 36436528, 11463616, 6121595408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_27 : checkProfileCanon true 27 11 5 ivs_g11_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_27) (mask := mask_g11_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_27_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_28_14 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) := groupStats_246_68_31
private def ivs_g11_5_28 : List AQInterval := [⟨14, 243, 2, 3643401, 6331965, 1026682305, 821029953, 0⟩, ⟨14, 244, 2, 6331966, 6405130, 0, 0, 0⟩, ⟨14, 247, 2, 6405131, 6560000, 0, 0, 0⟩]
private def mask_g11_5_28 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259008, 36136176, 11408880, 6047408464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_28 : checkProfileCanon true 28 11 5 ivs_g11_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_28) (mask := mask_g11_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_29_14 : statsWU 245 68 31 = (257792, 35837040, 11354144, 5973821008) := groupStats_245_68_31
private def ivs_g11_5_29 : List AQInterval := [⟨14, 246, 2, 3774472, 6398330, 0, 0, 0⟩, ⟨14, 249, 2, 6398331, 6560000, 0, 0, 0⟩]
private def mask_g11_5_29 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257792, 35837040, 11354144, 5973821008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_29 : checkProfileCanon true 29 11 5 ivs_g11_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_29) (mask := mask_g11_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_30_14 : statsWU 244 68 31 = (256576, 35539120, 11299408, 5900830608) := groupStats_244_68_31
private def ivs_g11_5_30 : List AQInterval := [⟨14, 249, 2, 3905543, 6390460, 0, 0, 0⟩, ⟨14, 235, 1, 6390461, 6560000, 179497338717, 179371340445, 0⟩]
private def mask_g11_5_30 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256576, 35539120, 11299408, 5900830608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_30 : checkProfileCanon true 30 11 5 ivs_g11_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_30) (mask := mask_g11_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_30_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_31_16 : statsWU 236 73 33 = (279497, 37916800, 13171736, 6113041288) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 73 33 = (50881, 2595628, 2128468, 143534604)) (by decide +kernel : tailPlate 73 33 = (1394, 67337)) (by decide +kernel)
private def ivs_g11_5_31 : List AQInterval := [⟨16, 241, 2, 4036614, 6560000, 0, 0, 0⟩]
private def mask_g11_5_31 (i : Nat) : Bool := (i == 16)
private def pSt_g11_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (279497, 37916800, 13171736, 6113041288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_31 : checkProfileCanon true 31 11 5 ivs_g11_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_31) (mask := mask_g11_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g11_5_16.symm)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g11_5_31_16.symm)
    (by decide +kernel)

private theorem hst_g11_5_32_11 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_38
private def ivs_g11_5_32 : List AQInterval := [⟨11, 255, 2, 4167685, 6004562, 27723342366, 27456758454, 0⟩, ⟨11, 257, 2, 6004563, 6457493, 0, 0, 0⟩, ⟨11, 259, 2, 6457494, 6560000, 0, 0, 0⟩]
private def mask_g11_5_32 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_32 : checkProfileCanon true 32 11 5 ivs_g11_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_32) (mask := mask_g11_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_33_11 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_38
private def ivs_g11_5_33 : List AQInterval := [⟨11, 258, 2, 4298756, 6231628, 19651338366, 19384768746, 0⟩, ⟨11, 260, 2, 6231629, 6560000, 0, 0, 0⟩]
private def mask_g11_5_33 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_33 : checkProfileCanon true 33 11 5 ivs_g11_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_33) (mask := mask_g11_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_34_11 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_38
private def ivs_g11_5_34 : List AQInterval := [⟨11, 261, 2, 4429827, 6449687, 11577334374, 11310782619, 0⟩, ⟨11, 262, 2, 6449688, 6560000, 0, 0, 0⟩]
private def mask_g11_5_34 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_34 : checkProfileCanon true 34 11 5 ivs_g11_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_34) (mask := mask_g11_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_35_11 : statsWU 249 77 38 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 77 38 = (60060, 3235700, 2667600, 188856200)) (by decide +kernel : tailPlate 77 38 = (1560, 79820)) (by decide +kernel)
private def ivs_g11_5_35 : List AQInterval := [⟨11, 262, 2, 4560898, 6560000, 0, 0, 0⟩]
private def mask_g11_5_35 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_35 : checkProfileCanon true 35 11 5 ivs_g11_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_35) (mask := mask_g11_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g11_5_35_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_36_2 : statsWU 264 82 38 = (393120, 59691645, 20855770, 10765238445) := groupStats_264_82_38
private def ivs_g11_5_36 : List AQInterval := [⟨2, 271, 2, 4691969, 6432472, 52165637166, 51856320174, 0⟩, ⟨2, 273, 2, 6432473, 6560000, 0, 0, 0⟩]
private def mask_g11_5_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393120, 59691645, 20855770, 10765238445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_36 : checkProfileCanon true 36 11 5 ivs_g11_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_36) (mask := mask_g11_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_37_2 : statsWU 263 82 38 = (391365, 59228325, 20760350, 10642921965) := groupStats_263_82_38
private def ivs_g11_5_37 : List AQInterval := [⟨2, 273, 2, 4823040, 6560000, 35317637166, 35010410379, 0⟩]
private def mask_g11_5_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391365, 59228325, 20760350, 10642921965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_37 : checkProfileCanon true 37 11 5 ivs_g11_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_37) (mask := mask_g11_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_38_2 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) := groupStats_262_82_38
private def ivs_g11_5_38 : List AQInterval := [⟨2, 272, 2, 4954111, 6560000, 10956050549, 10657159174, 0⟩]
private def mask_g11_5_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389610, 58766760, 20664930, 10521530370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_38 : checkProfileCanon true 38 11 5 ivs_g11_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_38) (mask := mask_g11_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_39_2 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) := groupStats_261_82_38
private def ivs_g11_5_39 : List AQInterval := [⟨2, 272, 2, 5085182, 6560000, 0, 0, 0⟩]
private def mask_g11_5_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387855, 58306950, 20569510, 10401060150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_39 : checkProfileCanon true 39 11 5 ivs_g11_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_39) (mask := mask_g11_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_40_2 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) := groupStats_260_82_38
private def ivs_g11_5_40 : List AQInterval := [⟨2, 273, 2, 5216253, 6560000, 0, 0, 0⟩]
private def mask_g11_5_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386100, 57848895, 20474090, 10281507795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_40 : checkProfileCanon true 40 11 5 ivs_g11_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_40) (mask := mask_g11_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_41_2 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) := groupStats_259_82_38
private def ivs_g11_5_41 : List AQInterval := [⟨2, 274, 2, 5347324, 6560000, 0, 0, 0⟩]
private def mask_g11_5_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384345, 57392595, 20378670, 10162869795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_41 : checkProfileCanon true 41 11 5 ivs_g11_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_41) (mask := mask_g11_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_41_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_42_2 : statsWU 258 82 38 = (382590, 56938050, 20283250, 10045142640) := groupStats_258_82_38
private def ivs_g11_5_42 : List AQInterval := [⟨2, 276, 2, 5478395, 6560000, 0, 0, 0⟩]
private def mask_g11_5_42 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382590, 56938050, 20283250, 10045142640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_42 : checkProfileCanon true 42 11 5 ivs_g11_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_42) (mask := mask_g11_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_42_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_43_2 : statsWU 257 82 38 = (380835, 56485260, 20187830, 9928322820) := groupStats_257_82_38
private def ivs_g11_5_43 : List AQInterval := [⟨2, 277, 2, 5609466, 6556706, 0, 0, 0⟩, ⟨2, 278, 2, 6556707, 6560000, 0, 0, 0⟩]
private def mask_g11_5_43 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380835, 56485260, 20187830, 9928322820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_43 : checkProfileCanon true 43 11 5 ivs_g11_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_43) (mask := mask_g11_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_43_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_44_2 : statsWU 256 82 38 = (379080, 56034225, 20092410, 9812406825) := groupStats_256_82_38
private def ivs_g11_5_44 : List AQInterval := [⟨2, 282, 2, 5740537, 6560000, 0, 0, 0⟩]
private def mask_g11_5_44 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (379080, 56034225, 20092410, 9812406825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_44 : checkProfileCanon true 44 11 5 ivs_g11_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_44) (mask := mask_g11_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_44_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_45_0 : statsWU 260 89 42 = (446856, 67676840, 25687770, 12072126848) := groupStats_260_89_42
private def ivs_g11_5_45 : List AQInterval := [⟨0, 278, 2, 5871608, 6560000, 0, 0, 0⟩]
private def mask_g11_5_45 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446856, 67676840, 25687770, 12072126848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_45 : checkProfileCanon true 45 11 5 ivs_g11_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_45) (mask := mask_g11_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_45_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_46_0 : statsWU 259 89 42 = (444792, 67140200, 25565822, 11932600448) := groupStats_259_89_42
private def ivs_g11_5_46 : List AQInterval := [⟨0, 279, 2, 6002679, 6560000, 0, 0, 0⟩]
private def mask_g11_5_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444792, 67140200, 25565822, 11932600448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_46 : checkProfileCanon true 46 11 5 ivs_g11_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_46) (mask := mask_g11_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_46_0.symm)
    (by decide +kernel)

theorem groupHi_11_5_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 11 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g11_5_6, hpr_g11_5_6⟩
  | 7 => exact ⟨ivs_g11_5_7, hpr_g11_5_7⟩
  | 8 => exact ⟨ivs_g11_5_8, hpr_g11_5_8⟩
  | 9 => exact ⟨ivs_g11_5_9, hpr_g11_5_9⟩
  | 10 => exact ⟨ivs_g11_5_10, hpr_g11_5_10⟩
  | 11 => exact ⟨ivs_g11_5_11, hpr_g11_5_11⟩
  | 12 => exact ⟨ivs_g11_5_12, hpr_g11_5_12⟩
  | 13 => exact ⟨ivs_g11_5_13, hpr_g11_5_13⟩
  | 14 => exact ⟨ivs_g11_5_14, hpr_g11_5_14⟩
  | 15 => exact ⟨ivs_g11_5_15, hpr_g11_5_15⟩
  | 16 => exact ⟨ivs_g11_5_16, hpr_g11_5_16⟩
  | 17 => exact ⟨ivs_g11_5_17, hpr_g11_5_17⟩
  | 18 => exact ⟨ivs_g11_5_18, hpr_g11_5_18⟩
  | 19 => exact ⟨ivs_g11_5_19, hpr_g11_5_19⟩
  | 20 => exact ⟨ivs_g11_5_20, hpr_g11_5_20⟩
  | 21 => exact ⟨ivs_g11_5_21, hpr_g11_5_21⟩
  | 22 => exact ⟨ivs_g11_5_22, hpr_g11_5_22⟩
  | 23 => exact ⟨ivs_g11_5_23, hpr_g11_5_23⟩
  | 24 => exact ⟨ivs_g11_5_24, hpr_g11_5_24⟩
  | 25 => exact ⟨ivs_g11_5_25, hpr_g11_5_25⟩
  | 26 => exact ⟨ivs_g11_5_26, hpr_g11_5_26⟩
  | 27 => exact ⟨ivs_g11_5_27, hpr_g11_5_27⟩
  | 28 => exact ⟨ivs_g11_5_28, hpr_g11_5_28⟩
  | 29 => exact ⟨ivs_g11_5_29, hpr_g11_5_29⟩
  | 30 => exact ⟨ivs_g11_5_30, hpr_g11_5_30⟩
  | 31 => exact ⟨ivs_g11_5_31, hpr_g11_5_31⟩
  | 32 => exact ⟨ivs_g11_5_32, hpr_g11_5_32⟩
  | 33 => exact ⟨ivs_g11_5_33, hpr_g11_5_33⟩
  | 34 => exact ⟨ivs_g11_5_34, hpr_g11_5_34⟩
  | 35 => exact ⟨ivs_g11_5_35, hpr_g11_5_35⟩
  | 36 => exact ⟨ivs_g11_5_36, hpr_g11_5_36⟩
  | 37 => exact ⟨ivs_g11_5_37, hpr_g11_5_37⟩
  | 38 => exact ⟨ivs_g11_5_38, hpr_g11_5_38⟩
  | 39 => exact ⟨ivs_g11_5_39, hpr_g11_5_39⟩
  | 40 => exact ⟨ivs_g11_5_40, hpr_g11_5_40⟩
  | 41 => exact ⟨ivs_g11_5_41, hpr_g11_5_41⟩
  | 42 => exact ⟨ivs_g11_5_42, hpr_g11_5_42⟩
  | 43 => exact ⟨ivs_g11_5_43, hpr_g11_5_43⟩
  | 44 => exact ⟨ivs_g11_5_44, hpr_g11_5_44⟩
  | 45 => exact ⟨ivs_g11_5_45, hpr_g11_5_45⟩
  | 46 => exact ⟨ivs_g11_5_46, hpr_g11_5_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
