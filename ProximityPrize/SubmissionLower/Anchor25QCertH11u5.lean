import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup30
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

private abbrev pB_g11_5_0 := baseRank_60_27
private abbrev pT_g11_5_0 := tailRank_60_27
private theorem hpT_g11_5_0 : buildWUTables 60 27 = (pB_g11_5_0, pT_g11_5_0) := rank_eq_60_27
private abbrev pB_g11_5_5 := baseRank_77_38
private abbrev pT_g11_5_5 := tailRank_77_38
private theorem hpT_g11_5_5 : buildWUTables 77 38 = (pB_g11_5_5, pT_g11_5_5) := rank_eq_77_38
private abbrev pB_g11_5_14 := baseRank_68_31
private abbrev pT_g11_5_14 := tailRank_68_31
private theorem hpT_g11_5_14 : buildWUTables 68 31 = (pB_g11_5_14, pT_g11_5_14) := rank_eq_68_31
private abbrev pB_g11_5_19 := baseRank_73_33
private abbrev pT_g11_5_19 := tailRank_73_33
private theorem hpT_g11_5_19 : buildWUTables 73 33 = (pB_g11_5_19, pT_g11_5_19) := rank_eq_73_33
private abbrev pB_g11_5_36 := baseRank_89_42
private abbrev pT_g11_5_36 := tailRank_89_42
private theorem hpT_g11_5_36 : buildWUTables 89 42 = (pB_g11_5_36, pT_g11_5_36) := rank_eq_89_42
private abbrev pB_g11_5_40 := baseRank_63_29
private abbrev pT_g11_5_40 := tailRank_63_29
private theorem hpT_g11_5_40 : buildWUTables 63 29 = (pB_g11_5_40, pT_g11_5_40) := rank_eq_63_29
private abbrev pB_g11_5_51 := baseRank_82_38
private abbrev pT_g11_5_51 := tailRank_82_38
private theorem hpT_g11_5_51 : buildWUTables 82 38 = (pB_g11_5_51, pT_g11_5_51) := rank_eq_82_38
private def pTbl_g11_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_5_0, pT_g11_5_0)
  | 5 => (pB_g11_5_5, pT_g11_5_5)
  | 14 => (pB_g11_5_14, pT_g11_5_14)
  | 19 => (pB_g11_5_19, pT_g11_5_19)
  | 36 => (pB_g11_5_36, pT_g11_5_36)
  | 40 => (pB_g11_5_40, pT_g11_5_40)
  | 51 => (pB_g11_5_51, pT_g11_5_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_5_6_14 : statsWU 268 68 31 = (285760, 43024816, 12613072, 7822310032) := groupStats_268_68_31
private def ivs_g11_5_6 : List AQInterval := [⟨14, 219, 3, 758983, 2395575, 0, 0, 0⟩, ⟨14, 191, 1, 2395576, 6950000, 130748328946, 130642913006, 0⟩]
private def mask_g11_5_6 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (285760, 43024816, 12613072, 7822310032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_6 : checkProfileCanon true 6 11 5 ivs_g11_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_6) (mask := mask_g11_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_6_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_7_14 : statsWU 267 68 31 = (284544, 42698928, 12558336, 7734972048) := groupStats_267_68_31
private def ivs_g11_5_7 : List AQInterval := [⟨14, 219, 3, 890054, 1862322, 0, 0, 0⟩, ⟨14, 215, 2, 1862323, 4917391, 80287101702, 79522393179, 0⟩, ⟨14, 233, 2, 4917392, 6950000, 0, 0, 0⟩]
private def mask_g11_5_7 (i : Nat) : Bool := (i == 14)
private def pSt_g11_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (284544, 42698928, 12558336, 7734972048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_7 : checkProfileCanon true 7 11 5 ivs_g11_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_7) (mask := mask_g11_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_7_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_8_5 : statsWU 276 77 38 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_38
private def ivs_g11_5_8 : List AQInterval := [⟨5, 237, 3, 1021125, 2851227, 31435108554, 30513025448, 0⟩, ⟨5, 203, 1, 2851228, 6950000, 229660983853, 229505940013, 0⟩]
private def mask_g11_5_8 (i : Nat) : Bool := (i == 5)
private def pSt_g11_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372060, 58303700, 18631600, 10948332200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_8 : checkProfileCanon true 8 11 5 ivs_g11_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_8) (mask := mask_g11_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_5.symm)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_8_5.symm)
    (by decide +kernel)

private theorem hst_g11_5_9_51 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) := groupStats_291_82_38
private def ivs_g11_5_9 : List AQInterval := [⟨51, 247, 3, 1152196, 2685550, 87380625836, 85843765573, 0⟩, ⟨51, 246, 2, 2685551, 5231851, 143340669959, 142658996732, 0⟩, ⟨51, 257, 2, 5231852, 6950000, 0, 0, 0⟩]
private def mask_g11_5_9 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (440505, 72864675, 23432110, 14430215475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_9 : checkProfileCanon true 9 11 5 ivs_g11_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_9) (mask := mask_g11_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_9_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_10_51 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) := groupStats_290_82_38
private def ivs_g11_5_10 : List AQInterval := [⟨51, 251, 3, 1283267, 2916651, 70079761437, 68785715389, 0⟩, ⟨51, 250, 2, 2916652, 5609602, 123424066253, 122808653198, 0⟩, ⟨51, 259, 2, 5609603, 6950000, 0, 0, 0⟩]
private def mask_g11_5_10 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (438750, 72353970, 23336690, 14281600320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_10 : checkProfileCanon true 10 11 5 ivs_g11_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_10) (mask := mask_g11_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_10_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_11_51 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) := groupStats_289_82_38
private def ivs_g11_5_11 : List AQInterval := [⟨51, 254, 3, 1414338, 3100937, 52269216104, 51063986571, 0⟩, ⟨51, 252, 2, 3100938, 5850749, 98079510088, 97518777287, 0⟩, ⟨51, 262, 2, 5850750, 6950000, 0, 0, 0⟩]
private def mask_g11_5_11 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (436995, 71845020, 23241270, 14134004820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_11 : checkProfileCanon true 11 11 5 ivs_g11_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_11) (mask := mask_g11_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_11_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_12_51 : statsWU 288 82 38 = (435240, 71337825, 23145850, 13987425465) := groupStats_288_82_38
private def ivs_g11_5_12 : List AQInterval := [⟨51, 257, 3, 1545409, 3257067, 37565433736, 36488202186, 0⟩, ⟨51, 254, 2, 3257068, 6024499, 84972350762, 84413862052, 0⟩, ⟨51, 264, 2, 6024500, 6950000, 0, 0, 0⟩]
private def mask_g11_5_12 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (435240, 71337825, 23145850, 13987425465)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_12 : checkProfileCanon true 12 11 5 ivs_g11_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_12) (mask := mask_g11_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_12_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_13_51 : statsWU 287 82 38 = (433485, 70832385, 23050430, 13841858745) := groupStats_287_82_38
private def ivs_g11_5_13 : List AQInterval := [⟨51, 260, 3, 1676480, 3395632, 24643531459, 23693164354, 0⟩, ⟨51, 256, 2, 3395633, 6165526, 78253912417, 77650412094, 0⟩, ⟨51, 265, 2, 6165527, 6950000, 0, 0, 0⟩]
private def mask_g11_5_13 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433485, 70832385, 23050430, 13841858745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_13 : checkProfileCanon true 13 11 5 ivs_g11_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_13) (mask := mask_g11_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_13_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_14_51 : statsWU 286 82 38 = (431730, 70328700, 22955010, 13697301150) := groupStats_286_82_38
private def ivs_g11_5_14 : List AQInterval := [⟨51, 262, 3, 1807551, 3521051, 7704385341, 6807408496, 0⟩, ⟨51, 258, 2, 3521052, 6281791, 76179981203, 75578896520, 0⟩, ⟨51, 267, 2, 6281792, 6950000, 0, 0, 0⟩]
private def mask_g11_5_14 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431730, 70328700, 22955010, 13697301150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_14 : checkProfileCanon true 14 11 5 ivs_g11_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_14) (mask := mask_g11_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_14_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_15_51 : statsWU 285 82 38 = (429975, 69826770, 22859590, 13553749170) := groupStats_285_82_38
private def ivs_g11_5_15 : List AQInterval := [⟨51, 265, 3, 1938622, 3594446, 0, 0, 0⟩, ⟨51, 258, 2, 3594447, 6299628, 64254840484, 63611592405, 0⟩, ⟨51, 267, 2, 6299629, 6950000, 0, 0, 0⟩]
private def mask_g11_5_15 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429975, 69826770, 22859590, 13553749170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_15 : checkProfileCanon true 15 11 5 ivs_g11_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_15) (mask := mask_g11_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_15_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_16_51 : statsWU 284 82 38 = (428220, 69326595, 22764170, 13411199295) := groupStats_284_82_38
private def ivs_g11_5_16 : List AQInterval := [⟨51, 267, 3, 2069693, 3503460, 0, 0, 0⟩, ⟨51, 256, 2, 3503461, 5972664, 87638671104, 86886397858, 0⟩, ⟨51, 263, 2, 5972665, 6950000, 0, 0, 0⟩]
private def mask_g11_5_16 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428220, 69326595, 22764170, 13411199295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_16 : checkProfileCanon true 16 11 5 ivs_g11_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_16) (mask := mask_g11_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_16_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_17_51 : statsWU 283 82 38 = (426465, 68828175, 22668750, 13269648015) := groupStats_283_82_38
private def ivs_g11_5_17 : List AQInterval := [⟨51, 261, 3, 2200764, 3189485, 0, 0, 0⟩, ⟨51, 246, 2, 3189486, 4822982, 131230333940, 129654892987, 0⟩, ⟨51, 264, 2, 4822983, 6950000, 0, 0, 0⟩]
private def mask_g11_5_17 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (426465, 68828175, 22668750, 13269648015)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_17 : checkProfileCanon true 17 11 5 ivs_g11_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_17) (mask := mask_g11_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_17_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_18_36 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) := groupStats_287_89_42
private def ivs_g11_5_18 : List AQInterval := [⟨36, 271, 3, 2331835, 3779872, 27838025098, 26681637808, 0⟩, ⟨36, 261, 2, 3779873, 6211205, 107664437321, 106833926066, 0⟩, ⟨36, 270, 2, 6211206, 6950000, 0, 0, 0⟩]
private def mask_g11_5_18 (i : Nat) : Bool := (i == 36)
private def pSt_g11_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502584, 82946312, 28980366, 16259343008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_18 : checkProfileCanon true 18 11 5 ivs_g11_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_18) (mask := mask_g11_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_18_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_19_36 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) := groupStats_286_89_42
private def ivs_g11_5_19 : List AQInterval := [⟨36, 274, 3, 2462906, 3930217, 10663226881, 9414769020, 0⟩, ⟨36, 264, 2, 3930218, 6435309, 102043528369, 101083899556, 0⟩, ⟨36, 272, 2, 6435310, 6950000, 0, 0, 0⟩]
private def mask_g11_5_19 (i : Nat) : Bool := (i == 36)
private def pSt_g11_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500520, 82353944, 28858418, 16089333392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_19 : checkProfileCanon true 19 11 5 ivs_g11_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_19) (mask := mask_g11_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_19_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_20_36 : statsWU 285 89 42 = (498456, 81763640, 28736470, 15920506448) := groupStats_285_89_42
private def ivs_g11_5_20 : List AQInterval := [⟨36, 277, 3, 2593977, 3996564, 0, 0, 0⟩, ⟨36, 264, 2, 3996565, 6472410, 85752472012, 84909646323, 0⟩, ⟨36, 273, 2, 6472411, 6950000, 0, 0, 0⟩]
private def mask_g11_5_20 (i : Nat) : Bool := (i == 36)
private def pSt_g11_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498456, 81763640, 28736470, 15920506448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_20 : checkProfileCanon true 20 11 5 ivs_g11_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_20) (mask := mask_g11_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_20_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_21_5 : statsWU 263 77 38 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_38
private theorem hst_g11_5_21_36 : statsWU 284 89 42 = (496392, 81175400, 28614522, 15752858048) := groupStats_284_89_42
private def ivs_g11_5_21 : List AQInterval := [⟨36, 273, 3, 2725048, 3498829, 0, 0, 0⟩, ⟨5, 243, 2, 3498830, 5606020, 53602987199, 52905381810, 0⟩, ⟨5, 257, 2, 5606021, 6950000, 0, 0, 0⟩]
private def mask_g11_5_21 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g11_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 52828100, 17593940, 9469636280)
  | 36 => (496392, 81175400, 28614522, 15752858048)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_21 : checkProfileCanon true 21 11 5 ivs_g11_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_21) (mask := mask_g11_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_21_5.symm | inr hi => subst hi; exact hst_g11_5_21_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_22_5 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_38
private theorem hst_g11_5_22_40 : statsWU 233 63 29 = (212625, 28026775, 8684750, 4439627675) := groupStats_233_63_29
private def ivs_g11_5_22 : List AQInterval := [⟨40, 222, 2, 2856119, 5537107, 6615425786, 6263077388, 0⟩, ⟨5, 258, 2, 5537108, 6950000, 0, 0, 0⟩]
private def mask_g11_5_22 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350220, 52417820, 17514120, 9361732640)
  | 40 => (212625, 28026775, 8684750, 4439627675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_22 : checkProfileCanon true 22 11 5 ivs_g11_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_22) (mask := mask_g11_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_40.symm)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_22_5.symm | inr hi => subst hi; exact hst_g11_5_22_40.symm)
    (by decide +kernel)

private theorem hst_g11_5_23_5 : statsWU 261 77 38 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_38
private theorem hst_g11_5_23_40 : statsWU 232 63 29 = (211575, 27782125, 8640945, 4382624225) := groupStats_232_63_29
private def ivs_g11_5_23 : List AQInterval := [⟨40, 224, 2, 2987190, 5637188, 1690002977, 1385578061, 0⟩, ⟨5, 258, 2, 5637189, 6950000, 0, 0, 0⟩]
private def mask_g11_5_23 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348660, 52009100, 17434300, 9254648000)
  | 40 => (211575, 27782125, 8640945, 4382624225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_23 : checkProfileCanon true 23 11 5 ivs_g11_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_23) (mask := mask_g11_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_40.symm)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_23_5.symm | inr hi => subst hi; exact hst_g11_5_23_40.symm)
    (by decide +kernel)

private theorem hst_g11_5_24_5 : statsWU 260 77 38 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_38
private theorem hst_g11_5_24_40 : statsWU 231 63 29 = (210525, 27538525, 8597140, 4326109025) := groupStats_231_63_29
private def ivs_g11_5_24 : List AQInterval := [⟨40, 226, 2, 3118261, 5621830, 0, 0, 0⟩, ⟨5, 259, 2, 5621831, 6950000, 0, 0, 0⟩]
private def mask_g11_5_24 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347100, 51601940, 17354480, 9148379240)
  | 40 => (210525, 27538525, 8597140, 4326109025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_24 : checkProfileCanon true 24 11 5 ivs_g11_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_24) (mask := mask_g11_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_40.symm)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_24_5.symm | inr hi => subst hi; exact hst_g11_5_24_40.symm)
    (by decide +kernel)

private theorem hst_g11_5_25_5 : statsWU 259 77 38 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_38
private theorem hst_g11_5_25_40 : statsWU 230 63 29 = (209475, 27295975, 8553335, 4270079975) := groupStats_230_63_29
private def ivs_g11_5_25 : List AQInterval := [⟨40, 227, 2, 3249332, 5356798, 0, 0, 0⟩, ⟨5, 260, 2, 5356799, 6950000, 0, 0, 0⟩]
private def mask_g11_5_25 (i : Nat) : Bool := (i == 5) || ((i == 40))
private def pSt_g11_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345540, 51196340, 17274660, 9042923240)
  | 40 => (209475, 27295975, 8553335, 4270079975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_25 : checkProfileCanon true 25 11 5 ivs_g11_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_25) (mask := mask_g11_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_40.symm)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_25_5.symm | inr hi => subst hi; exact hst_g11_5_25_40.symm)
    (by decide +kernel)

private theorem hst_g11_5_26_14 : statsWU 248 68 31 = (261440, 36738096, 11518352, 6196384272) := groupStats_248_68_31
private def ivs_g11_5_26 : List AQInterval := [⟨14, 239, 2, 3380403, 5762158, 28291854492, 27708222422, 0⟩, ⟨14, 251, 2, 5762159, 6950000, 0, 0, 0⟩]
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
private def ivs_g11_5_27 : List AQInterval := [⟨14, 241, 2, 3511474, 5956189, 18638292599, 18179787484, 0⟩, ⟨14, 253, 2, 5956190, 6950000, 0, 0, 0⟩]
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
private def ivs_g11_5_28 : List AQInterval := [⟨14, 243, 2, 3642545, 6097899, 11093849844, 10649833718, 0⟩, ⟨14, 256, 2, 6097900, 6950000, 0, 0, 0⟩]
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
private def ivs_g11_5_29 : List AQInterval := [⟨14, 244, 2, 3773616, 6166335, 3748506886, 3251669543, 0⟩, ⟨14, 212, 1, 6166336, 6950000, 0, 0, 0⟩]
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
private def ivs_g11_5_30 : List AQInterval := [⟨14, 246, 2, 3904687, 6183404, 76558951, 0, 0⟩, ⟨14, 212, 1, 6183405, 6950000, 0, 0, 0⟩]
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

private theorem hst_g11_5_31_5 : statsWU 253 77 38 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_38
private theorem hst_g11_5_31_19 : statsWU 236 73 33 = (279497, 37916800, 13171736, 6113041288) := groupStats_236_73_33
private def ivs_g11_5_31 : List AQInterval := [⟨19, 244, 2, 4035758, 6578005, 10126480441, 9712006966, 0⟩, ⟨5, 265, 2, 6578006, 6950000, 0, 0, 0⟩]
private def mask_g11_5_31 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g11_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336180, 48795500, 16795740, 8427080480)
  | 19 => (279497, 37916800, 13171736, 6113041288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_31 : checkProfileCanon true 31 11 5 ivs_g11_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_31) (mask := mask_g11_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_19.symm)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_31_5.symm | inr hi => subst hi; exact hst_g11_5_31_19.symm)
    (by decide +kernel)

private theorem hst_g11_5_32_5 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_38
private theorem hst_g11_5_32_19 : statsWU 235 73 33 = (278103, 37587816, 13104399, 6035401064) := groupStats_235_73_33
private def ivs_g11_5_32 : List AQInterval := [⟨19, 246, 2, 4166829, 6709838, 1749556477, 1337951687, 0⟩, ⟨5, 266, 2, 6709839, 6950000, 0, 0, 0⟩]
private def mask_g11_5_32 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g11_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334620, 48400820, 16715920, 8327226440)
  | 19 => (278103, 37587816, 13104399, 6035401064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_32 : checkProfileCanon true 32 11 5 ivs_g11_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_32) (mask := mask_g11_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_19.symm)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_32_5.symm | inr hi => subst hi; exact hst_g11_5_32_19.symm)
    (by decide +kernel)

private theorem hst_g11_5_33_5 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_38
private theorem hst_g11_5_33_19 : statsWU 234 73 33 = (276709, 37260226, 13037062, 5958417414) := groupStats_234_73_33
private def ivs_g11_5_33 : List AQInterval := [⟨19, 248, 2, 4297900, 6628326, 0, 0, 0⟩, ⟨5, 267, 2, 6628327, 6950000, 0, 0, 0⟩]
private def mask_g11_5_33 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g11_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333060, 48007700, 16636100, 8228160200)
  | 19 => (276709, 37260226, 13037062, 5958417414)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_33 : checkProfileCanon true 33 11 5 ivs_g11_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_33) (mask := mask_g11_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_5.symm | inr hi => subst hi; exact hpT_g11_5_19.symm)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_33_5.symm | inr hi => subst hi; exact hst_g11_5_33_19.symm)
    (by decide +kernel)

private theorem hst_g11_5_34_5 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_38
private def ivs_g11_5_34 : List AQInterval := [⟨5, 260, 2, 4428971, 6195088, 25720842751, 25105692688, 0⟩, ⟨5, 268, 2, 6195089, 6950000, 0, 0, 0⟩]
private def mask_g11_5_34 (i : Nat) : Bool := (i == 5)
private def pSt_g11_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_34 : checkProfileCanon true 34 11 5 ivs_g11_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_34) (mask := mask_g11_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_5.symm)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_34_5.symm)
    (by decide +kernel)

private theorem hst_g11_5_35_5 : statsWU 249 77 38 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_38
private def ivs_g11_5_35 : List AQInterval := [⟨5, 262, 2, 4560042, 6378231, 13800500313, 13211122253, 0⟩, ⟨5, 270, 2, 6378232, 6950000, 0, 0, 0⟩]
private def mask_g11_5_35 (i : Nat) : Bool := (i == 5)
private def pSt_g11_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_35 : checkProfileCanon true 35 11 5 ivs_g11_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_35) (mask := mask_g11_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_5.symm)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_35_5.symm)
    (by decide +kernel)

private theorem hst_g11_5_36_5 : statsWU 248 77 38 = (328380, 46837700, 16396640, 7935657080) := groupStats_248_77_38
private def ivs_g11_5_36 : List AQInterval := [⟨5, 264, 2, 4691113, 6514934, 4767699332, 4080110789, 0⟩, ⟨5, 273, 2, 6514935, 6950000, 0, 0, 0⟩]
private def mask_g11_5_36 (i : Nat) : Bool := (i == 5)
private def pSt_g11_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328380, 46837700, 16396640, 7935657080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_36 : checkProfileCanon true 36 11 5 ivs_g11_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_36) (mask := mask_g11_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_5.symm)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_36_5.symm)
    (by decide +kernel)

private theorem hst_g11_5_37_5 : statsWU 247 77 38 = (326820, 46450820, 16316820, 7839710840) := groupStats_247_77_38
private def ivs_g11_5_37 : List AQInterval := [⟨5, 266, 2, 4822184, 6563428, 0, 0, 0⟩, ⟨5, 222, 1, 6563429, 6950000, 85406648697, 85185293437, 0⟩]
private def mask_g11_5_37 (i : Nat) : Bool := (i == 5)
private def pSt_g11_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326820, 46450820, 16316820, 7839710840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_37 : checkProfileCanon true 37 11 5 ivs_g11_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_37) (mask := mask_g11_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_5.symm)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_37_5.symm)
    (by decide +kernel)

private theorem hst_g11_5_38_51 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) := groupStats_262_82_38
private def ivs_g11_5_38 : List AQInterval := [⟨51, 276, 2, 4953255, 6685279, 28260206940, 27546684837, 0⟩, ⟨51, 277, 2, 6685280, 6950000, 0, 0, 0⟩]
private def mask_g11_5_38 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389610, 58766760, 20664930, 10521530370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_38 : checkProfileCanon true 38 11 5 ivs_g11_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_38) (mask := mask_g11_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_38_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_39_51 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) := groupStats_261_82_38
private def ivs_g11_5_39 : List AQInterval := [⟨51, 279, 2, 5084326, 6885603, 19417335291, 18728666085, 0⟩, ⟨51, 278, 2, 6885604, 6950000, 0, 0, 0⟩]
private def mask_g11_5_39 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387855, 58306950, 20569510, 10401060150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_39 : checkProfileCanon true 39 11 5 ivs_g11_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_39) (mask := mask_g11_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_39_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_40_51 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) := groupStats_260_82_38
private def ivs_g11_5_40 : List AQInterval := [⟨51, 279, 2, 5215397, 6950000, 0, 0, 0⟩]
private def mask_g11_5_40 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386100, 57848895, 20474090, 10281507795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_40 : checkProfileCanon true 40 11 5 ivs_g11_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_40) (mask := mask_g11_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_40_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_41_51 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) := groupStats_259_82_38
private def ivs_g11_5_41 : List AQInterval := [⟨51, 280, 2, 5346468, 6950000, 0, 0, 0⟩]
private def mask_g11_5_41 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384345, 57392595, 20378670, 10162869795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_41 : checkProfileCanon true 41 11 5 ivs_g11_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_41) (mask := mask_g11_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_41_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_42_51 : statsWU 258 82 38 = (382590, 56938050, 20283250, 10045142640) := groupStats_258_82_38
private def ivs_g11_5_42 : List AQInterval := [⟨51, 282, 2, 5477539, 6950000, 0, 0, 0⟩]
private def mask_g11_5_42 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382590, 56938050, 20283250, 10045142640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_42 : checkProfileCanon true 42 11 5 ivs_g11_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_42) (mask := mask_g11_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_42_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_43_51 : statsWU 257 82 38 = (380835, 56485260, 20187830, 9928322820) := groupStats_257_82_38
private def ivs_g11_5_43 : List AQInterval := [⟨51, 285, 2, 5608610, 6950000, 0, 0, 0⟩]
private def mask_g11_5_43 (i : Nat) : Bool := (i == 51)
private def pSt_g11_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (380835, 56485260, 20187830, 9928322820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_43 : checkProfileCanon true 43 11 5 ivs_g11_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_43) (mask := mask_g11_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_51.symm)
    (by intro i hi; unfold mask_g11_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_43_51.symm)
    (by decide +kernel)

private theorem hst_g11_5_44_36 : statsWU 261 89 42 = (448920, 68215544, 25809718, 12212728592) := groupStats_261_89_42
private def ivs_g11_5_44 : List AQInterval := [⟨36, 281, 2, 5739681, 6950000, 0, 0, 0⟩]
private def mask_g11_5_44 (i : Nat) : Bool := (i == 36)
private def pSt_g11_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448920, 68215544, 25809718, 12212728592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_44 : checkProfileCanon true 44 11 5 ivs_g11_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_44) (mask := mask_g11_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_44_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_45_36 : statsWU 260 89 42 = (446856, 67676840, 25687770, 12072126848) := groupStats_260_89_42
private def ivs_g11_5_45 : List AQInterval := [⟨36, 282, 2, 5870752, 6950000, 0, 0, 0⟩]
private def mask_g11_5_45 (i : Nat) : Bool := (i == 36)
private def pSt_g11_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446856, 67676840, 25687770, 12072126848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_45 : checkProfileCanon true 45 11 5 ivs_g11_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_45) (mask := mask_g11_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_36.symm)
    (by intro i hi; unfold mask_g11_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_45_36.symm)
    (by decide +kernel)

private theorem hst_g11_5_46_0 : statsWU 145 60 27 = (110432, 9585926, 4226180, 964781314) := groupStats_145_60_27
private def ivs_g11_5_46 : List AQInterval := [⟨0, 170, 1, 6001823, 6950000, 7132808851, 7038330516, 0⟩]
private def mask_g11_5_46 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110432, 9585926, 4226180, 964781314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_46 : checkProfileCanon true 46 11 5 ivs_g11_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_46) (mask := mask_g11_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_46_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_47_0 : statsWU 144 60 27 = (109480, 9447886, 4188422, 944765514) := groupStats_144_60_27
private def ivs_g11_5_47 : List AQInterval := [⟨0, 169, 1, 6132894, 6950000, 2589658659, 2514088505, 0⟩]
private def mask_g11_5_47 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (109480, 9447886, 4188422, 944765514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_47 : checkProfileCanon true 47 11 5 ivs_g11_5_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_47) (mask := mask_g11_5_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_47_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_48_0 : statsWU 143 60 27 = (108528, 9310798, 4150664, 925024842) := groupStats_143_60_27
private def ivs_g11_5_48 : List AQInterval := [⟨0, 169, 1, 6263965, 6950000, 0, 0, 0⟩]
private def mask_g11_5_48 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (108528, 9310798, 4150664, 925024842)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_48 : checkProfileCanon true 48 11 5 ivs_g11_5_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_48) (mask := mask_g11_5_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_48_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_49_0 : statsWU 142 60 27 = (107576, 9174662, 4112906, 905557394) := groupStats_142_60_27
private def ivs_g11_5_49 : List AQInterval := [⟨0, 169, 1, 6395036, 6950000, 0, 0, 0⟩]
private def mask_g11_5_49 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (107576, 9174662, 4112906, 905557394)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_49 : checkProfileCanon true 49 11 5 ivs_g11_5_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_49) (mask := mask_g11_5_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_49_0.symm)
    (by decide +kernel)

private theorem hst_g11_5_50_0 : statsWU 141 60 27 = (106624, 9039478, 4075148, 886361266) := groupStats_141_60_27
private def ivs_g11_5_50 : List AQInterval := [⟨0, 169, 1, 6526107, 6950000, 0, 0, 0⟩]
private def mask_g11_5_50 (i : Nat) : Bool := (i == 0)
private def pSt_g11_5_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (106624, 9039478, 4075148, 886361266)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_50 : checkProfileCanon true 50 11 5 ivs_g11_5_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_50) (mask := mask_g11_5_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_0.symm)
    (by intro i hi; unfold mask_g11_5_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_50_0.symm)
    (by decide +kernel)

theorem groupHi_11_5_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 50) :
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
  | 47 => exact ⟨ivs_g11_5_47, hpr_g11_5_47⟩
  | 48 => exact ⟨ivs_g11_5_48, hpr_g11_5_48⟩
  | 49 => exact ⟨ivs_g11_5_49, hpr_g11_5_49⟩
  | 50 => exact ⟨ivs_g11_5_50, hpr_g11_5_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
