import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g10_4_0 := baseRank_61_28
private abbrev pT_g10_4_0 := tailRank_61_28
private theorem hpT_g10_4_0 : buildWUTables 61 28 = (pB_g10_4_0, pT_g10_4_0) := rank_eq_61_28
private abbrev pB_g10_4_5 := baseRank_78_39
private abbrev pT_g10_4_5 := tailRank_78_39
private theorem hpT_g10_4_5 : buildWUTables 78 39 = (pB_g10_4_5, pT_g10_4_5) := rank_eq_78_39
private abbrev pB_g10_4_14 := baseRank_69_32
private abbrev pT_g10_4_14 := tailRank_69_32
private theorem hpT_g10_4_14 : buildWUTables 69 32 = (pB_g10_4_14, pT_g10_4_14) := rank_eq_69_32
private abbrev pB_g10_4_19 := baseRank_74_34
private abbrev pT_g10_4_19 := tailRank_74_34
private theorem hpT_g10_4_19 : buildWUTables 74 34 = (pB_g10_4_19, pT_g10_4_19) := rank_eq_74_34
private abbrev pB_g10_4_25 := baseRank_78_36
private abbrev pT_g10_4_25 := tailRank_78_36
private theorem hpT_g10_4_25 : buildWUTables 78 36 = (pB_g10_4_25, pT_g10_4_25) := rank_eq_78_36
private abbrev pB_g10_4_36 := baseRank_90_43
private abbrev pT_g10_4_36 := tailRank_90_43
private theorem hpT_g10_4_36 : buildWUTables 90 43 = (pB_g10_4_36, pT_g10_4_36) := rank_eq_90_43
private abbrev pB_g10_4_40 := baseRank_64_30
private abbrev pT_g10_4_40 := tailRank_64_30
private theorem hpT_g10_4_40 : buildWUTables 64 30 = (pB_g10_4_40, pT_g10_4_40) := rank_eq_64_30
private abbrev pB_g10_4_42 := baseRank_93_43
private abbrev pT_g10_4_42 := tailRank_93_43
private theorem hpT_g10_4_42 : buildWUTables 93 43 = (pB_g10_4_42, pT_g10_4_42) := rank_eq_93_43
private abbrev pB_g10_4_49 := baseRank_108_50
private abbrev pT_g10_4_49 := tailRank_108_50
private theorem hpT_g10_4_49 : buildWUTables 108 50 = (pB_g10_4_49, pT_g10_4_49) := rank_eq_108_50
private abbrev pB_g10_4_51 := baseRank_83_39
private abbrev pT_g10_4_51 := tailRank_83_39
private theorem hpT_g10_4_51 : buildWUTables 83 39 = (pB_g10_4_51, pT_g10_4_51) := rank_eq_83_39
private abbrev pB_g10_4_58 := baseRank_81_38
private abbrev pT_g10_4_58 := tailRank_81_38
private theorem hpT_g10_4_58 : buildWUTables 81 38 = (pB_g10_4_58, pT_g10_4_58) := rank_eq_81_38
private abbrev pB_g10_4_78 := baseRank_72_33
private abbrev pT_g10_4_78 := tailRank_72_33
private theorem hpT_g10_4_78 : buildWUTables 72 33 = (pB_g10_4_78, pT_g10_4_78) := rank_eq_72_33
private abbrev pB_g10_4_84 := baseRank_70_32
private abbrev pT_g10_4_84 := tailRank_70_32
private theorem hpT_g10_4_84 : buildWUTables 70 32 = (pB_g10_4_84, pT_g10_4_84) := rank_eq_70_32
private def pTbl_g10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_4_0, pT_g10_4_0)
  | 5 => (pB_g10_4_5, pT_g10_4_5)
  | 14 => (pB_g10_4_14, pT_g10_4_14)
  | 19 => (pB_g10_4_19, pT_g10_4_19)
  | 25 => (pB_g10_4_25, pT_g10_4_25)
  | 36 => (pB_g10_4_36, pT_g10_4_36)
  | 40 => (pB_g10_4_40, pT_g10_4_40)
  | 42 => (pB_g10_4_42, pT_g10_4_42)
  | 49 => (pB_g10_4_49, pT_g10_4_49)
  | 51 => (pB_g10_4_51, pT_g10_4_51)
  | 58 => (pB_g10_4_58, pT_g10_4_58)
  | 78 => (pB_g10_4_78, pT_g10_4_78)
  | 84 => (pB_g10_4_84, pT_g10_4_84)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_4_6_14 : statsWU 268 69 32 = (294063, 44344784, 13182444, 8065683274) := groupStats_268_69_32
private def ivs_g10_4_6 : List AQInterval := [⟨14, 225, 3, 762413, 3245231, 33165150048, 32470875692, 0⟩, ⟨14, 225, 2, 3245232, 6950000, 0, 0, 0⟩]
private def mask_g10_4_6 (i : Nat) : Bool := (i == 14)
private def pSt_g10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (294063, 44344784, 13182444, 8065683274)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_6 : checkProfileCanon true 6 10 4 ivs_g10_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_6) (mask := mask_g10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_14.symm)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_6_14.symm)
    (by decide +kernel)

private theorem hst_g10_4_7_14 : statsWU 267 69 32 = (292809, 44008712, 13125101, 7975615978) := groupStats_267_69_32
private def ivs_g10_4_7 : List AQInterval := [⟨14, 227, 3, 893484, 3378886, 20381114970, 19758736493, 0⟩, ⟨14, 226, 2, 3378887, 6950000, 0, 0, 0⟩]
private def mask_g10_4_7 (i : Nat) : Bool := (i == 14)
private def pSt_g10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (292809, 44008712, 13125101, 7975615978)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_7 : checkProfileCanon true 7 10 4 ivs_g10_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_7) (mask := mask_g10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_14.symm)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_7_14.symm)
    (by decide +kernel)

private theorem hst_g10_4_8_14 : statsWU 266 69 32 = (291555, 43673894, 13067758, 7886219572) := groupStats_266_69_32
private def ivs_g10_4_8 : List AQInterval := [⟨14, 229, 3, 1024555, 3497858, 8747219211, 8185869712, 0⟩, ⟨14, 227, 2, 3497859, 6950000, 0, 0, 0⟩]
private def mask_g10_4_8 (i : Nat) : Bool := (i == 14)
private def pSt_g10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291555, 43673894, 13067758, 7886219572)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_8 : checkProfileCanon true 8 10 4 ivs_g10_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_8) (mask := mask_g10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_14.symm)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_8_14.symm)
    (by decide +kernel)

private theorem hst_g10_4_9_14 : statsWU 265 69 32 = (290301, 43340330, 13010415, 7797491548) := groupStats_265_69_32
private def ivs_g10_4_9 : List AQInterval := [⟨14, 232, 3, 1155626, 3597706, 2439036672, 1884856070, 0⟩, ⟨14, 228, 2, 3597707, 6950000, 0, 0, 0⟩]
private def mask_g10_4_9 (i : Nat) : Bool := (i == 14)
private def pSt_g10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290301, 43340330, 13010415, 7797491548)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_9 : checkProfileCanon true 9 10 4 ivs_g10_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_9) (mask := mask_g10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_14.symm)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_9_14.symm)
    (by decide +kernel)

private theorem hst_g10_4_10_14 : statsWU 264 69 32 = (289047, 43008020, 12953072, 7709429398) := groupStats_264_69_32
private def ivs_g10_4_10 : List AQInterval := [⟨14, 235, 3, 1286697, 3629621, 0, 0, 0⟩, ⟨14, 229, 2, 3629622, 6950000, 0, 0, 0⟩]
private def mask_g10_4_10 (i : Nat) : Bool := (i == 14)
private def pSt_g10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (289047, 43008020, 12953072, 7709429398)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_10 : checkProfileCanon true 10 10 4 ivs_g10_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_10) (mask := mask_g10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_14.symm)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_10_14.symm)
    (by decide +kernel)

private theorem hst_g10_4_11_14 : statsWU 263 69 32 = (287793, 42676964, 12895729, 7622030614) := groupStats_263_69_32
private def ivs_g10_4_11 : List AQInterval := [⟨14, 238, 3, 1417768, 3548467, 0, 0, 0⟩, ⟨14, 230, 2, 3548468, 6950000, 0, 0, 0⟩]
private def mask_g10_4_11 (i : Nat) : Bool := (i == 14)
private def pSt_g10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287793, 42676964, 12895729, 7622030614)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_11 : checkProfileCanon true 11 10 4 ivs_g10_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_11) (mask := mask_g10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_14.symm)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_11_14.symm)
    (by decide +kernel)

private theorem hst_g10_4_12_14 : statsWU 262 69 32 = (286539, 42347162, 12838386, 7535292688) := groupStats_262_69_32
private def ivs_g10_4_12 : List AQInterval := [⟨14, 231, 3, 1548839, 3123699, 0, 0, 0⟩, ⟨14, 230, 2, 3123700, 6950000, 0, 0, 0⟩]
private def mask_g10_4_12 (i : Nat) : Bool := (i == 14)
private def pSt_g10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (286539, 42347162, 12838386, 7535292688)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_12 : checkProfileCanon true 12 10 4 ivs_g10_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_12) (mask := mask_g10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_14.symm)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_12_14.symm)
    (by decide +kernel)

private theorem hst_g10_4_13_5 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_39
private def ivs_g10_4_13 : List AQInterval := [⟨5, 244, 3, 1679910, 3231583, 44771552058, 43759088912, 0⟩, ⟨5, 241, 2, 3231584, 5989688, 79294676260, 78783906622, 0⟩, ⟨5, 252, 2, 5989689, 6950000, 0, 0, 0⟩]
private def mask_g10_4_13 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_13 : checkProfileCanon true 13 10 4 ivs_g10_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_13) (mask := mask_g10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_13_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_14_5 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_39
private def ivs_g10_4_14 : List AQInterval := [⟨5, 247, 3, 1810981, 3401796, 29908666105, 29059490969, 0⟩, ⟨5, 244, 2, 3401797, 6205727, 73625038115, 73111597039, 0⟩, ⟨5, 255, 2, 6205728, 6950000, 0, 0, 0⟩]
private def mask_g10_4_14 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_14 : checkProfileCanon true 14 10 4 ivs_g10_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_14) (mask := mask_g10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_14_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_15_5 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_39
private def ivs_g10_4_15 : List AQInterval := [⟨5, 250, 3, 1942052, 3544019, 17572833593, 16742084089, 0⟩, ⟨5, 246, 2, 3544020, 6361194, 65128910319, 64618268577, 0⟩, ⟨5, 257, 2, 6361195, 6950000, 0, 0, 0⟩]
private def mask_g10_4_15 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_15 : checkProfileCanon true 15 10 4 ivs_g10_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_15) (mask := mask_g10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_15_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_16_51 : statsWU 284 83 39 = (438300, 71061600, 23597140, 13752830100) := groupStats_284_83_39
private def ivs_g10_4_16 : List AQInterval := [⟨51, 258, 3, 2073123, 3335623, 70822965509, 67434346993, 0⟩, ⟨51, 249, 2, 3335624, 5378308, 149133383648, 148252218295, 0⟩, ⟨51, 259, 2, 5378309, 6950000, 0, 0, 0⟩]
private def mask_g10_4_16 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (438300, 71061600, 23597140, 13752830100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_16 : checkProfileCanon true 16 10 4 ivs_g10_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_16) (mask := mask_g10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_16_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_17_51 : statsWU 283 83 39 = (436500, 70550400, 23498000, 13607649300) := groupStats_283_83_39
private def ivs_g10_4_17 : List AQInterval := [⟨51, 263, 3, 2204194, 3624158, 52402852848, 50752717709, 0⟩, ⟨51, 255, 2, 3624159, 6029187, 114835982242, 114042570970, 0⟩, ⟨51, 264, 2, 6029188, 6950000, 0, 0, 0⟩]
private def mask_g10_4_17 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (436500, 70550400, 23498000, 13607649300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_17 : checkProfileCanon true 17 10 4 ivs_g10_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_17) (mask := mask_g10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_17_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_18_51 : statsWU 282 83 39 = (434700, 70041000, 23398860, 13463489100) := groupStats_282_83_39
private def ivs_g10_4_18 : List AQInterval := [⟨51, 266, 3, 2335265, 3808468, 34144540103, 33150739370, 0⟩, ⟨51, 258, 2, 3808469, 6317367, 97298571688, 96612150040, 0⟩, ⟨51, 267, 2, 6317368, 6950000, 0, 0, 0⟩]
private def mask_g10_4_18 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (434700, 70041000, 23398860, 13463489100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_18 : checkProfileCanon true 18 10 4 ivs_g10_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_18) (mask := mask_g10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_19_51 : statsWU 281 83 39 = (432900, 69533400, 23299720, 13320345900) := groupStats_281_83_39
private def ivs_g10_4_19 : List AQInterval := [⟨51, 269, 3, 2466336, 3956499, 19928595435, 18855094157, 0⟩, ⟨51, 260, 2, 3956500, 6511333, 81945433672, 81266987112, 0⟩, ⟨51, 269, 2, 6511334, 6950000, 0, 0, 0⟩]
private def mask_g10_4_19 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432900, 69533400, 23299720, 13320345900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_19 : checkProfileCanon true 19 10 4 ivs_g10_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_19) (mask := mask_g10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_20_51 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) := groupStats_280_83_39
private def ivs_g10_4_20 : List AQInterval := [⟨51, 271, 3, 2597407, 4084506, 2243344436, 1392234414, 0⟩, ⟨51, 262, 2, 4084507, 6665827, 74328864682, 73659010634, 0⟩, ⟨51, 271, 2, 6665828, 6950000, 0, 0, 0⟩]
private def mask_g10_4_20 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431100, 69027600, 23200580, 13178216100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_20 : checkProfileCanon true 20 10 4 ivs_g10_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_20) (mask := mask_g10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_21_51 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) := groupStats_279_83_39
private def ivs_g10_4_21 : List AQInterval := [⟨51, 275, 3, 2728478, 4140804, 0, 0, 0⟩, ⟨51, 262, 2, 4140805, 6668217, 66048222536, 65331463386, 0⟩, ⟨51, 271, 2, 6668218, 6950000, 0, 0, 0⟩]
private def mask_g10_4_21 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429300, 68523600, 23101440, 13037096100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_21 : checkProfileCanon true 21 10 4 ivs_g10_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_21) (mask := mask_g10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_22_51 : statsWU 278 83 39 = (427500, 68021400, 23002300, 12896982300) := groupStats_278_83_39
private def ivs_g10_4_22 : List AQInterval := [⟨51, 273, 3, 2859549, 3887377, 0, 0, 0⟩, ⟨51, 256, 2, 3887378, 5884225, 112547515475, 111585223584, 0⟩, ⟨51, 263, 2, 5884226, 6950000, 0, 0, 0⟩]
private def mask_g10_4_22 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (427500, 68021400, 23002300, 12896982300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_22 : checkProfileCanon true 22 10 4 ivs_g10_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_22) (mask := mask_g10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_22_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_23_36 : statsWU 282 90 43 = (502656, 81811312, 29303516, 15776595824) := groupStats_282_90_43
private def ivs_g10_4_23 : List AQInterval := [⟨36, 280, 3, 2990620, 4329116, 28950677772, 27700926173, 0⟩, ⟨36, 267, 2, 4329117, 6805467, 101712067116, 100832912630, 0⟩, ⟨36, 277, 2, 6805468, 6950000, 0, 0, 0⟩]
private def mask_g10_4_23 (i : Nat) : Bool := (i == 36)
private def pSt_g10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502656, 81811312, 29303516, 15776595824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_23 : checkProfileCanon true 23 10 4 ivs_g10_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_23) (mask := mask_g10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_36.symm)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_23_36.symm)
    (by decide +kernel)

private theorem hst_g10_4_24_36 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) := groupStats_281_90_43
private def ivs_g10_4_24 : List AQInterval := [⟨36, 283, 3, 3121691, 4495889, 9597604459, 8595927846, 0⟩, ⟨36, 266, 2, 4495890, 6950000, 32975060060, 32316331895, 0⟩]
private def mask_g10_4_24 (i : Nat) : Bool := (i == 36)
private def pSt_g10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500544, 81215728, 29177258, 15608641136)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_24 : checkProfileCanon true 24 10 4 ivs_g10_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_24) (mask := mask_g10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_36.symm)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_24_36.symm)
    (by decide +kernel)

private theorem hst_g10_4_25_36 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) := groupStats_280_90_43
private def ivs_g10_4_25 : List AQInterval := [⟨36, 286, 3, 3252762, 4557451, 0, 0, 0⟩, ⟨36, 267, 2, 4557452, 6950000, 34698759827, 34032430570, 0⟩]
private def mask_g10_4_25 (i : Nat) : Bool := (i == 36)
private def pSt_g10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498432, 80622256, 29051000, 15441875504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_25 : checkProfileCanon true 25 10 4 ivs_g10_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_25) (mask := mask_g10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_36.symm)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_25_36.symm)
    (by decide +kernel)

private theorem hst_g10_4_26_5 : statsWU 258 78 39 = (352000, 52058800, 17820400, 9165679600) := groupStats_258_78_39
private theorem hst_g10_4_26_36 : statsWU 279 90 43 = (496320, 80030896, 28924742, 15276294704) := groupStats_279_90_43
private def ivs_g10_4_26 : List AQInterval := [⟨36, 283, 3, 3383833, 3947187, 0, 0, 0⟩, ⟨5, 245, 2, 3947188, 5649836, 78927901272, 77751636477, 0⟩, ⟨5, 255, 2, 5649837, 6950000, 0, 0, 0⟩]
private def mask_g10_4_26 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (352000, 52058800, 17820400, 9165679600)
  | 36 => (496320, 80030896, 28924742, 15276294704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_26 : checkProfileCanon true 26 10 4 ivs_g10_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_26) (mask := mask_g10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_36.symm)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_26_5.symm | inr hi => subst hi; exact hst_g10_4_26_36.symm)
    (by decide +kernel)

private theorem hst_g10_4_27_5 : statsWU 257 78 39 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_39
private theorem hst_g10_4_27_36 : statsWU 278 90 43 = (494208, 79441648, 28798484, 15111894512) := groupStats_278_90_43
private theorem hst_g10_4_27_40 : statsWU 228 64 30 = (213745, 27688115, 8871425, 4297321525) := groupStats_228_64_30
private def ivs_g10_4_27 : List AQInterval := [⟨36, 286, 3, 3514904, 3733261, 0, 0, 0⟩, ⟨40, 225, 2, 3733262, 6043934, 5331033394, 5040647849, 0⟩, ⟨5, 256, 2, 6043935, 6950000, 0, 0, 0⟩]
private def mask_g10_4_27 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 40)))
private def pSt_g10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350400, 51646000, 17737460, 9059177200)
  | 36 => (494208, 79441648, 28798484, 15111894512)
  | 40 => (213745, 27688115, 8871425, 4297321525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_27 : checkProfileCanon true 27 10 4 ivs_g10_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_27) (mask := mask_g10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_4_36.symm | inr hi => subst hi; exact hpT_g10_4_40.symm)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_4_27_36.symm | inr hi => subst hi; exact hst_g10_4_27_40.symm)
    (by decide +kernel)

private theorem hst_g10_4_28_5 : statsWU 256 78 39 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_39
private theorem hst_g10_4_28_42 : statsWU 327 93 43 = (631686, 117543338, 38112118, 26162693524) := groupStats_327_93_43
private def ivs_g10_4_28 : List AQInterval := [⟨42, 325, 3, 3645975, 5668025, 26298439068, 24816681785, 0⟩, ⟨5, 256, 2, 5668026, 6950000, 0, 0, 0⟩]
private def mask_g10_4_28 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348800, 51234800, 17654520, 8953498800)
  | 42 => (631686, 117543338, 38112118, 26162693524)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_28 : checkProfileCanon true 28 10 4 ivs_g10_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_28) (mask := mask_g10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_42.symm)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_28_5.symm | inr hi => subst hi; exact hst_g10_4_28_42.symm)
    (by decide +kernel)

private theorem hst_g10_4_29_5 : statsWU 255 78 39 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_39
private theorem hst_g10_4_29_42 : statsWU 326 93 43 = (629442, 116809550, 37973716, 25922744848) := groupStats_326_93_43
private def ivs_g10_4_29 : List AQInterval := [⟨42, 327, 3, 3777046, 5783936, 5920016253, 4681298688, 0⟩, ⟨5, 257, 2, 5783937, 6950000, 0, 0, 0⟩]
private def mask_g10_4_29 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347200, 50825200, 17571580, 8848641200)
  | 42 => (629442, 116809550, 37973716, 25922744848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_29 : checkProfileCanon true 29 10 4 ivs_g10_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_29) (mask := mask_g10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_42.symm)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_29_5.symm | inr hi => subst hi; exact hst_g10_4_29_42.symm)
    (by decide +kernel)

private theorem hst_g10_4_30_5 : statsWU 254 78 39 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_39
private theorem hst_g10_4_30_42 : statsWU 325 93 43 = (627198, 116078006, 37835314, 25684261504) := groupStats_325_93_43
private def ivs_g10_4_30 : List AQInterval := [⟨42, 330, 3, 3908117, 5822691, 0, 0, 0⟩, ⟨5, 258, 2, 5822692, 6950000, 0, 0, 0⟩]
private def mask_g10_4_30 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345600, 50417200, 17488640, 8744601200)
  | 42 => (627198, 116078006, 37835314, 25684261504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_30 : checkProfileCanon true 30 10 4 ivs_g10_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_30) (mask := mask_g10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_42.symm)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_30_5.symm | inr hi => subst hi; exact hst_g10_4_30_42.symm)
    (by decide +kernel)

private theorem hst_g10_4_31_5 : statsWU 253 78 39 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_39
private theorem hst_g10_4_31_49 : statsWU 289 108 50 = (710124, 121023986, 49359636, 24100643674) := groupStats_289_108_50
private def ivs_g10_4_31 : List AQInterval := [⟨49, 308, 3, 4039188, 6154234, 24517196226, 23134134713, 0⟩, ⟨5, 258, 2, 6154235, 6950000, 0, 0, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 5) || ((i == 49))
private def pSt_g10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344000, 50010800, 17405700, 8641375600)
  | 49 => (710124, 121023986, 49359636, 24100643674)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_31 : checkProfileCanon true 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_49.symm)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_31_5.symm | inr hi => subst hi; exact hst_g10_4_31_49.symm)
    (by decide +kernel)

private theorem hst_g10_4_32_5 : statsWU 252 78 39 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_39
private theorem hst_g10_4_32_78 : statsWU 207 72 33 = (233920, 28265220, 10842940, 4018776540) := groupStats_207_72_33
private def ivs_g10_4_32 : List AQInterval := [⟨78, 224, 2, 4170259, 6455823, 8149900677, 7808129041, 0⟩, ⟨5, 259, 2, 6455824, 6950000, 0, 0, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 5) || ((i == 78))
private def pSt_g10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342400, 49606000, 17322760, 8538961200)
  | 78 => (233920, 28265220, 10842940, 4018776540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_32 : checkProfileCanon true 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_78.symm)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_32_5.symm | inr hi => subst hi; exact hst_g10_4_32_78.symm)
    (by decide +kernel)

private theorem hst_g10_4_33_5 : statsWU 251 78 39 = (340800, 49202800, 17239820, 8437354800) := groupStats_251_78_39
private theorem hst_g10_4_33_84 : statsWU 222 70 32 = (241956, 30951492, 10935056, 4698208944) := groupStats_222_70_32
private def ivs_g10_4_33 : List AQInterval := [⟨84, 236, 2, 4301330, 6591024, 7045243400, 6687256210, 0⟩, ⟨5, 260, 2, 6591025, 6950000, 0, 0, 0⟩]
private def mask_g10_4_33 (i : Nat) : Bool := (i == 5) || ((i == 84))
private def pSt_g10_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340800, 49202800, 17239820, 8437354800)
  | 84 => (241956, 30951492, 10935056, 4698208944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_33 : checkProfileCanon true 33 10 4 ivs_g10_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_33) (mask := mask_g10_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_84.symm)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_33_5.symm | inr hi => subst hi; exact hst_g10_4_33_84.symm)
    (by decide +kernel)

private theorem hst_g10_4_34_5 : statsWU 250 78 39 = (339200, 48801200, 17156880, 8336553200) := groupStats_250_78_39
private theorem hst_g10_4_34_25 : statsWU 205 78 36 = (265697, 32201840, 13309529, 4555698038) := groupStats_205_78_36
private def ivs_g10_4_34 : List AQInterval := [⟨25, 227, 2, 4432401, 6928781, 6633377559, 5815003792, 0⟩, ⟨5, 263, 2, 6928782, 6950000, 0, 0, 0⟩]
private def mask_g10_4_34 (i : Nat) : Bool := (i == 5) || ((i == 25))
private def pSt_g10_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339200, 48801200, 17156880, 8336553200)
  | 25 => (265697, 32201840, 13309529, 4555698038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_34 : checkProfileCanon true 34 10 4 ivs_g10_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_34) (mask := mask_g10_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_25.symm)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_34_5.symm | inr hi => subst hi; exact hst_g10_4_34_25.symm)
    (by decide +kernel)

private theorem hst_g10_4_35_5 : statsWU 249 78 39 = (337600, 48401200, 17073940, 8236553200) := groupStats_249_78_39
private theorem hst_g10_4_35_19 : statsWU 232 74 34 = (281260, 37655835, 13441330, 5975771935) := groupStats_232_74_34
private def ivs_g10_4_35 : List AQInterval := [⟨19, 247, 2, 4563472, 6932923, 21150245861, 20470895896, 0⟩, ⟨5, 263, 2, 6932924, 6950000, 0, 0, 0⟩]
private def mask_g10_4_35 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337600, 48401200, 17073940, 8236553200)
  | 19 => (281260, 37655835, 13441330, 5975771935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_35 : checkProfileCanon true 35 10 4 ivs_g10_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_35) (mask := mask_g10_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_19.symm)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_35_5.symm | inr hi => subst hi; exact hst_g10_4_35_19.symm)
    (by decide +kernel)

private theorem hst_g10_4_36_19 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) := groupStats_231_74_34
private def ivs_g10_4_36 : List AQInterval := [⟨19, 245, 2, 4694543, 6950000, 4596712205, 4197242547, 0⟩]
private def mask_g10_4_36 (i : Nat) : Bool := (i == 19)
private def pSt_g10_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (279825, 37322915, 13370980, 5898534495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_36 : checkProfileCanon true 36 10 4 ivs_g10_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_36) (mask := mask_g10_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_19.symm)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_36_19.symm)
    (by decide +kernel)

private theorem hst_g10_4_37_5 : statsWU 247 78 39 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_39
private theorem hst_g10_4_37_58 : statsWU 237 81 38 = (338910, 46776730, 17719780, 7606390220) := groupStats_237_81_38
private def ivs_g10_4_37 : List AQInterval := [⟨58, 257, 2, 4825614, 6122037, 35813054518, 35017550226, 0⟩, ⟨5, 263, 2, 6122038, 6950000, 0, 0, 0⟩]
private def mask_g10_4_37 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g10_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 47606000, 16908060, 8038945200)
  | 58 => (338910, 46776730, 17719780, 7606390220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_37 : checkProfileCanon true 37 10 4 ivs_g10_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_37) (mask := mask_g10_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_5.symm | inr hi => subst hi; exact hpT_g10_4_58.symm)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_37_5.symm | inr hi => subst hi; exact hst_g10_4_37_58.symm)
    (by decide +kernel)

private theorem hst_g10_4_38_5 : statsWU 246 78 39 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_39
private def ivs_g10_4_38 : List AQInterval := [⟨5, 262, 2, 4956685, 6526126, 28881415966, 27405175694, 0⟩, ⟨5, 264, 2, 6526127, 6950000, 0, 0, 0⟩]
private def mask_g10_4_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_38 : checkProfileCanon true 38 10 4 ivs_g10_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_38) (mask := mask_g10_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_39_5 : statsWU 245 78 39 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_39
private def ivs_g10_4_39 : List AQInterval := [⟨5, 265, 2, 5087756, 6850353, 11471626719, 10706552420, 0⟩, ⟨5, 265, 2, 6850354, 6950000, 0, 0, 0⟩]
private def mask_g10_4_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_39 : checkProfileCanon true 39 10 4 ivs_g10_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_39) (mask := mask_g10_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_40_5 : statsWU 244 78 39 = (329600, 46425200, 16659240, 7748465200) := groupStats_244_78_39
private def ivs_g10_4_40 : List AQInterval := [⟨5, 266, 2, 5218827, 6950000, 0, 0, 0⟩]
private def mask_g10_4_40 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329600, 46425200, 16659240, 7748465200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_40 : checkProfileCanon true 40 10 4 ivs_g10_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_40) (mask := mask_g10_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_40_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_41_5 : statsWU 243 78 39 = (328000, 46034800, 16576300, 7653207600) := groupStats_243_78_39
private def ivs_g10_4_41 : List AQInterval := [⟨5, 268, 2, 5349898, 6950000, 0, 0, 0⟩]
private def mask_g10_4_41 (i : Nat) : Bool := (i == 5)
private def pSt_g10_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328000, 46034800, 16576300, 7653207600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_41 : checkProfileCanon true 41 10 4 ivs_g10_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_41) (mask := mask_g10_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_5.symm)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_41_5.symm)
    (by decide +kernel)

private theorem hst_g10_4_42_51 : statsWU 258 83 39 = (391500, 58355400, 21019500, 10300464300) := groupStats_258_83_39
private def ivs_g10_4_42 : List AQInterval := [⟨51, 276, 2, 5480969, 6950000, 21354046725, 20685567522, 0⟩]
private def mask_g10_4_42 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391500, 58355400, 21019500, 10300464300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_42 : checkProfileCanon true 42 10 4 ivs_g10_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_42) (mask := mask_g10_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_42_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_43_51 : statsWU 257 83 39 = (389700, 57891000, 20920360, 10180649100) := groupStats_257_83_39
private def ivs_g10_4_43 : List AQInterval := [⟨51, 276, 2, 5612040, 6950000, 4892342075, 4192351217, 0⟩]
private def mask_g10_4_43 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389700, 57891000, 20920360, 10180649100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_43 : checkProfileCanon true 43 10 4 ivs_g10_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_43) (mask := mask_g10_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_43_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_44_51 : statsWU 256 83 39 = (387900, 57428400, 20821220, 10061760900) := groupStats_256_83_39
private def ivs_g10_4_44 : List AQInterval := [⟨51, 277, 2, 5743111, 6950000, 0, 0, 0⟩]
private def mask_g10_4_44 (i : Nat) : Bool := (i == 51)
private def pSt_g10_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387900, 57428400, 20821220, 10061760900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_44 : checkProfileCanon true 44 10 4 ivs_g10_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_44) (mask := mask_g10_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_51.symm)
    (by intro i hi; unfold mask_g10_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_44_51.symm)
    (by decide +kernel)

private theorem hst_g10_4_45_0 : statsWU 146 61 28 = (114869, 10055228, 4474758, 1019598936) := groupStats_146_61_28
private def ivs_g10_4_45 : List AQInterval := [⟨0, 169, 1, 5874182, 6950000, 21416012016, 20861948038, 0⟩]
private def mask_g10_4_45 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114869, 10055228, 4474758, 1019598936)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_45 : checkProfileCanon true 45 10 4 ivs_g10_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_45) (mask := mask_g10_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_45_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_46_0 : statsWU 145 61 28 = (113883, 9911272, 4434941, 998581360) := groupStats_145_61_28
private def ivs_g10_4_46 : List AQInterval := [⟨0, 167, 1, 6005253, 6950000, 11043741390, 10946077767, 0⟩]
private def mask_g10_4_46 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113883, 9911272, 4434941, 998581360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_46 : checkProfileCanon true 46 10 4 ivs_g10_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_46) (mask := mask_g10_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_46_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_47_0 : statsWU 144 61 28 = (112897, 9768302, 4395124, 977850710) := groupStats_144_61_28
private def ivs_g10_4_47 : List AQInterval := [⟨0, 166, 1, 6136324, 6950000, 6112041274, 6074946287, 0⟩]
private def mask_g10_4_47 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112897, 9768302, 4395124, 977850710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_47 : checkProfileCanon true 47 10 4 ivs_g10_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_47) (mask := mask_g10_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_47_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_48_0 : statsWU 143 61 28 = (111911, 9626318, 4355307, 957405014) := groupStats_143_61_28
private def ivs_g10_4_48 : List AQInterval := [⟨0, 166, 1, 6267395, 6950000, 0, 0, 0⟩]
private def mask_g10_4_48 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111911, 9626318, 4355307, 957405014)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_48 : checkProfileCanon true 48 10 4 ivs_g10_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_48) (mask := mask_g10_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_48_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_49_0 : statsWU 142 61 28 = (110925, 9485320, 4315490, 937242300) := groupStats_142_61_28
private def ivs_g10_4_49 : List AQInterval := [⟨0, 166, 1, 6398466, 6950000, 0, 0, 0⟩]
private def mask_g10_4_49 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110925, 9485320, 4315490, 937242300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_49 : checkProfileCanon true 49 10 4 ivs_g10_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_49) (mask := mask_g10_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_49_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_50_0 : statsWU 141 61 28 = (109939, 9345308, 4275673, 917360596) := groupStats_141_61_28
private def ivs_g10_4_50 : List AQInterval := [⟨0, 166, 1, 6529537, 6950000, 0, 0, 0⟩]
private def mask_g10_4_50 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (109939, 9345308, 4275673, 917360596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_50 : checkProfileCanon true 50 10 4 ivs_g10_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_50) (mask := mask_g10_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_50_0.symm)
    (by decide +kernel)

theorem groupHi_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g10_4_6, hpr_g10_4_6⟩
  | 7 => exact ⟨ivs_g10_4_7, hpr_g10_4_7⟩
  | 8 => exact ⟨ivs_g10_4_8, hpr_g10_4_8⟩
  | 9 => exact ⟨ivs_g10_4_9, hpr_g10_4_9⟩
  | 10 => exact ⟨ivs_g10_4_10, hpr_g10_4_10⟩
  | 11 => exact ⟨ivs_g10_4_11, hpr_g10_4_11⟩
  | 12 => exact ⟨ivs_g10_4_12, hpr_g10_4_12⟩
  | 13 => exact ⟨ivs_g10_4_13, hpr_g10_4_13⟩
  | 14 => exact ⟨ivs_g10_4_14, hpr_g10_4_14⟩
  | 15 => exact ⟨ivs_g10_4_15, hpr_g10_4_15⟩
  | 16 => exact ⟨ivs_g10_4_16, hpr_g10_4_16⟩
  | 17 => exact ⟨ivs_g10_4_17, hpr_g10_4_17⟩
  | 18 => exact ⟨ivs_g10_4_18, hpr_g10_4_18⟩
  | 19 => exact ⟨ivs_g10_4_19, hpr_g10_4_19⟩
  | 20 => exact ⟨ivs_g10_4_20, hpr_g10_4_20⟩
  | 21 => exact ⟨ivs_g10_4_21, hpr_g10_4_21⟩
  | 22 => exact ⟨ivs_g10_4_22, hpr_g10_4_22⟩
  | 23 => exact ⟨ivs_g10_4_23, hpr_g10_4_23⟩
  | 24 => exact ⟨ivs_g10_4_24, hpr_g10_4_24⟩
  | 25 => exact ⟨ivs_g10_4_25, hpr_g10_4_25⟩
  | 26 => exact ⟨ivs_g10_4_26, hpr_g10_4_26⟩
  | 27 => exact ⟨ivs_g10_4_27, hpr_g10_4_27⟩
  | 28 => exact ⟨ivs_g10_4_28, hpr_g10_4_28⟩
  | 29 => exact ⟨ivs_g10_4_29, hpr_g10_4_29⟩
  | 30 => exact ⟨ivs_g10_4_30, hpr_g10_4_30⟩
  | 31 => exact ⟨ivs_g10_4_31, hpr_g10_4_31⟩
  | 32 => exact ⟨ivs_g10_4_32, hpr_g10_4_32⟩
  | 33 => exact ⟨ivs_g10_4_33, hpr_g10_4_33⟩
  | 34 => exact ⟨ivs_g10_4_34, hpr_g10_4_34⟩
  | 35 => exact ⟨ivs_g10_4_35, hpr_g10_4_35⟩
  | 36 => exact ⟨ivs_g10_4_36, hpr_g10_4_36⟩
  | 37 => exact ⟨ivs_g10_4_37, hpr_g10_4_37⟩
  | 38 => exact ⟨ivs_g10_4_38, hpr_g10_4_38⟩
  | 39 => exact ⟨ivs_g10_4_39, hpr_g10_4_39⟩
  | 40 => exact ⟨ivs_g10_4_40, hpr_g10_4_40⟩
  | 41 => exact ⟨ivs_g10_4_41, hpr_g10_4_41⟩
  | 42 => exact ⟨ivs_g10_4_42, hpr_g10_4_42⟩
  | 43 => exact ⟨ivs_g10_4_43, hpr_g10_4_43⟩
  | 44 => exact ⟨ivs_g10_4_44, hpr_g10_4_44⟩
  | 45 => exact ⟨ivs_g10_4_45, hpr_g10_4_45⟩
  | 46 => exact ⟨ivs_g10_4_46, hpr_g10_4_46⟩
  | 47 => exact ⟨ivs_g10_4_47, hpr_g10_4_47⟩
  | 48 => exact ⟨ivs_g10_4_48, hpr_g10_4_48⟩
  | 49 => exact ⟨ivs_g10_4_49, hpr_g10_4_49⟩
  | 50 => exact ⟨ivs_g10_4_50, hpr_g10_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
