import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g8_4_0 := baseRank_63_28
private abbrev pT_g8_4_0 := tailRank_63_28
private theorem hpT_g8_4_0 : buildWUTables 63 28 = (pB_g8_4_0, pT_g8_4_0) := rank_eq_63_28
private abbrev pB_g8_4_5 := baseRank_80_39
private abbrev pT_g8_4_5 := tailRank_80_39
private theorem hpT_g8_4_5 : buildWUTables 80 39 = (pB_g8_4_5, pT_g8_4_5) := rank_eq_80_39
private abbrev pB_g8_4_13 := baseRank_72_32
private abbrev pT_g8_4_13 := tailRank_72_32
private theorem hpT_g8_4_13 : buildWUTables 72 32 = (pB_g8_4_13, pT_g8_4_13) := rank_eq_72_32
private abbrev pB_g8_4_14 := baseRank_71_32
private abbrev pT_g8_4_14 := tailRank_71_32
private theorem hpT_g8_4_14 : buildWUTables 71 32 = (pB_g8_4_14, pT_g8_4_14) := rank_eq_71_32
private abbrev pB_g8_4_19 := baseRank_76_34
private abbrev pT_g8_4_19 := tailRank_76_34
private theorem hpT_g8_4_19 : buildWUTables 76 34 = (pB_g8_4_19, pT_g8_4_19) := rank_eq_76_34
private abbrev pB_g8_4_20 := baseRank_75_34
private abbrev pT_g8_4_20 := tailRank_75_34
private theorem hpT_g8_4_20 : buildWUTables 75 34 = (pB_g8_4_20, pT_g8_4_20) := rank_eq_75_34
private abbrev pB_g8_4_36 := baseRank_92_43
private abbrev pT_g8_4_36 := tailRank_92_43
private theorem hpT_g8_4_36 : buildWUTables 92 43 = (pB_g8_4_36, pT_g8_4_36) := rank_eq_92_43
private abbrev pB_g8_4_51 := baseRank_85_39
private abbrev pT_g8_4_51 := tailRank_85_39
private theorem hpT_g8_4_51 : buildWUTables 85 39 = (pB_g8_4_51, pT_g8_4_51) := rank_eq_85_39
private abbrev pB_g8_4_54 := baseRank_83_39
private abbrev pT_g8_4_54 := tailRank_83_39
private theorem hpT_g8_4_54 : buildWUTables 83 39 = (pB_g8_4_54, pT_g8_4_54) := rank_eq_83_39
private abbrev pB_g8_4_58 := baseRank_83_38
private abbrev pT_g8_4_58 := tailRank_83_38
private theorem hpT_g8_4_58 : buildWUTables 83 38 = (pB_g8_4_58, pT_g8_4_58) := rank_eq_83_38
private abbrev pB_g8_4_82 := baseRank_73_34
private abbrev pT_g8_4_82 := tailRank_73_34
private theorem hpT_g8_4_82 : buildWUTables 73 34 = (pB_g8_4_82, pT_g8_4_82) := rank_eq_73_34
private def pTbl_g8_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_4_0, pT_g8_4_0)
  | 5 => (pB_g8_4_5, pT_g8_4_5)
  | 13 => (pB_g8_4_13, pT_g8_4_13)
  | 14 => (pB_g8_4_14, pT_g8_4_14)
  | 19 => (pB_g8_4_19, pT_g8_4_19)
  | 20 => (pB_g8_4_20, pT_g8_4_20)
  | 36 => (pB_g8_4_36, pT_g8_4_36)
  | 51 => (pB_g8_4_51, pT_g8_4_51)
  | 54 => (pB_g8_4_54, pT_g8_4_54)
  | 58 => (pB_g8_4_58, pT_g8_4_58)
  | 82 => (pB_g8_4_82, pT_g8_4_82)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_4_4_14 : statsWU 270 71 32 = (310860, 47336080, 14304488, 8679487300) := groupStats_270_71_32
private def ivs_g8_4_4 : List AQInterval := [⟨14, 225, 4, 507131, 2445433, 24298510989, 23441903326, 0⟩, ⟨14, 212, 2, 2445434, 6950000, 0, 0, 0⟩]
private def mask_g8_4_4 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (310860, 47336080, 14304488, 8679487300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_4 : checkProfileCanon true 4 8 4 ivs_g8_4_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_4) (mask := mask_g8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_4_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_5_14 : statsWU 269 71 32 = (309540, 46979680, 14242492, 8583259300) := groupStats_269_71_32
private def ivs_g8_4_5 : List AQInterval := [⟨14, 228, 4, 638202, 2567089, 10105669529, 9360563849, 0⟩, ⟨14, 213, 2, 2567090, 6950000, 0, 0, 0⟩]
private def mask_g8_4_5 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (309540, 46979680, 14242492, 8583259300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_5 : checkProfileCanon true 5 8 4 ivs_g8_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_5) (mask := mask_g8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_5_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_6_14 : statsWU 268 71 32 = (308220, 46624600, 14180496, 8487742780) := groupStats_268_71_32
private def ivs_g8_4_6 : List AQInterval := [⟨14, 231, 4, 769273, 2644493, 0, 0, 0⟩, ⟨14, 214, 2, 2644494, 6950000, 0, 0, 0⟩]
private def mask_g8_4_6 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (308220, 46624600, 14180496, 8487742780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_6 : checkProfileCanon true 6 8 4 ivs_g8_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_6) (mask := mask_g8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_6_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_7_14 : statsWU 267 71 32 = (306900, 46270840, 14118500, 8392935100) := groupStats_267_71_32
private def ivs_g8_4_7 : List AQInterval := [⟨14, 236, 4, 900344, 2607373, 363245863, 0, 0⟩, ⟨14, 216, 2, 2607374, 6950000, 0, 0, 0⟩]
private def mask_g8_4_7 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (306900, 46270840, 14118500, 8392935100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_7 : checkProfileCanon true 7 8 4 ivs_g8_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_7) (mask := mask_g8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_7_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_8_14 : statsWU 266 71 32 = (305580, 45918400, 14056504, 8298833620) := groupStats_266_71_32
private def ivs_g8_4_8 : List AQInterval := [⟨14, 227, 4, 1031415, 2008174, 0, 0, 0⟩, ⟨14, 234, 3, 2008175, 4483395, 23041893082, 22429491976, 0⟩, ⟨14, 228, 2, 4483396, 6950000, 0, 0, 0⟩]
private def mask_g8_4_8 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (305580, 45918400, 14056504, 8298833620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_8 : checkProfileCanon true 8 8 4 ivs_g8_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_8) (mask := mask_g8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_8_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_9_5 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) := groupStats_275_80_39
private def ivs_g8_4_9 : List AQInterval := [⟨5, 240, 4, 1162486, 2266757, 55716258107, 52967383936, 0⟩, ⟨5, 244, 3, 2266758, 4001756, 65750678403, 64859870885, 0⟩, ⟨5, 234, 2, 4001757, 6950000, 0, 0, 0⟩]
private def mask_g8_4_9 (i : Nat) : Bool := (i == 5)
private def pSt_g8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396480, 62210260, 20604120, 11656752940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_9 : checkProfileCanon true 9 8 4 ivs_g8_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_9) (mask := mask_g8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_5.symm)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_9_5.symm)
    (by decide +kernel)

private theorem hst_g8_4_10_5 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private def ivs_g8_4_10 : List AQInterval := [⟨5, 245, 4, 1293557, 2475795, 36574021312, 34826077066, 0⟩, ⟨5, 225, 2, 2475796, 4678426, 215382189913, 214601803592, 0⟩, ⟨5, 238, 2, 4678427, 6950000, 0, 0, 0⟩]
private def mask_g8_4_10 (i : Nat) : Bool := (i == 5)
private def pSt_g8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_10 : checkProfileCanon true 10 8 4 ivs_g8_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_10) (mask := mask_g8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_5.symm)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_10_5.symm)
    (by decide +kernel)

private theorem hst_g8_4_11_5 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) := groupStats_273_80_39
private def ivs_g8_4_11 : List AQInterval := [⟨5, 248, 4, 1424628, 2626795, 14550093918, 13293137553, 0⟩, ⟨5, 227, 2, 2626796, 4876666, 200368223430, 199796507843, 0⟩, ⟨5, 240, 2, 4876667, 6950000, 0, 0, 0⟩]
private def mask_g8_4_11 (i : Nat) : Bool := (i == 5)
private def pSt_g8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393120, 61287940, 20425520, 11403575260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_11 : checkProfileCanon true 11 8 4 ivs_g8_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_11) (mask := mask_g8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_5.symm)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_11_5.symm)
    (by decide +kernel)

private theorem hst_g8_4_12_51 : statsWU 288 85 39 = (463420, 76281940, 25507920, 14976318760) := groupStats_288_85_39
private def ivs_g8_4_12 : List AQInterval := [⟨51, 261, 4, 1555699, 2627133, 57266865162, 55016053855, 0⟩, ⟨51, 261, 3, 2627134, 4250504, 75940660296, 74794019973, 0⟩, ⟨51, 247, 2, 4250505, 6950000, 0, 0, 0⟩]
private def mask_g8_4_12 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (463420, 76281940, 25507920, 14976318760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_12 : checkProfileCanon true 12 8 4 ivs_g8_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_12) (mask := mask_g8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_12_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_13_51 : statsWU 287 85 39 = (461540, 75740500, 25402020, 14820384040) := groupStats_287_85_39
private def ivs_g8_4_13 : List AQInterval := [⟨51, 265, 4, 1686770, 2810823, 33600258707, 32236253471, 0⟩, ⟨51, 265, 3, 2810824, 4517434, 48820671266, 47758597849, 0⟩, ⟨51, 248, 2, 4517435, 6950000, 0, 0, 0⟩]
private def mask_g8_4_13 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (461540, 75740500, 25402020, 14820384040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_13 : checkProfileCanon true 13 8 4 ivs_g8_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_13) (mask := mask_g8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_13_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_14_51 : statsWU 286 85 39 = (459660, 75200940, 25296120, 14665530320) := groupStats_286_85_39
private def ivs_g8_4_14 : List AQInterval := [⟨51, 268, 4, 1817841, 2951759, 10412027931, 9278188233, 0⟩, ⟨51, 268, 3, 2951760, 4686693, 34561819691, 33533695450, 0⟩, ⟨51, 249, 2, 4686694, 6950000, 0, 0, 0⟩]
private def mask_g8_4_14 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (459660, 75200940, 25296120, 14665530320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_14 : checkProfileCanon true 14 8 4 ivs_g8_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_14) (mask := mask_g8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_14_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_15_51 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) := groupStats_285_85_39
private def ivs_g8_4_15 : List AQInterval := [⟨51, 272, 4, 1948912, 3035813, 0, 0, 0⟩, ⟨51, 270, 3, 3035814, 4761348, 34205896515, 33120452378, 0⟩, ⟨51, 250, 2, 4761349, 6950000, 0, 0, 0⟩]
private def mask_g8_4_15 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (457780, 74663260, 25190220, 14511753840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_15 : checkProfileCanon true 15 8 4 ivs_g8_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_15) (mask := mask_g8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_16_51 : statsWU 284 85 39 = (455900, 74127460, 25084320, 14359050840) := groupStats_284_85_39
private def ivs_g8_4_16 : List AQInterval := [⟨51, 269, 4, 2079983, 2613650, 0, 0, 0⟩, ⟨51, 254, 3, 2613651, 3586803, 99270809828, 95604766092, 0⟩, ⟨51, 254, 2, 3586804, 6321992, 172842354372, 172279714286, 0⟩, ⟨51, 267, 2, 6321993, 6950000, 0, 0, 0⟩]
private def mask_g8_4_16 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (455900, 74127460, 25084320, 14359050840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_16 : checkProfileCanon true 16 8 4 ivs_g8_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_16) (mask := mask_g8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_16_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_17_36 : statsWU 288 92 43 = (534600, 88871750, 31824430, 17503060850) := groupStats_288_92_43
private def ivs_g8_4_17 : List AQInterval := [⟨36, 278, 4, 2211054, 3088520, 40536133650, 38533598859, 0⟩, ⟨36, 272, 3, 3088521, 4635253, 85186010184, 83729034619, 0⟩, ⟨36, 254, 2, 4635254, 6950000, 0, 0, 0⟩]
private def mask_g8_4_17 (i : Nat) : Bool := (i == 36)
private def pSt_g8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (534600, 88871750, 31824430, 17503060850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_17 : checkProfileCanon true 17 8 4 ivs_g8_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_17) (mask := mask_g8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_17_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_18_36 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) := groupStats_287_92_43
private def ivs_g8_4_18 : List AQInterval := [⟨36, 282, 4, 2342125, 3305137, 10061589830, 8716786902, 0⟩, ⟨36, 278, 3, 3305138, 4982166, 65227366330, 63672086929, 0⟩, ⟨36, 256, 2, 4982167, 6950000, 0, 0, 0⟩]
private def mask_g8_4_18 (i : Nat) : Bool := (i == 36)
private def pSt_g8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (532400, 88238150, 31690120, 17320584050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_18 : checkProfileCanon true 18 8 4 ivs_g8_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_18) (mask := mask_g8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_18_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_19_5 : statsWU 265 80 39 = (379680, 57665860, 19711120, 10427354140) := groupStats_265_80_39
private theorem hst_g8_4_19_36 : statsWU 286 92 43 = (530200, 87606750, 31555810, 17139372250) := groupStats_286_92_43
private def ivs_g8_4_19 : List AQInterval := [⟨36, 282, 4, 2473196, 2833841, 0, 0, 0⟩, ⟨5, 252, 3, 2833842, 4107323, 39857998867, 38786560519, 0⟩, ⟨5, 245, 2, 4107324, 6950000, 0, 0, 0⟩]
private def mask_g8_4_19 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379680, 57665860, 19711120, 10427354140)
  | 36 => (530200, 87606750, 31555810, 17139372250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_19 : checkProfileCanon true 19 8 4 ivs_g8_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_19) (mask := mask_g8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_19_5.symm | inr hi => subst hi; exact hst_g8_4_19_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_20_14 : statsWU 254 71 32 = (289740, 41792080, 13312552, 7223738500) := groupStats_254_71_32
private def ivs_g8_4_20 : List AQInterval := [⟨14, 245, 3, 2604267, 4090232, 18889565208, 17946893711, 0⟩, ⟨14, 228, 2, 4090233, 6950000, 0, 0, 0⟩]
private def mask_g8_4_20 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (289740, 41792080, 13312552, 7223738500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_20 : checkProfileCanon true 20 8 4 ivs_g8_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_20) (mask := mask_g8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_20_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_21_14 : statsWU 253 71 32 = (288420, 41456800, 13250556, 7138577380) := groupStats_253_71_32
private def ivs_g8_4_21 : List AQInterval := [⟨14, 247, 3, 2735338, 4179484, 7288656934, 6734740561, 0⟩, ⟨14, 229, 2, 4179485, 6950000, 0, 0, 0⟩]
private def mask_g8_4_21 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (288420, 41456800, 13250556, 7138577380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_21 : checkProfileCanon true 21 8 4 ivs_g8_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_21) (mask := mask_g8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_21_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_22_5 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) := groupStats_262_80_39
private theorem hst_g8_4_22_82 : statsWU 247 73 34 = (296100, 41807500, 14001890, 7041442800) := groupStats_247_73_34
private def ivs_g8_4_22 : List AQInterval := [⟨82, 246, 3, 2866409, 4464347, 1095162157, 515411789, 0⟩, ⟨5, 247, 2, 4464348, 6950000, 0, 0, 0⟩]
private def mask_g8_4_22 (i : Nat) : Bool := (i == 5) || ((i == 82))
private def pSt_g8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374640, 56335300, 19443220, 10076082940)
  | 82 => (296100, 41807500, 14001890, 7041442800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_22 : checkProfileCanon true 22 8 4 ivs_g8_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_22) (mask := mask_g8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_82.symm)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_22_5.symm | inr hi => subst hi; exact hst_g8_4_22_82.symm)
    (by decide +kernel)

private theorem hst_g8_4_23_5 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) := groupStats_261_80_39
private theorem hst_g8_4_23_19 : statsWU 244 76 34 = (311535, 43733795, 15271165, 7291566975) := groupStats_244_76_34
private def ivs_g8_4_23 : List AQInterval := [⟨19, 247, 3, 2997480, 4621039, 1061041202, 411594600, 0⟩, ⟨5, 247, 2, 4621040, 6950000, 0, 0, 0⟩]
private def mask_g8_4_23 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372960, 55895140, 19353920, 9960761020)
  | 19 => (311535, 43733795, 15271165, 7291566975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_23 : checkProfileCanon true 23 8 4 ivs_g8_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_23) (mask := mask_g8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_19.symm)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_23_5.symm | inr hi => subst hi; exact hst_g8_4_23_19.symm)
    (by decide +kernel)

private theorem hst_g8_4_24_5 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) := groupStats_260_80_39
private theorem hst_g8_4_24_19 : statsWU 243 76 34 = (310030, 43366575, 15195530, 7201965295) := groupStats_243_76_34
private theorem hst_g8_4_24_54 : statsWU 250 83 39 = (377100, 54690600, 20226380, 9367697100) := groupStats_250_83_39
private def ivs_g8_4_24 : List AQInterval := [⟨19, 250, 3, 3128551, 3244628, 0, 0, 0⟩, ⟨54, 256, 3, 3244629, 4608001, 22355772236, 21355129564, 0⟩, ⟨5, 248, 2, 4608002, 6950000, 0, 0, 0⟩]
private def mask_g8_4_24 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 54)))
private def pSt_g8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371280, 55456660, 19264620, 9846317740)
  | 19 => (310030, 43366575, 15195530, 7201965295)
  | 54 => (377100, 54690600, 20226380, 9367697100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_24 : checkProfileCanon true 24 8 4 ivs_g8_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_24) (mask := mask_g8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_24_19.symm | inr hi => subst hi; exact hst_g8_4_24_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_25_5 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) := groupStats_259_80_39
private def ivs_g8_4_25 : List AQInterval := [⟨5, 263, 3, 3259622, 4360742, 20637098079, 19619341504, 0⟩, ⟨5, 250, 2, 4360743, 6794437, 71077566156, 70472593187, 0⟩, ⟨5, 261, 2, 6794438, 6950000, 0, 0, 0⟩]
private def mask_g8_4_25 (i : Nat) : Bool := (i == 5)
private def pSt_g8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 55019860, 19175320, 9732749740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_25 : checkProfileCanon true 25 8 4 ivs_g8_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_25) (mask := mask_g8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_5.symm)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_25_5.symm)
    (by decide +kernel)

private theorem hst_g8_4_26_5 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) := groupStats_258_80_39
private def ivs_g8_4_26 : List AQInterval := [⟨5, 266, 3, 3390693, 4540711, 4049343476, 3320041497, 0⟩, ⟨5, 249, 2, 4540712, 6950000, 15151741440, 14702454797, 0⟩]
private def mask_g8_4_26 (i : Nat) : Bool := (i == 5)
private def pSt_g8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367920, 54584740, 19086020, 9620053660)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_26 : checkProfileCanon true 26 8 4 ivs_g8_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_26) (mask := mask_g8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_5.symm)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_26_5.symm)
    (by decide +kernel)

private theorem hst_g8_4_27_5 : statsWU 257 80 39 = (366240, 54151300, 18996720, 9508226140) := groupStats_257_80_39
private def ivs_g8_4_27 : List AQInterval := [⟨5, 269, 3, 3521764, 4552999, 0, 0, 0⟩, ⟨5, 251, 2, 4553000, 6950000, 40750126954, 40248635426, 0⟩]
private def mask_g8_4_27 (i : Nat) : Bool := (i == 5)
private def pSt_g8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366240, 54151300, 18996720, 9508226140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_27 : checkProfileCanon true 27 8 4 ivs_g8_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_27) (mask := mask_g8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_5.symm)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_27_5.symm)
    (by decide +kernel)

private theorem hst_g8_4_28_51 : statsWU 272 85 39 = (433340, 67844500, 23813520, 12608977640) := groupStats_272_85_39
private def ivs_g8_4_28 : List AQInterval := [⟨51, 282, 3, 3652835, 4746270, 28177740314, 26848810474, 0⟩, ⟨51, 263, 2, 4746271, 6950000, 59509274579, 58892097840, 0⟩]
private def mask_g8_4_28 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (433340, 67844500, 23813520, 12608977640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_28 : checkProfileCanon true 28 8 4 ivs_g8_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_28) (mask := mask_g8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_28_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_29_51 : statsWU 271 85 39 = (431460, 67333140, 23707620, 12469887720) := groupStats_271_85_39
private def ivs_g8_4_29 : List AQInterval := [⟨51, 285, 3, 3783906, 4935983, 8395088374, 7525044193, 0⟩, ⟨51, 261, 2, 4935984, 6950000, 0, 0, 0⟩]
private def mask_g8_4_29 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (431460, 67333140, 23707620, 12469887720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_29 : checkProfileCanon true 29 8 4 ivs_g8_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_29) (mask := mask_g8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_29_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_30_51 : statsWU 270 85 39 = (429580, 66823660, 23601720, 12331818640) := groupStats_270_85_39
private def ivs_g8_4_30 : List AQInterval := [⟨51, 288, 3, 3914977, 5018920, 0, 0, 0⟩, ⟨51, 262, 2, 5018921, 6950000, 0, 0, 0⟩]
private def mask_g8_4_30 (i : Nat) : Bool := (i == 51)
private def pSt_g8_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (429580, 66823660, 23601720, 12331818640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_30 : checkProfileCanon true 30 8 4 ivs_g8_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_30) (mask := mask_g8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_30_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_31_36 : statsWU 274 92 43 = (503800, 80201550, 29944090, 15061899050) := groupStats_274_92_43
private def ivs_g8_4_31 : List AQInterval := [⟨36, 297, 3, 4046048, 5485069, 20389008523, 19380751233, 0⟩, ⟨36, 264, 2, 5485070, 6950000, 0, 0, 0⟩]
private def mask_g8_4_31 (i : Nat) : Bool := (i == 36)
private def pSt_g8_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (503800, 80201550, 29944090, 15061899050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_31 : checkProfileCanon true 31 8 4 ivs_g8_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_31) (mask := mask_g8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_31_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_32_36 : statsWU 273 92 43 = (501600, 79598750, 29809780, 14896731850) := groupStats_273_92_43
private def ivs_g8_4_32 : List AQInterval := [⟨36, 300, 3, 4177119, 5643662, 1835774671, 344923105, 0⟩, ⟨36, 265, 2, 5643663, 6950000, 0, 0, 0⟩]
private def mask_g8_4_32 (i : Nat) : Bool := (i == 36)
private def pSt_g8_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (501600, 79598750, 29809780, 14896731850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_32 : checkProfileCanon true 32 8 4 ivs_g8_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_32) (mask := mask_g8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_32_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_33_36 : statsWU 272 92 43 = (499400, 78998150, 29675470, 14732768050) := groupStats_272_92_43
private def ivs_g8_4_33 : List AQInterval := [⟨36, 303, 3, 4308190, 5671573, 0, 0, 0⟩, ⟨36, 265, 2, 5671574, 6950000, 0, 0, 0⟩]
private def mask_g8_4_33 (i : Nat) : Bool := (i == 36)
private def pSt_g8_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499400, 78998150, 29675470, 14732768050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_33 : checkProfileCanon true 33 8 4 ivs_g8_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_33) (mask := mask_g8_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_33_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_34_36 : statsWU 271 92 43 = (497200, 78399750, 29541160, 14570003250) := groupStats_271_92_43
private def ivs_g8_4_34 : List AQInterval := [⟨36, 303, 3, 4439261, 5507878, 0, 0, 0⟩, ⟨36, 266, 2, 5507879, 6950000, 0, 0, 0⟩]
private def mask_g8_4_34 (i : Nat) : Bool := (i == 36)
private def pSt_g8_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497200, 78399750, 29541160, 14570003250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_34 : checkProfileCanon true 34 8 4 ivs_g8_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_34) (mask := mask_g8_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_34_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_35_5 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) := groupStats_249_80_39
private theorem hst_g8_4_35_36 : statsWU 270 92 43 = (495000, 77803550, 29406850, 14408433050) := groupStats_270_92_43
private def ivs_g8_4_35 : List AQInterval := [⟨36, 301, 3, 4570332, 4926861, 0, 0, 0⟩, ⟨5, 253, 2, 4926862, 6572981, 64912919273, 64217773323, 0⟩, ⟨5, 259, 2, 6572982, 6950000, 0, 0, 0⟩]
private def mask_g8_4_35 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g8_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (352800, 50744260, 18282320, 8644470940)
  | 36 => (495000, 77803550, 29406850, 14408433050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_35 : checkProfileCanon true 35 8 4 ivs_g8_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_35) (mask := mask_g8_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_35_5.symm | inr hi => subst hi; exact hst_g8_4_35_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_36_13 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) := groupStats_181_72_32
private def ivs_g8_4_36 : List AQInterval := [⟨13, 216, 2, 4701403, 6950000, 0, 0, 0⟩]
private def mask_g8_4_36 (i : Nat) : Bool := (i == 13)
private def pSt_g8_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (197538, 21276827, 9086220, 2665264327)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_36 : checkProfileCanon true 36 8 4 ivs_g8_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_36) (mask := mask_g8_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_13.symm)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_36_13.symm)
    (by decide +kernel)

private theorem hst_g8_4_37_20 : statsWU 186 75 34 = (219765, 24375785, 10543855, 3140199055) := groupStats_186_75_34
private def ivs_g8_4_37 : List AQInterval := [⟨20, 215, 2, 4832474, 6950000, 0, 0, 0⟩]
private def mask_g8_4_37 (i : Nat) : Bool := (i == 20)
private def pSt_g8_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (219765, 24375785, 10543855, 3140199055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_37 : checkProfileCanon true 37 8 4 ivs_g8_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_37) (mask := mask_g8_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_20.symm)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_37_20.symm)
    (by decide +kernel)

private theorem hst_g8_4_38_20 : statsWU 185 75 34 = (218295, 24102365, 10470880, 3089342935) := groupStats_185_75_34
private def ivs_g8_4_38 : List AQInterval := [⟨20, 218, 2, 4963545, 6950000, 0, 0, 0⟩]
private def mask_g8_4_38 (i : Nat) : Bool := (i == 20)
private def pSt_g8_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (218295, 24102365, 10470880, 3089342935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_38 : checkProfileCanon true 38 8 4 ivs_g8_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_38) (mask := mask_g8_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_20.symm)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_38_20.symm)
    (by decide +kernel)

private theorem hst_g8_4_39_5 : statsWU 245 80 39 = (346080, 49081060, 17925120, 8232820540) := groupStats_245_80_39
private theorem hst_g8_4_39_58 : statsWU 235 83 38 = (348933, 47968271, 18645354, 7746886979) := groupStats_235_83_38
private def ivs_g8_4_39 : List AQInterval := [⟨58, 253, 2, 5094616, 6110148, 70250247591, 68729688834, 0⟩, ⟨5, 256, 2, 6110149, 6950000, 0, 0, 0⟩]
private def mask_g8_4_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346080, 49081060, 17925120, 8232820540)
  | 58 => (348933, 47968271, 18645354, 7746886979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_39 : checkProfileCanon true 39 8 4 ivs_g8_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_39) (mask := mask_g8_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_39_5.symm | inr hi => subst hi; exact hst_g8_4_39_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_40_5 : statsWU 244 80 39 = (344400, 48669460, 17835820, 8131978540) := groupStats_244_80_39
private theorem hst_g8_4_40_58 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) := groupStats_234_83_38
private def ivs_g8_4_40 : List AQInterval := [⟨58, 258, 2, 5225687, 6592628, 52982097401, 51936043670, 0⟩, ⟨5, 259, 2, 6592629, 6950000, 0, 0, 0⟩]
private def mask_g8_4_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344400, 48669460, 17835820, 8131978540)
  | 58 => (347139, 47546681, 18546697, 7647813329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_40 : checkProfileCanon true 40 8 4 ivs_g8_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_40) (mask := mask_g8_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_40_5.symm | inr hi => subst hi; exact hst_g8_4_40_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_41_5 : statsWU 243 80 39 = (342720, 48259540, 17746520, 8031958060) := groupStats_243_80_39
private theorem hst_g8_4_41_58 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) := groupStats_233_83_38
private def ivs_g8_4_41 : List AQInterval := [⟨58, 262, 2, 5356758, 6874759, 47860664287, 46939670219, 0⟩, ⟨5, 262, 2, 6874760, 6950000, 0, 0, 0⟩]
private def mask_g8_4_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342720, 48259540, 17746520, 8031958060)
  | 58 => (345345, 47126885, 18448040, 7549581065)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_41 : checkProfileCanon true 41 8 4 ivs_g8_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_41) (mask := mask_g8_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_41_5.symm | inr hi => subst hi; exact hst_g8_4_41_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_42_58 : statsWU 232 83 38 = (343551, 46708883, 18349383, 7452186599) := groupStats_232_83_38
private def ivs_g8_4_42 : List AQInterval := [⟨58, 261, 2, 5487829, 6950000, 10650700793, 10111256453, 0⟩]
private def mask_g8_4_42 (i : Nat) : Bool := (i == 58)
private def pSt_g8_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (343551, 46708883, 18349383, 7452186599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_42 : checkProfileCanon true 42 8 4 ivs_g8_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_42) (mask := mask_g8_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_42_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_43_5 : statsWU 241 80 39 = (339360, 47444740, 17567920, 7834368220) := groupStats_241_80_39
private def ivs_g8_4_43 : List AQInterval := [⟨5, 265, 2, 5618900, 6950000, 43297607944, 42376228840, 0⟩]
private def mask_g8_4_43 (i : Nat) : Bool := (i == 5)
private def pSt_g8_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339360, 47444740, 17567920, 7834368220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_43 : checkProfileCanon true 43 8 4 ivs_g8_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_43) (mask := mask_g8_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_5.symm)
    (by intro i hi; unfold mask_g8_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_43_5.symm)
    (by decide +kernel)

private theorem hst_g8_4_44_0 : statsWU 147 63 28 = (121626, 10762248, 4875248, 1100612814) := groupStats_147_63_28
private def ivs_g8_4_44 : List AQInterval := [⟨0, 162, 1, 5749971, 6950000, 28899887850, 28779062829, 0⟩]
private def mask_g8_4_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (121626, 10762248, 4875248, 1100612814)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_44 : checkProfileCanon true 44 8 4 ivs_g8_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_44) (mask := mask_g8_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_45_0 : statsWU 146 63 28 = (120582, 10608780, 4831806, 1078053018) := groupStats_146_63_28
private def ivs_g8_4_45 : List AQInterval := [⟨0, 160, 1, 5881042, 6950000, 23361038092, 23367663796, 0⟩]
private def mask_g8_4_45 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (120582, 10608780, 4831806, 1078053018)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_45 : checkProfileCanon true 45 8 4 ivs_g8_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_45) (mask := mask_g8_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_45_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_46_0 : statsWU 145 63 28 = (119538, 10456356, 4788364, 1055799114) := groupStats_145_63_28
private def ivs_g8_4_46 : List AQInterval := [⟨0, 160, 1, 6012113, 6950000, 9393825119, 9362326822, 0⟩]
private def mask_g8_4_46 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (119538, 10456356, 4788364, 1055799114)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_46 : checkProfileCanon true 46 8 4 ivs_g8_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_46) (mask := mask_g8_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_46_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_47_0 : statsWU 144 63 28 = (118494, 10304976, 4744922, 1033849014) := groupStats_144_63_28
private def ivs_g8_4_47 : List AQInterval := [⟨0, 159, 1, 6143184, 6950000, 6037112098, 6031142748, 0⟩]
private def mask_g8_4_47 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118494, 10304976, 4744922, 1033849014)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_47 : checkProfileCanon true 47 8 4 ivs_g8_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_47) (mask := mask_g8_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_47_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_48_0 : statsWU 143 63 28 = (117450, 10154640, 4701480, 1012200630) := groupStats_143_63_28
private def ivs_g8_4_48 : List AQInterval := [⟨0, 159, 1, 6274255, 6950000, 0, 0, 0⟩]
private def mask_g8_4_48 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117450, 10154640, 4701480, 1012200630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_48 : checkProfileCanon true 48 8 4 ivs_g8_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_48) (mask := mask_g8_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_48_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_49_0 : statsWU 142 63 28 = (116406, 10005348, 4658038, 990851874) := groupStats_142_63_28
private def ivs_g8_4_49 : List AQInterval := [⟨0, 159, 1, 6405326, 6950000, 0, 0, 0⟩]
private def mask_g8_4_49 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116406, 10005348, 4658038, 990851874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_49 : checkProfileCanon true 49 8 4 ivs_g8_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_49) (mask := mask_g8_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_49_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_50_0 : statsWU 141 63 28 = (115362, 9857100, 4614596, 969800658) := groupStats_141_63_28
private def ivs_g8_4_50 : List AQInterval := [⟨0, 159, 1, 6536397, 6950000, 0, 0, 0⟩]
private def mask_g8_4_50 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (115362, 9857100, 4614596, 969800658)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_50 : checkProfileCanon true 50 8 4 ivs_g8_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_50) (mask := mask_g8_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_50_0.symm)
    (by decide +kernel)

theorem groupHi_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g8_4_4, hpr_g8_4_4⟩
  | 5 => exact ⟨ivs_g8_4_5, hpr_g8_4_5⟩
  | 6 => exact ⟨ivs_g8_4_6, hpr_g8_4_6⟩
  | 7 => exact ⟨ivs_g8_4_7, hpr_g8_4_7⟩
  | 8 => exact ⟨ivs_g8_4_8, hpr_g8_4_8⟩
  | 9 => exact ⟨ivs_g8_4_9, hpr_g8_4_9⟩
  | 10 => exact ⟨ivs_g8_4_10, hpr_g8_4_10⟩
  | 11 => exact ⟨ivs_g8_4_11, hpr_g8_4_11⟩
  | 12 => exact ⟨ivs_g8_4_12, hpr_g8_4_12⟩
  | 13 => exact ⟨ivs_g8_4_13, hpr_g8_4_13⟩
  | 14 => exact ⟨ivs_g8_4_14, hpr_g8_4_14⟩
  | 15 => exact ⟨ivs_g8_4_15, hpr_g8_4_15⟩
  | 16 => exact ⟨ivs_g8_4_16, hpr_g8_4_16⟩
  | 17 => exact ⟨ivs_g8_4_17, hpr_g8_4_17⟩
  | 18 => exact ⟨ivs_g8_4_18, hpr_g8_4_18⟩
  | 19 => exact ⟨ivs_g8_4_19, hpr_g8_4_19⟩
  | 20 => exact ⟨ivs_g8_4_20, hpr_g8_4_20⟩
  | 21 => exact ⟨ivs_g8_4_21, hpr_g8_4_21⟩
  | 22 => exact ⟨ivs_g8_4_22, hpr_g8_4_22⟩
  | 23 => exact ⟨ivs_g8_4_23, hpr_g8_4_23⟩
  | 24 => exact ⟨ivs_g8_4_24, hpr_g8_4_24⟩
  | 25 => exact ⟨ivs_g8_4_25, hpr_g8_4_25⟩
  | 26 => exact ⟨ivs_g8_4_26, hpr_g8_4_26⟩
  | 27 => exact ⟨ivs_g8_4_27, hpr_g8_4_27⟩
  | 28 => exact ⟨ivs_g8_4_28, hpr_g8_4_28⟩
  | 29 => exact ⟨ivs_g8_4_29, hpr_g8_4_29⟩
  | 30 => exact ⟨ivs_g8_4_30, hpr_g8_4_30⟩
  | 31 => exact ⟨ivs_g8_4_31, hpr_g8_4_31⟩
  | 32 => exact ⟨ivs_g8_4_32, hpr_g8_4_32⟩
  | 33 => exact ⟨ivs_g8_4_33, hpr_g8_4_33⟩
  | 34 => exact ⟨ivs_g8_4_34, hpr_g8_4_34⟩
  | 35 => exact ⟨ivs_g8_4_35, hpr_g8_4_35⟩
  | 36 => exact ⟨ivs_g8_4_36, hpr_g8_4_36⟩
  | 37 => exact ⟨ivs_g8_4_37, hpr_g8_4_37⟩
  | 38 => exact ⟨ivs_g8_4_38, hpr_g8_4_38⟩
  | 39 => exact ⟨ivs_g8_4_39, hpr_g8_4_39⟩
  | 40 => exact ⟨ivs_g8_4_40, hpr_g8_4_40⟩
  | 41 => exact ⟨ivs_g8_4_41, hpr_g8_4_41⟩
  | 42 => exact ⟨ivs_g8_4_42, hpr_g8_4_42⟩
  | 43 => exact ⟨ivs_g8_4_43, hpr_g8_4_43⟩
  | 44 => exact ⟨ivs_g8_4_44, hpr_g8_4_44⟩
  | 45 => exact ⟨ivs_g8_4_45, hpr_g8_4_45⟩
  | 46 => exact ⟨ivs_g8_4_46, hpr_g8_4_46⟩
  | 47 => exact ⟨ivs_g8_4_47, hpr_g8_4_47⟩
  | 48 => exact ⟨ivs_g8_4_48, hpr_g8_4_48⟩
  | 49 => exact ⟨ivs_g8_4_49, hpr_g8_4_49⟩
  | 50 => exact ⟨ivs_g8_4_50, hpr_g8_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
