import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup29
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

private abbrev pB_g8_1_0 := baseRank_63_31
private abbrev pT_g8_1_0 := tailRank_63_31
private theorem hpT_g8_1_0 : buildWUTables 63 31 = (pB_g8_1_0, pT_g8_1_0) := rank_eq_63_31
private abbrev pB_g8_1_5 := baseRank_80_42
private abbrev pT_g8_1_5 := tailRank_80_42
private theorem hpT_g8_1_5 : buildWUTables 80 42 = (pB_g8_1_5, pT_g8_1_5) := rank_eq_80_42
private abbrev pB_g8_1_13 := baseRank_72_35
private abbrev pT_g8_1_13 := tailRank_72_35
private theorem hpT_g8_1_13 : buildWUTables 72 35 = (pB_g8_1_13, pT_g8_1_13) := rank_eq_72_35
private abbrev pB_g8_1_14 := baseRank_71_35
private abbrev pT_g8_1_14 := tailRank_71_35
private theorem hpT_g8_1_14 : buildWUTables 71 35 = (pB_g8_1_14, pT_g8_1_14) := rank_eq_71_35
private abbrev pB_g8_1_19 := baseRank_76_37
private abbrev pT_g8_1_19 := tailRank_76_37
private theorem hpT_g8_1_19 : buildWUTables 76 37 = (pB_g8_1_19, pT_g8_1_19) := rank_eq_76_37
private abbrev pB_g8_1_20 := baseRank_75_37
private abbrev pT_g8_1_20 := tailRank_75_37
private theorem hpT_g8_1_20 : buildWUTables 75 37 = (pB_g8_1_20, pT_g8_1_20) := rank_eq_75_37
private abbrev pB_g8_1_36 := baseRank_92_46
private abbrev pT_g8_1_36 := tailRank_92_46
private theorem hpT_g8_1_36 : buildWUTables 92 46 = (pB_g8_1_36, pT_g8_1_36) := rank_eq_92_46
private abbrev pB_g8_1_42 := baseRank_95_46
private abbrev pT_g8_1_42 := tailRank_95_46
private theorem hpT_g8_1_42 : buildWUTables 95 46 = (pB_g8_1_42, pT_g8_1_42) := rank_eq_95_46
private abbrev pB_g8_1_51 := baseRank_85_42
private abbrev pT_g8_1_51 := tailRank_85_42
private theorem hpT_g8_1_51 : buildWUTables 85 42 = (pB_g8_1_51, pT_g8_1_51) := rank_eq_85_42
private abbrev pB_g8_1_54 := baseRank_83_42
private abbrev pT_g8_1_54 := tailRank_83_42
private theorem hpT_g8_1_54 : buildWUTables 83 42 = (pB_g8_1_54, pT_g8_1_54) := rank_eq_83_42
private abbrev pB_g8_1_55 := baseRank_63_30
private abbrev pT_g8_1_55 := tailRank_63_30
private theorem hpT_g8_1_55 : buildWUTables 63 30 = (pB_g8_1_55, pT_g8_1_55) := rank_eq_63_30
private abbrev pB_g8_1_58 := baseRank_83_41
private abbrev pT_g8_1_58 := tailRank_83_41
private theorem hpT_g8_1_58 : buildWUTables 83 41 = (pB_g8_1_58, pT_g8_1_58) := rank_eq_83_41
private abbrev pB_g8_1_80 := baseRank_73_39
private abbrev pT_g8_1_80 := tailRank_73_39
private theorem hpT_g8_1_80 : buildWUTables 73 39 = (pB_g8_1_80, pT_g8_1_80) := rank_eq_73_39
private abbrev pB_g8_1_81 := baseRank_79_42
private abbrev pT_g8_1_81 := tailRank_79_42
private theorem hpT_g8_1_81 : buildWUTables 79 42 = (pB_g8_1_81, pT_g8_1_81) := rank_eq_79_42
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_1_0, pT_g8_1_0)
  | 5 => (pB_g8_1_5, pT_g8_1_5)
  | 13 => (pB_g8_1_13, pT_g8_1_13)
  | 14 => (pB_g8_1_14, pT_g8_1_14)
  | 19 => (pB_g8_1_19, pT_g8_1_19)
  | 20 => (pB_g8_1_20, pT_g8_1_20)
  | 36 => (pB_g8_1_36, pT_g8_1_36)
  | 42 => (pB_g8_1_42, pT_g8_1_42)
  | 51 => (pB_g8_1_51, pT_g8_1_51)
  | 54 => (pB_g8_1_54, pT_g8_1_54)
  | 55 => (pB_g8_1_55, pT_g8_1_55)
  | 58 => (pB_g8_1_58, pT_g8_1_58)
  | 80 => (pB_g8_1_80, pT_g8_1_80)
  | 81 => (pB_g8_1_81, pT_g8_1_81)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_14 : statsWU 267 71 35 = (309690, 46692816, 14311452, 8469327750) := groupStats_267_71_35
private def ivs_g8_1_7 : List AQInterval := [⟨14, 232, 4, 900344, 2762726, 10833728432, 9967788335, 0⟩, ⟨14, 214, 2, 2762727, 6950000, 0, 0, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 14)
private def pSt_g8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (309690, 46692816, 14311452, 8469327750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_7 : checkProfileCanon true 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_14.symm)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_7_14.symm)
    (by decide +kernel)

private theorem hst_g8_1_8_14 : statsWU 266 71 35 = (308358, 46337172, 14248626, 8374370802) := groupStats_266_71_35
private def ivs_g8_1_8 : List AQInterval := [⟨14, 236, 4, 1031415, 2865420, 2427105469, 1684210089, 0⟩, ⟨14, 215, 2, 2865421, 6950000, 0, 0, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 14)
private def pSt_g8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (308358, 46337172, 14248626, 8374370802)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_8 : checkProfileCanon true 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_14.symm)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_8_14.symm)
    (by decide +kernel)

private theorem hst_g8_1_9_14 : statsWU 265 71 35 = (307026, 45982860, 14185800, 8280123810) := groupStats_265_71_35
private def ivs_g8_1_9 : List AQInterval := [⟨14, 240, 4, 1162486, 2845367, 0, 0, 0⟩, ⟨14, 217, 2, 2845368, 6950000, 0, 0, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 14)
private def pSt_g8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (307026, 45982860, 14185800, 8280123810)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_9 : checkProfileCanon true 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_14.symm)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_9_14.symm)
    (by decide +kernel)

private theorem hst_g8_1_10_14 : statsWU 264 71 35 = (305694, 45629880, 14122974, 8186584110) := groupStats_264_71_35
private def ivs_g8_1_10 : List AQInterval := [⟨14, 232, 4, 1293557, 2200540, 0, 0, 0⟩, ⟨14, 236, 3, 2200541, 4616257, 23909380116, 23299546787, 0⟩, ⟨14, 229, 2, 4616258, 6950000, 0, 0, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 14)
private def pSt_g8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (305694, 45629880, 14122974, 8186584110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_10 : checkProfileCanon true 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_14.symm)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_10_14.symm)
    (by decide +kernel)

private theorem hst_g8_1_11_5 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_42
private def ivs_g8_1_11 : List AQInterval := [⟨5, 248, 4, 1424628, 2621575, 17978520836, 16720850725, 0⟩, ⟨5, 227, 2, 2621576, 4845959, 206567264202, 205824126627, 0⟩, ⟨5, 240, 2, 4845960, 6950000, 0, 0, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 5)
private def pSt_g8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_11 : checkProfileCanon true 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_5.symm)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_11_5.symm)
    (by decide +kernel)

private theorem hst_g8_1_12_5 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private def ivs_g8_1_12 : List AQInterval := [⟨5, 252, 4, 1555699, 2742151, 4843272286, 3883283122, 0⟩, ⟨5, 227, 2, 2742152, 4897406, 183880660036, 183338145398, 0⟩, ⟨5, 240, 2, 4897407, 6950000, 0, 0, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 5)
private def pSt_g8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_12 : checkProfileCanon true 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_5.symm)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_12_5.symm)
    (by decide +kernel)

private theorem hst_g8_1_13_5 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_42
private def ivs_g8_1_13 : List AQInterval := [⟨5, 254, 4, 1686770, 2659772, 0, 0, 0⟩, ⟨5, 251, 3, 2659773, 4384346, 24408967298, 23576381161, 0⟩, ⟨5, 238, 2, 4384347, 6950000, 0, 0, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 5)
private def pSt_g8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_13 : checkProfileCanon true 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_5.symm)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_13_5.symm)
    (by decide +kernel)

private theorem hst_g8_1_14_51 : statsWU 286 85 42 = (462594, 75682838, 25540108, 14759299016) := groupStats_286_85_42
private def ivs_g8_1_14 : List AQInterval := [⟨51, 266, 4, 1817841, 2844309, 49043738007, 47059334016, 0⟩, ⟨51, 265, 3, 2844310, 4458115, 80013725930, 78827399187, 0⟩, ⟨51, 248, 2, 4458116, 6950000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 51)
private def pSt_g8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (462594, 75682838, 25540108, 14759299016)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_14 : checkProfileCanon true 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_14_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_15_51 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) := groupStats_285_85_42
private def ivs_g8_1_15 : List AQInterval := [⟨51, 270, 4, 1948912, 3021855, 26250847570, 24788770411, 0⟩, ⟨51, 269, 3, 3021856, 4711972, 56854063499, 55745981765, 0⟩, ⟨51, 249, 2, 4711973, 6950000, 0, 0, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 51)
private def pSt_g8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_15 : checkProfileCanon true 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_16_51 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) := groupStats_284_85_42
private def ivs_g8_1_16 : List AQInterval := [⟨51, 274, 4, 2079983, 3161793, 8806578003, 7670766098, 0⟩, ⟨51, 272, 3, 3161794, 4879885, 42750406117, 41699992747, 0⟩, ⟨51, 251, 2, 4879886, 6950000, 0, 0, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 51)
private def pSt_g8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_16 : checkProfileCanon true 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_16_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_17_51 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) := groupStats_283_85_42
private def ivs_g8_1_17 : List AQInterval := [⟨51, 277, 4, 2211054, 3158771, 0, 0, 0⟩, ⟨51, 271, 3, 3158772, 4799612, 40529401182, 39487873056, 0⟩, ⟨51, 252, 2, 4799613, 6950000, 0, 0, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 51)
private def pSt_g8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (456918, 74065178, 25219414, 14298262132)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_17 : checkProfileCanon true 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_17_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_18_36 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) := groupStats_287_92_46
private def ivs_g8_1_18 : List AQInterval := [⟨36, 281, 4, 2342125, 3275436, 34507464996, 32710224173, 0⟩, ⟨36, 276, 3, 3275437, 4908639, 70277905775, 68799203587, 0⟩, ⟨36, 255, 2, 4908640, 6950000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 36)
private def pSt_g8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (534578, 88600781, 31887338, 17391591749)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_18 : checkProfileCanon true 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_18_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_19_36 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) := groupStats_286_92_46
private def ivs_g8_1_19 : List AQInterval := [⟨36, 285, 4, 2473196, 3457199, 7408045349, 6072428410, 0⟩, ⟨36, 280, 3, 3457200, 5166861, 41183616306, 40115899873, 0⟩, ⟨36, 258, 2, 5166862, 6950000, 0, 0, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 36)
private def pSt_g8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (532369, 87966798, 31752213, 17209638628)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_19 : checkProfileCanon true 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_19_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_20_5 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_42
private theorem hst_g8_1_20_36 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) := groupStats_285_92_46
private def ivs_g8_1_20 : List AQInterval := [⟨36, 284, 4, 2604267, 2971863, 0, 0, 0⟩, ⟨5, 256, 3, 2971864, 4321994, 30543524149, 29673995860, 0⟩, ⟨5, 245, 2, 4321995, 6950000, 0, 0, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378225, 57254860, 19639820, 10315523740)
  | 36 => (530160, 87335024, 31617088, 17028951264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_20 : checkProfileCanon true 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_20_5.symm | inr hi => subst hi; exact hst_g8_1_20_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_21_5 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_42
private theorem hst_g8_1_21_80 : statsWU 248 73 39 = (298775, 42336066, 14161232, 7158145652) := groupStats_248_73_39
private def ivs_g8_1_21 : List AQInterval := [⟨80, 244, 3, 2735338, 4325615, 17302841594, 16463116591, 0⟩, ⟨5, 246, 2, 4325616, 6950000, 0, 0, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 5) || ((i == 80))
private def pSt_g8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376544, 56811076, 19550440, 10198364764)
  | 80 => (298775, 42336066, 14161232, 7158145652)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_21 : checkProfileCanon true 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_80.symm)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_21_5.symm | inr hi => subst hi; exact hst_g8_1_21_80.symm)
    (by decide +kernel)

private theorem hst_g8_1_22_5 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_42
private theorem hst_g8_1_22_42 : statsWU 333 95 46 = (673275, 127629675, 41588796, 28931177825) := groupStats_333_95_46
private def ivs_g8_1_22 : List AQInterval := [⟨42, 326, 4, 2866409, 4313708, 48659011079, 46473765132, 0⟩, ⟨5, 248, 2, 4313709, 6950000, 27289761174, 26853682806, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374863, 56368973, 19461060, 10082091675)
  | 42 => (673275, 127629675, 41588796, 28931177825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_22 : checkProfileCanon true 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_42.symm)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_22_5.symm | inr hi => subst hi; exact hst_g8_1_22_42.symm)
    (by decide +kernel)

private theorem hst_g8_1_23_5 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_42
private theorem hst_g8_1_23_42 : statsWU 332 95 46 = (670925, 126847125, 41440417, 28670588675) := groupStats_332_95_46
private def ivs_g8_1_23 : List AQInterval := [⟨42, 329, 4, 2997480, 4455048, 19656876028, 18002161800, 0⟩, ⟨5, 247, 2, 4455049, 6950000, 0, 0, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 5) || ((i == 42))
private def pSt_g8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373182, 55928551, 19371680, 9966701111)
  | 42 => (670925, 126847125, 41440417, 28670588675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_23 : checkProfileCanon true 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_42.symm)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_23_5.symm | inr hi => subst hi; exact hst_g8_1_23_42.symm)
    (by decide +kernel)

private theorem hst_g8_1_24_5 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_42
private theorem hst_g8_1_24_81 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_42
private def ivs_g8_1_24 : List AQInterval := [⟨81, 251, 3, 3128551, 4802972, 12165829747, 11477626214, 0⟩, ⟨5, 248, 2, 4802973, 6950000, 0, 0, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 5) || ((i == 81))
private def pSt_g8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371501, 55489810, 19282300, 9852189710)
  | 81 => (338660, 47950320, 17331520, 8038736340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_24 : checkProfileCanon true 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_81.symm)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_24_5.symm | inr hi => subst hi; exact hst_g8_1_24_81.symm)
    (by decide +kernel)

private theorem hst_g8_1_25_5 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_42
private theorem hst_g8_1_25_19 : statsWU 242 76 37 = (311600, 43431340, 15346585, 7184133700) := groupStats_242_76_37
private def ivs_g8_1_25 : List AQInterval := [⟨19, 251, 3, 3259622, 4838238, 3000757168, 2382019924, 0⟩, ⟨5, 248, 2, 4838239, 6950000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55052750, 19192920, 9738554110)
  | 19 => (311600, 43431340, 15346585, 7184133700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_25 : checkProfileCanon true 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_19.symm)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_25_5.symm | inr hi => subst hi; exact hst_g8_1_25_19.symm)
    (by decide +kernel)

private theorem hst_g8_1_26_5 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_42
private def ivs_g8_1_26 : List AQInterval := [⟨5, 266, 3, 3390693, 4542033, 5971387458, 5241685233, 0⟩, ⟨5, 249, 2, 4542034, 6950000, 16030281576, 15580852645, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 5)
private def pSt_g8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_26 : checkProfileCanon true 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_5.symm)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_26_5.symm)
    (by decide +kernel)

private theorem hst_g8_1_27_5 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_42
private def ivs_g8_1_27 : List AQInterval := [⟨5, 269, 3, 3521764, 4586711, 0, 0, 0⟩, ⟨5, 250, 2, 4586712, 6950000, 22840614373, 22385490361, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 5)
private def pSt_g8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_27 : checkProfileCanon true 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_5.symm)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_27_5.symm)
    (by decide +kernel)

private theorem hst_g8_1_28_5 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_42
private theorem hst_g8_1_28_54 : statsWU 246 83 42 = (371133, 53078641, 19930715, 8952889519) := groupStats_246_83_42
private def ivs_g8_1_28 : List AQInterval := [⟨54, 267, 3, 3652835, 4869546, 0, 0, 0⟩, ⟨5, 250, 2, 4869547, 6950000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364777, 53751656, 18924780, 9402868496)
  | 54 => (371133, 53078641, 19930715, 8952889519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_28 : checkProfileCanon true 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_54.symm)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_28_5.symm | inr hi => subst hi; exact hst_g8_1_28_54.symm)
    (by decide +kernel)

private theorem hst_g8_1_29_5 : statsWU 255 80 42 = (363096, 53321320, 18835400, 9292702480) := groupStats_255_80_42
private theorem hst_g8_1_29_36 : statsWU 276 92 46 = (510279, 81748463, 30400963, 15458995083) := groupStats_276_92_46
private theorem hst_g8_1_29_58 : statsWU 245 83 41 = (369327, 52634365, 19831084, 8843597623) := groupStats_245_83_41
private def ivs_g8_1_29 : List AQInterval := [⟨58, 265, 3, 3783906, 4251520, 0, 0, 0⟩, ⟨36, 298, 3, 4251521, 5795855, 5966465866, 4959062924, 0⟩, ⟨5, 250, 2, 5795856, 6950000, 0, 0, 0⟩]
private def mask_g8_1_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 58)))
private def pSt_g8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363096, 53321320, 18835400, 9292702480)
  | 36 => (510279, 81748463, 30400963, 15458995083)
  | 58 => (369327, 52634365, 19831084, 8843597623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_29 : checkProfileCanon true 29 8 1 ivs_g8_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_29) (mask := mask_g8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_36.symm | inr hi => subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_29_36.symm | inr hi => subst hi; exact hst_g8_1_29_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_30_51 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) := groupStats_270_85_42
private def ivs_g8_1_30 : List AQInterval := [⟨51, 286, 3, 3914977, 5062976, 8819573698, 7961899883, 0⟩, ⟨51, 261, 2, 5062977, 6950000, 0, 0, 0⟩]
private def mask_g8_1_30 (i : Nat) : Bool := (i == 51)
private def pSt_g8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432322, 67252086, 23829740, 12410691304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_30 : checkProfileCanon true 30 8 1 ivs_g8_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_30) (mask := mask_g8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_30_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_31_51 : statsWU 269 85 42 = (430430, 66741246, 23722842, 12272764504) := groupStats_269_85_42
private def ivs_g8_1_31 : List AQInterval := [⟨51, 289, 3, 4046048, 5162584, 0, 0, 0⟩, ⟨51, 262, 2, 5162585, 6950000, 0, 0, 0⟩]
private def mask_g8_1_31 (i : Nat) : Bool := (i == 51)
private def pSt_g8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430430, 66741246, 23722842, 12272764504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_31 : checkProfileCanon true 31 8 1 ivs_g8_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_31) (mask := mask_g8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_31_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_32_51 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) := groupStats_268_85_42
private def ivs_g8_1_32 : List AQInterval := [⟨51, 293, 3, 4177119, 5163917, 0, 0, 0⟩, ⟨51, 262, 2, 5163918, 6950000, 0, 0, 0⟩]
private def mask_g8_1_32 (i : Nat) : Bool := (i == 51)
private def pSt_g8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_32 : checkProfileCanon true 32 8 1 ivs_g8_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_32) (mask := mask_g8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_32_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_33_55 : statsWU 177 63 30 = (154411, 16004463, 6267704, 1948544029) := groupStats_177_63_30
private def ivs_g8_1_33 : List AQInterval := [⟨55, 204, 2, 4308190, 5264843, 0, 0, 0⟩, ⟨55, 209, 2, 5264844, 5470420, 0, 0, 0⟩, ⟨55, 171, 1, 5470421, 6950000, 49445710485, 49294745887, 0⟩]
private def mask_g8_1_33 (i : Nat) : Bool := (i == 55)
private def pSt_g8_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (154411, 16004463, 6267704, 1948544029)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_33 : checkProfileCanon true 33 8 1 ivs_g8_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_33) (mask := mask_g8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_55.symm)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_33_55.symm)
    (by decide +kernel)

private theorem hst_g8_1_34_36 : statsWU 271 92 46 = (499234, 78722133, 29725338, 14629758573) := groupStats_271_92_46
private def ivs_g8_1_34 : List AQInterval := [⟨36, 306, 3, 4439261, 5821500, 0, 0, 0⟩, ⟨36, 266, 2, 5821501, 6950000, 0, 0, 0⟩]
private def mask_g8_1_34 (i : Nat) : Bool := (i == 36)
private def pSt_g8_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (499234, 78722133, 29725338, 14629758573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_34 : checkProfileCanon true 34 8 1 ivs_g8_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_34) (mask := mask_g8_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_34_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_35_36 : statsWU 270 92 46 = (497025, 78123494, 29590213, 14467527404) := groupStats_270_92_46
private def ivs_g8_1_35 : List AQInterval := [⟨36, 305, 3, 4570332, 5610942, 0, 0, 0⟩, ⟨36, 266, 2, 5610943, 6950000, 0, 0, 0⟩]
private def mask_g8_1_35 (i : Nat) : Bool := (i == 36)
private def pSt_g8_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (497025, 78123494, 29590213, 14467527404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_35 : checkProfileCanon true 35 8 1 ivs_g8_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_35) (mask := mask_g8_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_35_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_36_5 : statsWU 248 80 42 = (351329, 50356036, 18209740, 8545403844) := groupStats_248_80_42
private theorem hst_g8_1_36_36 : statsWU 269 92 46 = (494816, 77527064, 29455088, 14306491304) := groupStats_269_92_46
private def ivs_g8_1_36 : List AQInterval := [⟨36, 303, 3, 4701403, 5020027, 0, 0, 0⟩, ⟨5, 255, 2, 5020028, 6659804, 69140803144, 68150427899, 0⟩, ⟨5, 260, 2, 6659805, 6950000, 0, 0, 0⟩]
private def mask_g8_1_36 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g8_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351329, 50356036, 18209740, 8545403844)
  | 36 => (494816, 77527064, 29455088, 14306491304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_36 : checkProfileCanon true 36 8 1 ivs_g8_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_36) (mask := mask_g8_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_36_5.symm | inr hi => subst hi; exact hst_g8_1_36_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_37_13 : statsWU 180 72 35 = (198360, 21266814, 9173478, 2650117074) := groupStats_180_72_35
private def ivs_g8_1_37 : List AQInterval := [⟨13, 212, 2, 4832474, 6950000, 0, 0, 0⟩]
private def mask_g8_1_37 (i : Nat) : Bool := (i == 13)
private def pSt_g8_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (198360, 21266814, 9173478, 2650117074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_37 : checkProfileCanon true 37 8 1 ivs_g8_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_37) (mask := mask_g8_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_37_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_38_5 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_42
private theorem hst_g8_1_38_13 : statsWU 179 72 35 = (196992, 21020574, 9108060, 2605793874) := groupStats_179_72_35
private def ivs_g8_1_38 : List AQInterval := [⟨13, 216, 2, 4963545, 6880114, 0, 0, 0⟩, ⟨5, 262, 2, 6880115, 6950000, 0, 0, 0⟩]
private def mask_g8_1_38 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347967, 49523941, 18030980, 8339459491)
  | 13 => (196992, 21020574, 9108060, 2605793874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_38 : checkProfileCanon true 38 8 1 ivs_g8_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_38) (mask := mask_g8_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_38_5.symm | inr hi => subst hi; exact hst_g8_1_38_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_39_20 : statsWU 184 75 37 = (218595, 24026431, 10527387, 3063950279) := groupStats_184_75_37
private def ivs_g8_1_39 : List AQInterval := [⟨20, 216, 2, 5094616, 6950000, 0, 0, 0⟩]
private def mask_g8_1_39 (i : Nat) : Bool := (i == 20)
private def pSt_g8_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (218595, 24026431, 10527387, 3063950279)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_39 : checkProfileCanon true 39 8 1 ivs_g8_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_39) (mask := mask_g8_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_20.symm)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_39_20.symm)
    (by decide +kernel)

private theorem hst_g8_1_40_5 : statsWU 244 80 42 = (344605, 48698570, 17852220, 8136830070) := groupStats_244_80_42
private theorem hst_g8_1_40_58 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) := groupStats_234_83_41
private def ivs_g8_1_40 : List AQInterval := [⟨58, 256, 2, 5225687, 6396146, 71470556667, 70272149418, 0⟩, ⟨5, 257, 2, 6396147, 6950000, 0, 0, 0⟩]
private def mask_g8_1_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344605, 48698570, 17852220, 8136830070)
  | 58 => (349461, 47866525, 18735143, 7699117363)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_40 : checkProfileCanon true 40 8 1 ivs_g8_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_40) (mask := mask_g8_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_40_5.symm | inr hi => subst hi; exact hst_g8_1_40_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_41_5 : statsWU 243 80 42 = (342924, 48288406, 17762840, 8036750054) := groupStats_243_80_42
private theorem hst_g8_1_41_58 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) := groupStats_233_83_41
private def ivs_g8_1_41 : List AQInterval := [⟨58, 260, 2, 5356758, 6764932, 56741605021, 55832294340, 0⟩, ⟨5, 261, 2, 6764933, 6950000, 0, 0, 0⟩]
private def mask_g8_1_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342924, 48288406, 17762840, 8036750054)
  | 58 => (347655, 47443921, 18635512, 7600228027)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_41 : checkProfileCanon true 41 8 1 ivs_g8_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_41) (mask := mask_g8_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_41_5.symm | inr hi => subst hi; exact hst_g8_1_41_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_42_58 : statsWU 232 83 41 = (345849, 47023123, 18535881, 7502182093) := groupStats_232_83_41
private def ivs_g8_1_42 : List AQInterval := [⟨58, 261, 2, 5487829, 6950000, 28271830536, 27728718796, 0⟩]
private def mask_g8_1_42 (i : Nat) : Bool := (i == 58)
private def pSt_g8_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (345849, 47023123, 18535881, 7502182093)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_42 : checkProfileCanon true 42 8 1 ivs_g8_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_42) (mask := mask_g8_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_42_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_43_58 : statsWU 231 83 41 = (344043, 46604131, 18436250, 7404975949) := groupStats_231_83_41
private def ivs_g8_1_43 : List AQInterval := [⟨58, 260, 2, 5618900, 6950000, 0, 0, 0⟩]
private def mask_g8_1_43 (i : Nat) : Bool := (i == 58)
private def pSt_g8_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (344043, 46604131, 18436250, 7404975949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_43 : checkProfileCanon true 43 8 1 ivs_g8_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_43) (mask := mask_g8_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_43_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_44_0 : statsWU 147 63 31 = (123024, 10887008, 4960736, 1113329008) := groupStats_147_63_31
private def ivs_g8_1_44 : List AQInterval := [⟨0, 164, 1, 5749971, 6950000, 35650287340, 35468514025, 0⟩]
private def mask_g8_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (123024, 10887008, 4960736, 1113329008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_44 : checkProfileCanon true 44 8 1 ivs_g8_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_44) (mask := mask_g8_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_45_0 : statsWU 146 63 31 = (121968, 10731776, 4916560, 1090509904) := groupStats_146_63_31
private def ivs_g8_1_45 : List AQInterval := [⟨0, 160, 1, 5881042, 6950000, 23443518177, 23388631908, 0⟩]
private def mask_g8_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (121968, 10731776, 4916560, 1090509904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_45 : checkProfileCanon true 45 8 1 ivs_g8_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_45) (mask := mask_g8_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_46_0 : statsWU 145 63 31 = (120912, 10577600, 4872384, 1068000208) := groupStats_145_63_31
private def ivs_g8_1_46 : List AQInterval := [⟨0, 159, 1, 6012113, 6950000, 14928717075, 14908098351, 0⟩]
private def mask_g8_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (120912, 10577600, 4872384, 1068000208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_46 : checkProfileCanon true 46 8 1 ivs_g8_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_46) (mask := mask_g8_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_46_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_47_0 : statsWU 144 63 31 = (119856, 10424480, 4828208, 1045797808) := groupStats_144_63_31
private def ivs_g8_1_47 : List AQInterval := [⟨0, 159, 1, 6143184, 6950000, 5371554018, 5365722176, 0⟩]
private def mask_g8_1_47 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (119856, 10424480, 4828208, 1045797808)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_47 : checkProfileCanon true 47 8 1 ivs_g8_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_47) (mask := mask_g8_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_47_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_48_0 : statsWU 143 63 31 = (118800, 10272416, 4784032, 1023900592) := groupStats_143_63_31
private def ivs_g8_1_48 : List AQInterval := [⟨0, 158, 1, 6274255, 6950000, 4021810499, 4110031675, 0⟩]
private def mask_g8_1_48 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118800, 10272416, 4784032, 1023900592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_48 : checkProfileCanon true 48 8 1 ivs_g8_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_48) (mask := mask_g8_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_48_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_49_0 : statsWU 142 63 31 = (117744, 10121408, 4739856, 1002306448) := groupStats_142_63_31
private def ivs_g8_1_49 : List AQInterval := [⟨0, 158, 1, 6405326, 6950000, 0, 0, 0⟩]
private def mask_g8_1_49 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117744, 10121408, 4739856, 1002306448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_49 : checkProfileCanon true 49 8 1 ivs_g8_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_49) (mask := mask_g8_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_49_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_50_0 : statsWU 141 63 31 = (116688, 9971456, 4695680, 981013264) := groupStats_141_63_31
private def ivs_g8_1_50 : List AQInterval := [⟨0, 158, 1, 6536397, 6950000, 0, 0, 0⟩]
private def mask_g8_1_50 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116688, 9971456, 4695680, 981013264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_50 : checkProfileCanon true 50 8 1 ivs_g8_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_50) (mask := mask_g8_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_50_0.symm)
    (by decide +kernel)

theorem groupHi_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, hpr_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, hpr_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, hpr_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, hpr_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, hpr_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, hpr_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, hpr_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, hpr_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, hpr_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, hpr_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, hpr_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, hpr_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, hpr_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, hpr_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, hpr_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, hpr_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, hpr_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, hpr_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, hpr_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, hpr_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, hpr_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, hpr_g8_1_28⟩
  | 29 => exact ⟨ivs_g8_1_29, hpr_g8_1_29⟩
  | 30 => exact ⟨ivs_g8_1_30, hpr_g8_1_30⟩
  | 31 => exact ⟨ivs_g8_1_31, hpr_g8_1_31⟩
  | 32 => exact ⟨ivs_g8_1_32, hpr_g8_1_32⟩
  | 33 => exact ⟨ivs_g8_1_33, hpr_g8_1_33⟩
  | 34 => exact ⟨ivs_g8_1_34, hpr_g8_1_34⟩
  | 35 => exact ⟨ivs_g8_1_35, hpr_g8_1_35⟩
  | 36 => exact ⟨ivs_g8_1_36, hpr_g8_1_36⟩
  | 37 => exact ⟨ivs_g8_1_37, hpr_g8_1_37⟩
  | 38 => exact ⟨ivs_g8_1_38, hpr_g8_1_38⟩
  | 39 => exact ⟨ivs_g8_1_39, hpr_g8_1_39⟩
  | 40 => exact ⟨ivs_g8_1_40, hpr_g8_1_40⟩
  | 41 => exact ⟨ivs_g8_1_41, hpr_g8_1_41⟩
  | 42 => exact ⟨ivs_g8_1_42, hpr_g8_1_42⟩
  | 43 => exact ⟨ivs_g8_1_43, hpr_g8_1_43⟩
  | 44 => exact ⟨ivs_g8_1_44, hpr_g8_1_44⟩
  | 45 => exact ⟨ivs_g8_1_45, hpr_g8_1_45⟩
  | 46 => exact ⟨ivs_g8_1_46, hpr_g8_1_46⟩
  | 47 => exact ⟨ivs_g8_1_47, hpr_g8_1_47⟩
  | 48 => exact ⟨ivs_g8_1_48, hpr_g8_1_48⟩
  | 49 => exact ⟨ivs_g8_1_49, hpr_g8_1_49⟩
  | 50 => exact ⟨ivs_g8_1_50, hpr_g8_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
