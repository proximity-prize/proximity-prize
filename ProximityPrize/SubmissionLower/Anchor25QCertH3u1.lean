import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup41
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

private abbrev pB_g3_1_0 := baseRank_97_46
private abbrev pT_g3_1_0 := tailRank_97_46
private theorem hpT_g3_1_0 : buildWUTables 97 46 = (pB_g3_1_0, pT_g3_1_0) := rank_eq_97_46
private abbrev pB_g3_1_1 := baseRank_68_30
private abbrev pT_g3_1_1 := tailRank_68_30
private theorem hpT_g3_1_1 : buildWUTables 68 30 = (pB_g3_1_1, pT_g3_1_1) := rank_eq_68_30
private abbrev pB_g3_1_2 := baseRank_90_42
private abbrev pT_g3_1_2 := tailRank_90_42
private theorem hpT_g3_1_2 : buildWUTables 90 42 = (pB_g3_1_2, pT_g3_1_2) := rank_eq_90_42
private abbrev pB_g3_1_3 := baseRank_70_35
private abbrev pT_g3_1_3 := tailRank_70_35
private theorem hpT_g3_1_3 : buildWUTables 70 35 = (pB_g3_1_3, pT_g3_1_3) := rank_eq_70_35
private abbrev pB_g3_1_5 := baseRank_67_33
private abbrev pT_g3_1_5 := tailRank_67_33
private theorem hpT_g3_1_5 : buildWUTables 67 33 = (pB_g3_1_5, pT_g3_1_5) := rank_eq_67_33
private abbrev pB_g3_1_9 := baseRank_68_31
private abbrev pT_g3_1_9 := tailRank_68_31
private theorem hpT_g3_1_9 : buildWUTables 68 31 = (pB_g3_1_9, pT_g3_1_9) := rank_eq_68_31
private abbrev pB_g3_1_18 := baseRank_88_42
private abbrev pT_g3_1_18 := tailRank_88_42
private theorem hpT_g3_1_18 : buildWUTables 88 42 = (pB_g3_1_18, pT_g3_1_18) := rank_eq_88_42
private abbrev pB_g3_1_23 := baseRank_76_38
private abbrev pT_g3_1_23 := tailRank_76_38
private theorem hpT_g3_1_23 : buildWUTables 76 38 = (pB_g3_1_23, pT_g3_1_23) := rank_eq_76_38
private abbrev pB_g3_1_24 := baseRank_109_53
private abbrev pT_g3_1_24 := tailRank_109_53
private theorem hpT_g3_1_24 : buildWUTables 109 53 = (pB_g3_1_24, pT_g3_1_24) := rank_eq_109_53
private def pTbl_g3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g3_1_0, pT_g3_1_0)
  | 1 => (pB_g3_1_1, pT_g3_1_1)
  | 2 => (pB_g3_1_2, pT_g3_1_2)
  | 3 => (pB_g3_1_3, pT_g3_1_3)
  | 5 => (pB_g3_1_5, pT_g3_1_5)
  | 9 => (pB_g3_1_9, pT_g3_1_9)
  | 18 => (pB_g3_1_18, pT_g3_1_18)
  | 23 => (pB_g3_1_23, pT_g3_1_23)
  | 24 => (pB_g3_1_24, pT_g3_1_24)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g3_1_2_3 : statsWU 267 70 35 = (301968, 45457308, 13763190, 8241625260) := groupStats_267_70_35
private def ivs_g3_1_2 : List AQInterval := [⟨3, 219, 11, 262139, 656588, 46503025356, 45475122087, 0⟩, ⟨3, 222, 11, 656589, 940698, 0, 0, 0⟩, ⟨3, 184, 2, 940699, 6560000, 0, 0, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 3)
private def pSt_g3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (301968, 45457308, 13763190, 8241625260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_2 : checkProfileCanon true 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_3.symm)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_2_3.symm)
    (by decide +kernel)

private theorem hst_g3_1_3_5 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) := groupStats_256_67_33
private def ivs_g3_1_3 : List AQInterval := [⟨5, 217, 10, 393210, 1021793, 28881160480, 28067887718, 0⟩, ⟨5, 217, 10, 1021794, 1075445, 0, 0, 0⟩, ⟨5, 178, 2, 1075446, 6560000, 0, 0, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 5)
private def pSt_g3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (265965, 38380475, 11599525, 6671970025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_3 : checkProfileCanon true 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_5.symm)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_3_5.symm)
    (by decide +kernel)

private theorem hst_g3_1_4_23 : statsWU 285 76 38 = (377208, 60726432, 18665296, 11757269160) := groupStats_285_76_38
private def ivs_g3_1_4 : List AQInterval := [⟨23, 246, 11, 524281, 542663, 63942362596, 62649179957, 0⟩, ⟨23, 247, 11, 542664, 1085376, 0, 0, 0⟩, ⟨23, 195, 1, 1085377, 6560000, 622044554820, 621870045927, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 23)
private def pSt_g3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 23 => (377208, 60726432, 18665296, 11757269160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_4 : checkProfileCanon true 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_23.symm)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_4_23.symm)
    (by decide +kernel)

private theorem hst_g3_1_12_24 : statsWU 263 109 53 = (644841, 101578104, 45155079, 18524102706) := groupStats_263_109_53
private def ivs_g3_1_12 : List AQInterval := [⟨24, 285, 9, 1572849, 2146658, 72614783946, 70854578844, 0⟩, ⟨24, 285, 9, 2146659, 2202977, 0, 0, 0⟩, ⟨24, 208, 2, 2202978, 5207278, 958673486324, 958257629221, 0⟩, ⟨24, 208, 2, 5207279, 6560000, 0, 0, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 24)
private def pSt_g3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 24 => (644841, 101578104, 45155079, 18524102706)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_12 : checkProfileCanon true 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_24.symm)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_12_24.symm)
    (by decide +kernel)

private theorem hst_g3_1_13_9 : statsWU 178 68 31 = (176320, 18564976, 7686832, 2281672912) := groupStats_178_68_31
private theorem hst_g3_1_13_24 : statsWU 262 109 53 = (641763, 100768590, 44931996, 18311200524) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 109 53 = (167751, 12839364, 10577214, 1063562886)) (by decide +kernel : tailPlate 109 53 = (3078, 223083)) (by decide +kernel)
private def ivs_g3_1_13 : List AQInterval := [⟨24, 285, 8, 1703920, 2491931, 155705863041, 154127813052, 0⟩, ⟨9, 154, 2, 2491932, 6560000, 0, 0, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 9) || (((i == 24)))
private def pSt_g3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (176320, 18564976, 7686832, 2281672912)
  | 24 => (641763, 100768590, 44931996, 18311200524)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_13 : checkProfileCanon true 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_9.symm | inr hi => subst hi; exact hpT_g3_1_24.symm)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_13_9.symm | inr hi => subst hi; exact hst_g3_1_13_24.symm)
    (by decide +kernel)

private theorem hst_g3_1_14_9 : statsWU 177 68 31 = (175104, 18348528, 7632096, 2243145168) := groupStats_177_68_31
private def ivs_g3_1_14 : List AQInterval := [⟨9, 191, 5, 1834991, 3012045, 18239319139, 17966754422, 0⟩, ⟨9, 191, 5, 3012046, 3077604, 0, 0, 0⟩, ⟨9, 155, 2, 3077605, 6560000, 0, 0, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 9)
private def pSt_g3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (175104, 18348528, 7632096, 2243145168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_14 : checkProfileCanon true 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_9.symm)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_14_9.symm)
    (by decide +kernel)

private theorem hst_g3_1_15_0 : statsWU 290 97 46 = (592670, 99809294, 37181418, 19833697884) := groupStats_290_97_46
private def ivs_g3_1_15 : List AQInterval := [⟨0, 309, 8, 1966062, 2379359, 0, 0, 0⟩, ⟨0, 311, 8, 2379360, 2424357, 0, 0, 0⟩, ⟨0, 303, 6, 2424358, 3175264, 202525319426, 201436005418, 0⟩, ⟨0, 303, 6, 3175265, 3301502, 0, 0, 0⟩, ⟨0, 276, 3, 3301503, 6560000, 0, 0, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (592670, 99809294, 37181418, 19833697884)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_15 : checkProfileCanon true 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_0.symm)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g3_1_16_1 : statsWU 194 68 30 = (194649, 22065056, 8489381, 2941729934) := groupStats_194_68_30
private def ivs_g3_1_16 : List AQInterval := [⟨1, 211, 5, 2097133, 2470219, 28895223791, 28583483908, 0⟩, ⟨1, 212, 5, 2470220, 2581490, 0, 0, 0⟩, ⟨1, 209, 4, 2581491, 3333333, 0, 0, 0⟩, ⟨1, 190, 2, 3333334, 6560000, 0, 0, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (194649, 22065056, 8489381, 2941729934)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_16 : checkProfileCanon true 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_16_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_17_1 : statsWU 193 68 30 = (193440, 21830510, 8435100, 2896228010) := groupStats_193_68_30
private def ivs_g3_1_17 : List AQInterval := [⟨1, 218, 5, 2228204, 2706928, 9468011155, 9153664967, 0⟩, ⟨1, 218, 5, 2706929, 2734028, 0, 0, 0⟩, ⟨1, 194, 3, 2734029, 3608821, 83343569064, 83162147607, 0⟩, ⟨1, 194, 3, 3608822, 3784975, 0, 0, 0⟩, ⟨1, 191, 2, 3784976, 6560000, 0, 0, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (193440, 21830510, 8435100, 2896228010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_17 : checkProfileCanon true 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_17_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_18_1 : statsWU 192 68 30 = (192231, 21597173, 8380819, 2851193969) := groupStats_192_68_30
private def ivs_g3_1_18 : List AQInterval := [⟨1, 222, 5, 2359275, 2782205, 0, 0, 0⟩, ⟨1, 195, 3, 2782206, 3534766, 110101953484, 109911027053, 0⟩, ⟨1, 195, 3, 3534767, 3822886, 0, 0, 0⟩, ⟨1, 193, 2, 3822887, 6560000, 0, 0, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (192231, 21597173, 8380819, 2851193969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_18 : checkProfileCanon true 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_18_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_19_1 : statsWU 191 68 30 = (191022, 21365045, 8326538, 2806625393) := groupStats_191_68_30
private def ivs_g3_1_19 : List AQInterval := [⟨1, 205, 4, 2490346, 2900088, 61791391781, 61542262768, 0⟩, ⟨1, 205, 4, 2900089, 3052980, 0, 0, 0⟩, ⟨1, 200, 3, 3052981, 4008840, 52393169064, 52215587391, 0⟩, ⟨1, 200, 3, 4008841, 4132818, 0, 0, 0⟩, ⟨1, 194, 2, 4132819, 6560000, 0, 0, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (191022, 21365045, 8326538, 2806625393)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_19 : checkProfileCanon true 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_19_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_20_1 : statsWU 190 68 30 = (189813, 21134126, 8272257, 2762519864) := groupStats_190_68_30
private def ivs_g3_1_20 : List AQInterval := [⟨1, 213, 4, 2621417, 3237952, 51231371434, 50975474762, 0⟩, ⟨1, 212, 4, 3237953, 3349389, 0, 0, 0⟩, ⟨1, 208, 3, 3349390, 4585149, 0, 0, 0⟩, ⟨1, 195, 2, 4585150, 6560000, 0, 0, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (189813, 21134126, 8272257, 2762519864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_20 : checkProfileCanon true 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_20_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_21_2 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) := groupStats_279_90_42
private def ivs_g3_1_21 : List AQInterval := [⟨2, 305, 6, 2752488, 3210215, 21159365080, 20269476479, 0⟩, ⟨2, 306, 6, 3210216, 3259486, 0, 0, 0⟩, ⟨2, 308, 5, 3259487, 4233055, 0, 0, 0⟩, ⟨2, 283, 3, 4233056, 6560000, 0, 0, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (495145, 79840551, 28821352, 15240051099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_21 : checkProfileCanon true 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_21_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_22_2 : statsWU 278 90 42 = (493038, 79252698, 28695534, 15076040112) := groupStats_278_90_42
private def ivs_g3_1_22 : List AQInterval := [⟨2, 311, 6, 2883559, 3357281, 0, 0, 0⟩, ⟨2, 312, 6, 3357282, 3387318, 0, 0, 0⟩, ⟨2, 286, 4, 3387319, 4400792, 147700981792, 147119628887, 0⟩, ⟨2, 287, 4, 4400793, 4578814, 0, 0, 0⟩, ⟨2, 284, 3, 4578815, 6560000, 0, 0, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (493038, 79252698, 28695534, 15076040112)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_22 : checkProfileCanon true 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_22_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_23_2 : statsWU 277 90 42 = (490931, 78666952, 28569716, 14913202724) := groupStats_277_90_42
private def ivs_g3_1_23 : List AQInterval := [⟨2, 318, 6, 3014630, 3491373, 0, 0, 0⟩, ⟨2, 319, 6, 3491374, 3516728, 0, 0, 0⟩, ⟨2, 290, 4, 3516729, 4594050, 113988981792, 113411811282, 0⟩, ⟨2, 291, 4, 4594051, 4745557, 0, 0, 0⟩, ⟨2, 285, 3, 4745558, 6560000, 0, 0, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (490931, 78666952, 28569716, 14913202724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_23 : checkProfileCanon true 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_23_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_24_2 : statsWU 276 90 42 = (488824, 78083313, 28443898, 14751534721) := groupStats_276_90_42
private def ivs_g3_1_24 : List AQInterval := [⟨2, 296, 5, 3145701, 3587770, 91866976760, 91131753007, 0⟩, ⟨2, 297, 5, 3587771, 3715993, 0, 0, 0⟩, ⟨2, 295, 4, 3715994, 4822952, 85265772816, 84688602306, 0⟩, ⟨2, 295, 4, 4822953, 4905311, 0, 0, 0⟩, ⟨2, 287, 3, 4905312, 6560000, 0, 0, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (488824, 78083313, 28443898, 14751534721)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_24 : checkProfileCanon true 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_25_2 : statsWU 275 90 42 = (486717, 77501781, 28318080, 14591031889) := groupStats_275_90_42
private def ivs_g3_1_25 : List AQInterval := [⟨2, 305, 5, 3276772, 3916353, 68938931971, 68188771490, 0⟩, ⟨2, 306, 5, 3916354, 4031125, 0, 0, 0⟩, ⟨2, 274, 3, 4031126, 5362310, 218200559906, 217760571952, 0⟩, ⟨2, 274, 3, 5362311, 5634486, 0, 0, 0⟩, ⟨2, 338, 4, 5634487, 6560000, 0, 0, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (486717, 77501781, 28318080, 14591031889)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_25 : checkProfileCanon true 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_25_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_26_2 : statsWU 274 90 42 = (484610, 76922356, 28192262, 14431690014) := groupStats_274_90_42
private def ivs_g3_1_26 : List AQInterval := [⟨2, 311, 5, 3407843, 4131434, 32794920799, 32044809149, 0⟩, ⟨2, 312, 5, 4131435, 4204704, 0, 0, 0⟩, ⟨2, 280, 3, 4204705, 5719215, 207512539710, 207065859924, 0⟩, ⟨2, 280, 3, 5719216, 6012532, 0, 0, 0⟩, ⟨2, 339, 4, 6012533, 6560000, 0, 0, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (484610, 76922356, 28192262, 14431690014)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_26 : checkProfileCanon true 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_26_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_27_2 : statsWU 273 90 42 = (482503, 76345038, 28066444, 14273504882) := groupStats_273_90_42
private def ivs_g3_1_27 : List AQInterval := [⟨2, 316, 5, 3538914, 4300557, 0, 0, 0⟩, ⟨2, 317, 5, 4300558, 4334792, 0, 0, 0⟩, ⟨2, 285, 3, 4334793, 5921976, 234658106054, 234194697085, 0⟩, ⟨2, 284, 3, 5921977, 6233224, 0, 0, 0⟩, ⟨2, 340, 4, 6233225, 6560000, 0, 0, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (482503, 76345038, 28066444, 14273504882)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_27 : checkProfileCanon true 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_28_2 : statsWU 272 90 42 = (480396, 75769827, 27940626, 14116472279) := groupStats_272_90_42
private def ivs_g3_1_28 : List AQInterval := [⟨2, 322, 5, 3669985, 4445202, 0, 0, 0⟩, ⟨2, 323, 5, 4445203, 4475587, 0, 0, 0⟩, ⟨2, 288, 3, 4475588, 6113407, 207688506054, 207228443001, 0⟩, ⟨2, 287, 3, 6113408, 6386862, 0, 0, 0⟩, ⟨2, 290, 3, 6386863, 6560000, 0, 0, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (480396, 75769827, 27940626, 14116472279)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_28 : checkProfileCanon true 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_29_2 : statsWU 271 90 42 = (478289, 75196723, 27814808, 13960587991) := groupStats_271_90_42
private def ivs_g3_1_29 : List AQInterval := [⟨2, 326, 5, 3801056, 4503873, 0, 0, 0⟩, ⟨2, 288, 3, 4503874, 6079428, 207678906054, 207218844192, 0⟩, ⟨2, 288, 3, 6079429, 6418267, 0, 0, 0⟩, ⟨2, 291, 3, 6418268, 6560000, 0, 0, 0⟩]
private def mask_g3_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478289, 75196723, 27814808, 13960587991)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_29 : checkProfileCanon true 29 3 1 ivs_g3_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_29) (mask := mask_g3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_30_2 : statsWU 270 90 42 = (476182, 74625726, 27688990, 13805847804) := groupStats_270_90_42
private def ivs_g3_1_30 : List AQInterval := [⟨2, 299, 4, 3932127, 4657882, 157204901103, 156590335575, 0⟩, ⟨2, 299, 4, 4657883, 4889218, 0, 0, 0⟩, ⟨2, 293, 3, 4889219, 6560000, 0, 0, 0⟩]
private def mask_g3_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476182, 74625726, 27688990, 13805847804)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_30 : checkProfileCanon true 30 3 1 ivs_g3_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_30) (mask := mask_g3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_31_2 : statsWU 269 90 42 = (474075, 74056836, 27563172, 13652247504) := groupStats_269_90_42
private def ivs_g3_1_31 : List AQInterval := [⟨2, 305, 4, 4063198, 4923421, 132728083248, 132109465938, 0⟩, ⟨2, 305, 4, 4923422, 5132505, 0, 0, 0⟩, ⟨2, 292, 3, 5132506, 6560000, 0, 0, 0⟩]
private def mask_g3_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474075, 74056836, 27563172, 13652247504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_31 : checkProfileCanon true 31 3 1 ivs_g3_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_31) (mask := mask_g3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_32_2 : statsWU 268 90 42 = (471968, 73490053, 27437354, 13499782877) := groupStats_268_90_42
private def ivs_g3_1_32 : List AQInterval := [⟨2, 311, 4, 4194269, 5178283, 108094465444, 107471836052, 0⟩, ⟨2, 310, 4, 5178284, 5320809, 0, 0, 0⟩, ⟨2, 292, 3, 5320810, 6560000, 0, 0, 0⟩]
private def mask_g3_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (471968, 73490053, 27437354, 13499782877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_32 : checkProfileCanon true 32 3 1 ivs_g3_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_32) (mask := mask_g3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_33_2 : statsWU 267 90 42 = (469861, 72925377, 27311536, 13348449709) := groupStats_267_90_42
private def ivs_g3_1_33 : List AQInterval := [⟨2, 315, 4, 4325340, 5362731, 74382465444, 73764018447, 0⟩, ⟨2, 315, 4, 5362732, 5493181, 0, 0, 0⟩, ⟨2, 293, 3, 5493182, 6560000, 0, 0, 0⟩]
private def mask_g3_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (469861, 72925377, 27311536, 13348449709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_33 : checkProfileCanon true 33 3 1 ivs_g3_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_33) (mask := mask_g3_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_34_2 : statsWU 266 90 42 = (467754, 72362808, 27185718, 13198243786) := groupStats_266_90_42
private def ivs_g3_1_34 : List AQInterval := [⟨2, 317, 4, 4456411, 5536104, 0, 0, 0⟩, ⟨2, 320, 4, 5536105, 5658404, 0, 0, 0⟩, ⟨2, 293, 3, 5658405, 6560000, 0, 0, 0⟩]
private def mask_g3_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467754, 72362808, 27185718, 13198243786)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_34 : checkProfileCanon true 34 3 1 ivs_g3_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_34) (mask := mask_g3_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_35_2 : statsWU 265 90 42 = (465647, 71802346, 27059900, 13049160894) := groupStats_265_90_42
private def ivs_g3_1_35 : List AQInterval := [⟨2, 323, 4, 4587482, 5733920, 0, 0, 0⟩, ⟨2, 324, 4, 5733921, 5771230, 0, 0, 0⟩, ⟨2, 294, 3, 5771231, 6560000, 0, 0, 0⟩]
private def mask_g3_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465647, 71802346, 27059900, 13049160894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_35 : checkProfileCanon true 35 3 1 ivs_g3_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_35) (mask := mask_g3_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_36_2 : statsWU 264 90 42 = (463540, 71243991, 26934082, 12901196819) := groupStats_264_90_42
private def ivs_g3_1_36 : List AQInterval := [⟨2, 327, 4, 4718553, 5836257, 0, 0, 0⟩, ⟨2, 328, 4, 5836258, 5872428, 0, 0, 0⟩, ⟨2, 295, 3, 5872429, 6560000, 0, 0, 0⟩]
private def mask_g3_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463540, 71243991, 26934082, 12901196819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_36 : checkProfileCanon true 36 3 1 ivs_g3_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_36) (mask := mask_g3_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_37_2 : statsWU 263 90 42 = (461433, 70687743, 26808264, 12754347347) := groupStats_263_90_42
private def ivs_g3_1_37 : List AQInterval := [⟨2, 332, 4, 4849624, 5960455, 0, 0, 0⟩, ⟨2, 296, 3, 5960456, 6560000, 0, 0, 0⟩]
private def mask_g3_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461433, 70687743, 26808264, 12754347347)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_37 : checkProfileCanon true 37 3 1 ivs_g3_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_37) (mask := mask_g3_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_38_2 : statsWU 262 90 42 = (459326, 70133602, 26682446, 12608608264) := groupStats_262_90_42
private def ivs_g3_1_38 : List AQInterval := [⟨2, 294, 3, 4980695, 6077593, 195346085889, 194879548560, 0⟩, ⟨2, 294, 3, 6077594, 6475508, 0, 0, 0⟩, ⟨2, 296, 3, 6475509, 6560000, 0, 0, 0⟩]
private def mask_g3_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459326, 70133602, 26682446, 12608608264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_38 : checkProfileCanon true 38 3 1 ivs_g3_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_38) (mask := mask_g3_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_39_2 : statsWU 261 90 42 = (457219, 69581568, 26556628, 12463975356) := groupStats_261_90_42
private def ivs_g3_1_39 : List AQInterval := [⟨2, 299, 3, 5111766, 6364541, 178488472474, 178018700786, 0⟩, ⟨2, 298, 3, 6364542, 6560000, 0, 0, 0⟩]
private def mask_g3_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457219, 69581568, 26556628, 12463975356)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_39 : checkProfileCanon true 39 3 1 ivs_g3_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_39) (mask := mask_g3_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_40_2 : statsWU 260 90 42 = (455112, 69031641, 26430810, 12320444409) := groupStats_260_90_42
private def ivs_g3_1_40 : List AQInterval := [⟨2, 300, 3, 5242837, 6560000, 99198906054, 98752302492, 0⟩]
private def mask_g3_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455112, 69031641, 26430810, 12320444409)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_40 : checkProfileCanon true 40 3 1 ivs_g3_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_40) (mask := mask_g3_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_41_2 : statsWU 259 90 42 = (453005, 68483821, 26304992, 12178011209) := groupStats_259_90_42
private def ivs_g3_1_41 : List AQInterval := [⟨2, 298, 3, 5373908, 6560000, 0, 0, 0⟩]
private def mask_g3_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (453005, 68483821, 26304992, 12178011209)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_41 : checkProfileCanon true 41 3 1 ivs_g3_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_41) (mask := mask_g3_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_41_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_42_2 : statsWU 258 90 42 = (450898, 67938108, 26179174, 12036671542) := groupStats_258_90_42
private def ivs_g3_1_42 : List AQInterval := [⟨2, 298, 3, 5504979, 6560000, 0, 0, 0⟩]
private def mask_g3_1_42 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (450898, 67938108, 26179174, 12036671542)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_42 : checkProfileCanon true 42 3 1 ivs_g3_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_42) (mask := mask_g3_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_42_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_43_2 : statsWU 257 90 42 = (448791, 67394502, 26053356, 11896421194) := groupStats_257_90_42
private def ivs_g3_1_43 : List AQInterval := [⟨2, 299, 3, 5636050, 6560000, 0, 0, 0⟩]
private def mask_g3_1_43 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (448791, 67394502, 26053356, 11896421194)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_43 : checkProfileCanon true 43 3 1 ivs_g3_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_43) (mask := mask_g3_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_43_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_44_2 : statsWU 256 90 42 = (446684, 66853003, 25927538, 11757255951) := groupStats_256_90_42
private def ivs_g3_1_44 : List AQInterval := [⟨2, 300, 3, 5767121, 6560000, 0, 0, 0⟩]
private def mask_g3_1_44 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (446684, 66853003, 25927538, 11757255951)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_44 : checkProfileCanon true 44 3 1 ivs_g3_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_44) (mask := mask_g3_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_44_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_45_2 : statsWU 255 90 42 = (444577, 66313611, 25801720, 11619171599) := groupStats_255_90_42
private def ivs_g3_1_45 : List AQInterval := [⟨2, 301, 3, 5898192, 6560000, 0, 0, 0⟩]
private def mask_g3_1_45 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (444577, 66313611, 25801720, 11619171599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_45 : checkProfileCanon true 45 3 1 ivs_g3_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_45) (mask := mask_g3_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_45_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_46_2 : statsWU 254 90 42 = (442470, 65776326, 25675902, 11482163924) := groupStats_254_90_42
private def ivs_g3_1_46 : List AQInterval := [⟨2, 302, 3, 6029263, 6560000, 0, 0, 0⟩]
private def mask_g3_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442470, 65776326, 25675902, 11482163924)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_46 : checkProfileCanon true 46 3 1 ivs_g3_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_46) (mask := mask_g3_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 46) (hok : d < 5 ∨ 12 ≤ d) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, hpr_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, hpr_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, hpr_g3_1_4⟩
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g3_1_12, hpr_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, hpr_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, hpr_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, hpr_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, hpr_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, hpr_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, hpr_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, hpr_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, hpr_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, hpr_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, hpr_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, hpr_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, hpr_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, hpr_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, hpr_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, hpr_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, hpr_g3_1_28⟩
  | 29 => exact ⟨ivs_g3_1_29, hpr_g3_1_29⟩
  | 30 => exact ⟨ivs_g3_1_30, hpr_g3_1_30⟩
  | 31 => exact ⟨ivs_g3_1_31, hpr_g3_1_31⟩
  | 32 => exact ⟨ivs_g3_1_32, hpr_g3_1_32⟩
  | 33 => exact ⟨ivs_g3_1_33, hpr_g3_1_33⟩
  | 34 => exact ⟨ivs_g3_1_34, hpr_g3_1_34⟩
  | 35 => exact ⟨ivs_g3_1_35, hpr_g3_1_35⟩
  | 36 => exact ⟨ivs_g3_1_36, hpr_g3_1_36⟩
  | 37 => exact ⟨ivs_g3_1_37, hpr_g3_1_37⟩
  | 38 => exact ⟨ivs_g3_1_38, hpr_g3_1_38⟩
  | 39 => exact ⟨ivs_g3_1_39, hpr_g3_1_39⟩
  | 40 => exact ⟨ivs_g3_1_40, hpr_g3_1_40⟩
  | 41 => exact ⟨ivs_g3_1_41, hpr_g3_1_41⟩
  | 42 => exact ⟨ivs_g3_1_42, hpr_g3_1_42⟩
  | 43 => exact ⟨ivs_g3_1_43, hpr_g3_1_43⟩
  | 44 => exact ⟨ivs_g3_1_44, hpr_g3_1_44⟩
  | 45 => exact ⟨ivs_g3_1_45, hpr_g3_1_45⟩
  | 46 => exact ⟨ivs_g3_1_46, hpr_g3_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
