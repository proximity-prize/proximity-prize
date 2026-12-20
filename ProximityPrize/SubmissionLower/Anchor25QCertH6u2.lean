import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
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

private abbrev pB_g6_2_0 := baseRank_94_45
private abbrev pT_g6_2_0 := tailRank_94_45
private theorem hpT_g6_2_0 : buildWUTables 94 45 = (pB_g6_2_0, pT_g6_2_0) := rank_eq_94_45
private abbrev pB_g6_2_1 := baseRank_65_29
private abbrev pT_g6_2_1 := tailRank_65_29
private theorem hpT_g6_2_1 : buildWUTables 65 29 = (pB_g6_2_1, pT_g6_2_1) := rank_eq_65_29
private abbrev pB_g6_2_2 := baseRank_87_41
private abbrev pT_g6_2_2 := tailRank_87_41
private theorem hpT_g6_2_2 : buildWUTables 87 41 = (pB_g6_2_2, pT_g6_2_2) := rank_eq_87_41
private abbrev pB_g6_2_11 := baseRank_82_41
private abbrev pT_g6_2_11 := tailRank_82_41
private theorem hpT_g6_2_11 : buildWUTables 82 41 = (pB_g6_2_11, pT_g6_2_11) := rank_eq_82_41
private abbrev pB_g6_2_18 := baseRank_85_41
private abbrev pT_g6_2_18 := tailRank_85_41
private theorem hpT_g6_2_18 : buildWUTables 85 41 = (pB_g6_2_18, pT_g6_2_18) := rank_eq_85_41
private abbrev pB_g6_2_37 := baseRank_93_45
private abbrev pT_g6_2_37 := tailRank_93_45
private theorem hpT_g6_2_37 : buildWUTables 93 45 = (pB_g6_2_37, pT_g6_2_37) := rank_eq_93_45
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 18 => (pB_g6_2_18, pT_g6_2_18)
  | 37 => (pB_g6_2_37, pT_g6_2_37)
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 1 => (pB_g6_2_1, pT_g6_2_1)
  | 2 => (pB_g6_2_2, pT_g6_2_2)
  | 11 => (pB_g6_2_11, pT_g6_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_2 : statsWU 296 87 41 = (500409, 84617813, 28244503, 17070970063) := groupStats_296_87_41
private def ivs_g6_2_4 : List AQInterval := [⟨2, 254, 7, 514312, 1311650, 0, 0, 0⟩, ⟨2, 255, 7, 1311651, 1329115, 0, 0, 0⟩, ⟨2, 242, 4, 1329116, 2284072, 332961710046, 332328890061, 0⟩, ⟨2, 242, 4, 2284073, 2694471, 0, 0, 0⟩, ⟨2, 273, 3, 2694472, 6560000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (500409, 84617813, 28244503, 17070970063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon true 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_2 : statsWU 295 87 41 = (498435, 84033509, 28130508, 16898016079) := groupStats_295_87_41
private def ivs_g6_2_5 : List AQInterval := [⟨2, 251, 7, 645383, 1040122, 0, 0, 0⟩, ⟨2, 257, 6, 1040123, 1737464, 95674405554, 94711940589, 0⟩, ⟨2, 257, 6, 1737465, 1845464, 0, 0, 0⟩, ⟨2, 225, 2, 1845465, 6560000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (498435, 84033509, 28130508, 16898016079)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon true 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_2 : statsWU 294 87 41 = (496461, 83451179, 28016513, 16726228729) := groupStats_294_87_41
private def ivs_g6_2_6 : List AQInterval := [⟨2, 257, 7, 776454, 924833, 0, 0, 0⟩, ⟨2, 253, 6, 924834, 1597182, 88893658308, 87952977924, 0⟩, ⟨2, 254, 6, 1597183, 1723927, 0, 0, 0⟩, ⟨2, 250, 4, 1723928, 2770973, 183540981792, 182955182487, 0⟩, ⟨2, 250, 4, 2770974, 2970789, 0, 0, 0⟩, ⟨2, 276, 3, 2970790, 6560000, 0, 0, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (496461, 83451179, 28016513, 16726228729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon true 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_2 : statsWU 293 87 41 = (494487, 82870823, 27902518, 16555604065) := groupStats_293_87_41
private def ivs_g6_2_7 : List AQInterval := [⟨2, 258, 6, 907525, 1649622, 95885592453, 94917900189, 0⟩, ⟨2, 259, 6, 1649623, 1832331, 0, 0, 0⟩, ⟨2, 267, 5, 1832332, 2723173, 0, 0, 0⟩, ⟨2, 278, 3, 2723174, 6560000, 0, 0, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (494487, 82870823, 27902518, 16555604065)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon true 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_7_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_2 : statsWU 292 87 41 = (492513, 82292441, 27788523, 16386138139) := groupStats_292_87_41
private def ivs_g6_2_8 : List AQInterval := [⟨2, 262, 6, 1038596, 1198287, 100563940459, 99575026163, 0⟩, ⟨2, 264, 6, 1198288, 1926179, 0, 0, 0⟩, ⟨2, 265, 6, 1926180, 1952370, 0, 0, 0⟩, ⟨2, 256, 4, 1952371, 2996511, 157678563840, 157088846145, 0⟩, ⟨2, 256, 4, 2996512, 3148985, 0, 0, 0⟩, ⟨2, 279, 3, 3148986, 6560000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (492513, 82292441, 27788523, 16386138139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon true 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_2 : statsWU 291 87 41 = (490539, 81716033, 27674528, 16217827003) := groupStats_291_87_41
private def ivs_g6_2_9 : List AQInterval := [⟨2, 268, 6, 1169667, 1967333, 0, 0, 0⟩, ⟨2, 270, 6, 1967334, 2010089, 0, 0, 0⟩, ⟨2, 260, 4, 2010090, 3124954, 169188927957, 168583536702, 0⟩, ⟨2, 259, 4, 3124955, 3248321, 0, 0, 0⟩, ⟨2, 281, 3, 3248322, 6560000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (490539, 81716033, 27674528, 16217827003)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon true 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_2 : statsWU 290 87 41 = (488565, 81141599, 27560533, 16050666709) := groupStats_290_87_41
private def ivs_g6_2_10 : List AQInterval := [⟨2, 267, 6, 1300738, 1702850, 0, 0, 0⟩, ⟨2, 267, 5, 1702851, 2507836, 101857254104, 101072096485, 0⟩, ⟨2, 268, 5, 2507837, 2669418, 0, 0, 0⟩, ⟨2, 234, 2, 2669419, 6560000, 0, 0, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (488565, 81141599, 27560533, 16050666709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon true 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_10_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_0 : statsWU 294 94 45 = (570400, 96811025, 34737130, 19463990925) := groupStats_294_94_45
private def ivs_g6_2_11 : List AQInterval := [⟨0, 276, 6, 1431809, 1435206, 89062784297, 87933900505, 0⟩, ⟨0, 277, 6, 1435207, 2069501, 29686858912, 28594963610, 0⟩, ⟨0, 278, 6, 2069502, 2160176, 0, 0, 0⟩, ⟨0, 283, 5, 2160177, 3102621, 0, 0, 0⟩, ⟨0, 236, 2, 3102622, 6560000, 0, 0, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (570400, 96811025, 34737130, 19463990925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon true 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_11_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_11 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_41
private def ivs_g6_2_12 : List AQInterval := [⟨11, 254, 5, 1562880, 1750787, 40148301219, 39465915387, 0⟩, ⟨11, 257, 5, 1750788, 2507109, 0, 0, 0⟩, ⟨11, 239, 3, 2507110, 3835770, 116831095272, 116448727104, 0⟩, ⟨11, 239, 3, 3835771, 4171040, 0, 0, 0⟩, ⟨11, 278, 3, 4171041, 6560000, 0, 0, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon true 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_11 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_41
private def ivs_g6_2_13 : List AQInterval := [⟨11, 260, 5, 1693951, 2524183, 0, 0, 0⟩, ⟨11, 262, 5, 2524184, 2581028, 0, 0, 0⟩, ⟨11, 242, 3, 2581029, 4024561, 102719095272, 102339528336, 0⟩, ⟨11, 242, 3, 4024562, 4312742, 0, 0, 0⟩, ⟨11, 279, 3, 4312743, 6560000, 0, 0, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon true 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_2 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) := groupStats_286_87_41
private theorem hst_g6_2_14_11 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_41
private def ivs_g6_2_14 : List AQInterval := [⟨11, 262, 5, 1825022, 2041953, 0, 0, 0⟩, ⟨2, 279, 5, 2041954, 2824301, 29802832041, 29017854660, 0⟩, ⟨2, 259, 3, 2824302, 4290086, 231454919514, 230997251562, 0⟩, ⟨2, 289, 3, 4290087, 6560000, 0, 0, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (480669, 78863603, 27104553, 15393454993)
  | 11 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon true 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_14_2.symm | inr hi => subst hi; exact hst_g6_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_2 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) := groupStats_285_87_41
private def ivs_g6_2_15 : List AQInterval := [⟨2, 277, 5, 1956093, 2051372, 72493999151, 71690668063, 0⟩, ⟨2, 281, 5, 2051373, 2799127, 33438010085, 32643865180, 0⟩, ⟨2, 280, 5, 2799128, 2854784, 0, 0, 0⟩, ⟨2, 282, 4, 2854785, 4107085, 0, 0, 0⟩, ⟨2, 290, 3, 4107086, 6560000, 0, 0, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478695, 78299039, 26990558, 15231989689)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon true 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_15_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_2 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) := groupStats_284_87_41
private def ivs_g6_2_16 : List AQInterval := [⟨2, 283, 5, 2087164, 2865104, 0, 0, 0⟩, ⟨2, 284, 5, 2865105, 2891956, 0, 0, 0⟩, ⟨2, 285, 4, 2891957, 4161190, 26107283248, 25501893581, 0⟩, ⟨2, 285, 4, 4161191, 4198406, 0, 0, 0⟩, ⟨2, 292, 3, 4198407, 6560000, 0, 0, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476721, 77736449, 26876563, 15071651539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon true 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_16_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_0 : statsWU 288 94 45 = (556600, 92788325, 33875320, 18291333625) := groupStats_288_94_45
private def ivs_g6_2_17 : List AQInterval := [⟨0, 291, 5, 2218235, 2981348, 61597684521, 60670797108, 0⟩, ⟨0, 291, 5, 2981349, 3135670, 0, 0, 0⟩, ⟨0, 292, 4, 3135671, 4407348, 0, 0, 0⟩, ⟨0, 294, 3, 4407349, 6560000, 0, 0, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (556600, 92788325, 33875320, 18291333625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon true 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_17_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_0 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) := groupStats_287_94_45
private def ivs_g6_2_18 : List AQInterval := [⟨0, 295, 5, 2349306, 3182752, 0, 0, 0⟩, ⟨0, 296, 5, 3182753, 3208913, 0, 0, 0⟩, ⟨0, 268, 3, 3208914, 4573222, 243438755875, 242914636475, 0⟩, ⟨0, 268, 3, 4573223, 4870401, 0, 0, 0⟩, ⟨0, 295, 3, 4870402, 6560000, 0, 0, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554300, 92125925, 33731685, 18100562425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon true 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_18_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_0 : statsWU 286 94 45 = (552000, 91465825, 33588050, 17911113725) := groupStats_286_94_45
private def ivs_g6_2_19 : List AQInterval := [⟨0, 294, 5, 2480377, 2767218, 0, 0, 0⟩, ⟨0, 281, 4, 2767219, 3660364, 154663843454, 153947306491, 0⟩, ⟨0, 283, 4, 3660365, 3954030, 0, 0, 0⟩, ⟨0, 256, 2, 3954031, 6389049, 423259973169, 422879210469, 0⟩, ⟨0, 253, 2, 6389050, 6560000, 0, 0, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552000, 91465825, 33588050, 17911113725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon true 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_19_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_0 : statsWU 285 94 45 = (549700, 90808025, 33444415, 17722982925) := groupStats_285_94_45
private theorem hst_g6_2_20_11 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_41
private theorem hst_g6_2_20_18 : statsWU 254 85 41 = (401625, 59242680, 22083460, 10313178120) := groupStats_254_85_41
private def ivs_g6_2_20 : List AQInterval := [⟨0, 299, 5, 2611448, 2646752, 0, 0, 0⟩, ⟨18, 260, 4, 2646753, 3596357, 66193847950, 65648871758, 0⟩, ⟨11, 267, 3, 3596358, 5361137, 52007034636, 51613461540, 0⟩, ⟨11, 289, 3, 5361138, 6560000, 0, 0, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 18))))
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (549700, 90808025, 33444415, 17722982925)
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | 18 => (401625, 59242680, 22083460, 10313178120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon true 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_2_11.symm | inr hi => subst hi; exact hpT_g6_2_18.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_2_20_11.symm | inr hi => subst hi; exact hst_g6_2_20_18.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_11 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private def ivs_g6_2_21 : List AQInterval := [⟨11, 270, 4, 2742519, 3619636, 17550668757, 17018681214, 0⟩, ⟨11, 271, 4, 3619637, 3759345, 0, 0, 0⟩, ⟨11, 268, 3, 3759346, 5580127, 0, 0, 0⟩, ⟨11, 289, 3, 5580128, 6560000, 0, 0, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon true 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_11 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private def ivs_g6_2_22 : List AQInterval := [⟨11, 274, 4, 2873590, 3790136, 0, 0, 0⟩, ⟨11, 275, 4, 3790137, 3825168, 0, 0, 0⟩, ⟨11, 236, 2, 3825169, 5512291, 176151394824, 175876173780, 0⟩, ⟨11, 236, 2, 5512292, 6518779, 0, 0, 0⟩, ⟨11, 237, 2, 6518780, 6560000, 0, 0, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon true 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_2 : statsWU 277 87 41 = (462903, 73853591, 26078598, 13980513169) := groupStats_277_87_41
private theorem hst_g6_2_23_11 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private def ivs_g6_2_23 : List AQInterval := [⟨11, 275, 4, 3004661, 3222379, 0, 0, 0⟩, ⟨2, 292, 4, 3222380, 4207729, 0, 0, 0⟩, ⟨2, 257, 2, 4207730, 6553108, 307823281920, 307500014745, 0⟩, ⟨2, 311, 3, 6553109, 6560000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462903, 73853591, 26078598, 13980513169)
  | 11 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon true 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_23_2.symm | inr hi => subst hi; exact hst_g6_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_2 : statsWU 276 87 41 = (460929, 73306793, 25964603, 13829050123) := groupStats_276_87_41
private def ivs_g6_2_24 : List AQInterval := [⟨2, 292, 4, 3135732, 4004084, 44321621225, 43689348703, 0⟩, ⟨2, 291, 4, 4004085, 4112616, 0, 0, 0⟩, ⟨2, 285, 3, 4112617, 5866761, 0, 0, 0⟩, ⟨2, 286, 3, 5866762, 5921085, 0, 0, 0⟩, ⟨2, 299, 3, 5921086, 6560000, 0, 0, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460929, 73306793, 25964603, 13829050123)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon true 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_2 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) := groupStats_275_87_41
private def ivs_g6_2_25 : List AQInterval := [⟨2, 296, 4, 3266803, 4175834, 12737621225, 12109267093, 0⟩, ⟨2, 296, 4, 4175835, 4221703, 0, 0, 0⟩, ⟨2, 288, 3, 4221704, 5997205, 0, 0, 0⟩, ⟨2, 289, 3, 5997206, 6050433, 0, 0, 0⟩, ⟨2, 300, 3, 6050434, 6560000, 0, 0, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458955, 72761969, 25850608, 13678678699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon true 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_25_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_2 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) := groupStats_274_87_41
private def ivs_g6_2_26 : List AQInterval := [⟨2, 298, 4, 3397874, 4145210, 0, 0, 0⟩, ⟨2, 288, 3, 4145211, 5780947, 84699665778, 84238871451, 0⟩, ⟨2, 288, 3, 5780948, 5964736, 0, 0, 0⟩, ⟨2, 300, 3, 5964737, 6560000, 0, 0, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456981, 72219119, 25736613, 13529394949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon true 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_0 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) := groupStats_278_94_45
private def ivs_g6_2_27 : List AQInterval := [⟨0, 310, 4, 3528945, 4692283, 0, 0, 0⟩, ⟨0, 302, 3, 4692284, 6560000, 0, 0, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (533600, 86267825, 32438970, 16442582125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon true 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_0 : statsWU 277 94 45 = (531300, 85628425, 32295335, 16264828925) := groupStats_277_94_45
private def ivs_g6_2_28 : List AQInterval := [⟨0, 314, 4, 3660016, 4696267, 0, 0, 0⟩, ⟨0, 302, 3, 4696268, 6560000, 0, 0, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531300, 85628425, 32295335, 16264828925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon true 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_0 : statsWU 276 94 45 = (529000, 84991325, 32151700, 16088352225) := groupStats_276_94_45
private def ivs_g6_2_29 : List AQInterval := [⟨0, 309, 4, 3791087, 4229576, 0, 0, 0⟩, ⟨0, 292, 3, 4229577, 5843760, 94328309470, 93804266294, 0⟩, ⟨0, 294, 3, 5843761, 6122156, 0, 0, 0⟩, ⟨0, 303, 3, 6122157, 6560000, 0, 0, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529000, 84991325, 32151700, 16088352225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon true 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_0 : statsWU 275 94 45 = (526700, 84356525, 32008065, 15913147425) := groupStats_275_94_45
private def ivs_g6_2_30 : List AQInterval := [⟨0, 312, 4, 3922158, 4031247, 0, 0, 0⟩, ⟨0, 281, 3, 4031248, 4980427, 172673924901, 172146288081, 0⟩, ⟨0, 283, 3, 4980428, 5416853, 0, 0, 0⟩, ⟨0, 303, 3, 5416854, 6560000, 0, 0, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526700, 84356525, 32008065, 15913147425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon true 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_1 : statsWU 179 65 29 = (163725, 17209070, 6822365, 2121059780) := groupStats_179_65_29
private theorem hst_g6_2_31_11 : statsWU 253 82 41 = (375732, 54973443, 19960563, 9518718195) := groupStats_253_82_41
private def ivs_g6_2_31 : List AQInterval := [⟨11, 272, 3, 4053229, 5145672, 41121022573, 40724821337, 0⟩, ⟨1, 212, 2, 5145673, 6560000, 0, 0, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 1) || (((i == 11)))
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163725, 17209070, 6822365, 2121059780)
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon true 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_1.symm | inr hi => subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_31_1.symm | inr hi => subst hi; exact hst_g6_2_31_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_1 : statsWU 178 65 29 = (162615, 17010380, 6774690, 2085494270) := groupStats_178_65_29
private def ivs_g6_2_32 : List AQInterval := [⟨1, 200, 2, 4184300, 5351899, 46348490778, 46219979496, 0⟩, ⟨1, 200, 2, 5351900, 5715547, 0, 0, 0⟩, ⟨1, 213, 2, 5715548, 6560000, 0, 0, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162615, 17010380, 6774690, 2085494270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon true 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_33_2 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) := groupStats_267_87_41
private theorem hst_g6_2_33_37 : statsWU 273 93 45 = (512785, 81493370, 30845185, 15258903800) := groupStats_273_93_45
private def ivs_g6_2_33 : List AQInterval := [⟨37, 293, 3, 4315371, 6328156, 133061099199, 132528173148, 0⟩, ⟨2, 315, 3, 6328157, 6560000, 0, 0, 0⟩]
private def mask_g6_2_33 (i : Nat) : Bool := (i == 2) || (((i == 37)))
private def pSt_g6_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (443163, 68474441, 24938648, 12514531939)
  | 37 => (512785, 81493370, 30845185, 15258903800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_33 : checkProfileCanon true 33 6 2 ivs_g6_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_33) (mask := mask_g6_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_2_2.symm | inr hi => subst hi; exact hpT_g6_2_37.symm)
    (by intro i hi; unfold mask_g6_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_2_33_2.symm | inr hi => subst hi; exact hst_g6_2_33_37.symm)
    (by decide +kernel)

private theorem hst_g6_2_34_2 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private def ivs_g6_2_34 : List AQInterval := [⟨2, 292, 3, 4446442, 5560484, 97243639094, 96770694979, 0⟩, ⟨2, 292, 3, 5560485, 5868584, 0, 0, 0⟩, ⟨2, 306, 3, 5868585, 6560000, 0, 0, 0⟩]
private def mask_g6_2_34 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (441189, 67947383, 24824653, 12373807453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_34 : checkProfileCanon true 34 6 2 ivs_g6_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_34) (mask := mask_g6_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_34_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_35_2 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := groupStats_265_87_41
private def ivs_g6_2_35 : List AQInterval := [⟨2, 297, 3, 4577513, 5816965, 78744425826, 78268509372, 0⟩, ⟨2, 296, 3, 5816966, 6037008, 0, 0, 0⟩, ⟨2, 307, 3, 6037009, 6560000, 0, 0, 0⟩]
private def mask_g6_2_35 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439215, 67422299, 24710658, 12234135109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_35 : checkProfileCanon true 35 6 2 ivs_g6_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_35) (mask := mask_g6_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_35_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_36_2 : statsWU 264 87 41 = (437241, 66899189, 24596663, 12095510959) := groupStats_264_87_41
private def ivs_g6_2_36 : List AQInterval := [⟨2, 298, 3, 4708584, 6055915, 11438859091, 10984498943, 0⟩, ⟨2, 299, 3, 6055916, 6138605, 0, 0, 0⟩, ⟨2, 308, 3, 6138606, 6557979, 0, 0, 0⟩, ⟨2, 309, 3, 6557980, 6560000, 0, 0, 0⟩]
private def mask_g6_2_36 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437241, 66899189, 24596663, 12095510959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_36 : checkProfileCanon true 36 6 2 ivs_g6_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_36) (mask := mask_g6_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_36_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_37_2 : statsWU 263 87 41 = (435267, 66378053, 24482668, 11957931055) := groupStats_263_87_41
private def ivs_g6_2_37 : List AQInterval := [⟨2, 302, 3, 4839655, 6231460, 0, 0, 0⟩, ⟨2, 303, 3, 6231461, 6279791, 0, 0, 0⟩, ⟨2, 310, 3, 6279792, 6560000, 0, 0, 0⟩]
private def mask_g6_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435267, 66378053, 24482668, 11957931055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_37 : checkProfileCanon true 37 6 2 ivs_g6_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_37) (mask := mask_g6_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_38_2 : statsWU 262 87 41 = (433293, 65858891, 24368673, 11821391449) := groupStats_262_87_41
private def ivs_g6_2_38 : List AQInterval := [⟨2, 306, 3, 4970726, 6357089, 0, 0, 0⟩, ⟨2, 307, 3, 6357090, 6399581, 0, 0, 0⟩, ⟨2, 311, 3, 6399582, 6560000, 0, 0, 0⟩]
private def mask_g6_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433293, 65858891, 24368673, 11821391449)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_38 : checkProfileCanon true 38 6 2 ivs_g6_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_38) (mask := mask_g6_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_39_2 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) := groupStats_261_87_41
private def ivs_g6_2_39 : List AQInterval := [⟨2, 309, 3, 5101797, 6406982, 0, 0, 0⟩, ⟨2, 314, 3, 6406983, 6560000, 0, 0, 0⟩]
private def mask_g6_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431319, 65341703, 24254678, 11685888193)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_39 : checkProfileCanon true 39 6 2 ivs_g6_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_39) (mask := mask_g6_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_40_2 : statsWU 260 87 41 = (429345, 64826489, 24140683, 11551417339) := groupStats_260_87_41
private def ivs_g6_2_40 : List AQInterval := [⟨2, 312, 3, 5232868, 6407524, 0, 0, 0⟩, ⟨2, 268, 2, 6407525, 6560000, 77020122312, 76741524783, 0⟩]
private def mask_g6_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429345, 64826489, 24140683, 11551417339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_40 : checkProfileCanon true 40 6 2 ivs_g6_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_40) (mask := mask_g6_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_41_2 : statsWU 259 87 41 = (427371, 64313249, 24026688, 11417974939) := groupStats_259_87_41
private def ivs_g6_2_41 : List AQInterval := [⟨2, 307, 3, 5363939, 6040522, 0, 0, 0⟩, ⟨2, 265, 2, 6040523, 6560000, 119509717824, 119224067193, 0⟩]
private def mask_g6_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g6_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427371, 64313249, 24026688, 11417974939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_41 : checkProfileCanon true 41 6 2 ivs_g6_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_41) (mask := mask_g6_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_2.symm)
    (by intro i hi; unfold mask_g6_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_41_2.symm)
    (by decide +kernel)

private theorem hst_g6_2_42_1 : statsWU 168 65 29 = (151515, 15084530, 6297940, 1751267720) := groupStats_168_65_29
private def ivs_g6_2_42 : List AQInterval := [⟨1, 215, 2, 5495010, 5914680, 0, 0, 0⟩, ⟨1, 175, 1, 5914681, 6560000, 92691060275, 92624089948, 0⟩]
private def mask_g6_2_42 (i : Nat) : Bool := (i == 1)
private def pSt_g6_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (151515, 15084530, 6297940, 1751267720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_42 : checkProfileCanon true 42 6 2 ivs_g6_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_42) (mask := mask_g6_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_1.symm)
    (by intro i hi; unfold mask_g6_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_42_1.symm)
    (by decide +kernel)

private theorem hst_g6_2_43_0 : statsWU 262 94 45 = (496800, 76313425, 30140810, 13749134925) := groupStats_262_94_45
private def ivs_g6_2_43 : List AQInterval := [⟨0, 316, 3, 5626081, 6560000, 0, 0, 0⟩]
private def mask_g6_2_43 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496800, 76313425, 30140810, 13749134925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_43 : checkProfileCanon true 43 6 2 ivs_g6_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_43) (mask := mask_g6_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_43_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_44_0 : statsWU 261 94 45 = (494500, 75710825, 29997175, 13591253725) := groupStats_261_94_45
private def ivs_g6_2_44 : List AQInterval := [⟨0, 319, 3, 5757152, 6508673, 0, 0, 0⟩, ⟨0, 274, 2, 6508674, 6560000, 92236014624, 91912777224, 0⟩]
private def mask_g6_2_44 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494500, 75710825, 29997175, 13591253725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_44 : checkProfileCanon true 44 6 2 ivs_g6_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_44) (mask := mask_g6_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_44_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_45_0 : statsWU 260 94 45 = (492200, 75110525, 29853540, 13434575425) := groupStats_260_94_45
private def ivs_g6_2_45 : List AQInterval := [⟨0, 270, 2, 5888223, 6560000, 202251993888, 201906875436, 0⟩]
private def mask_g6_2_45 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492200, 75110525, 29853540, 13434575425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_45 : checkProfileCanon true 45 6 2 ivs_g6_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_45) (mask := mask_g6_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_45_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_46_0 : statsWU 259 94 45 = (489900, 74512525, 29709905, 13279095425) := groupStats_259_94_45
private def ivs_g6_2_46 : List AQInterval := [⟨0, 270, 2, 6019294, 6560000, 169346404256, 169009484251, 0⟩]
private def mask_g6_2_46 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (489900, 74512525, 29709905, 13279095425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_46 : checkProfileCanon true 46 6 2 ivs_g6_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_46) (mask := mask_g6_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_46_0.symm)
    (by decide +kernel)

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, hpr_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, hpr_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, hpr_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, hpr_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, hpr_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, hpr_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, hpr_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, hpr_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, hpr_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, hpr_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, hpr_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, hpr_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, hpr_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, hpr_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, hpr_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, hpr_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, hpr_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, hpr_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, hpr_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, hpr_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, hpr_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, hpr_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, hpr_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, hpr_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, hpr_g6_2_28⟩
  | 29 => exact ⟨ivs_g6_2_29, hpr_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, hpr_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, hpr_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, hpr_g6_2_32⟩
  | 33 => exact ⟨ivs_g6_2_33, hpr_g6_2_33⟩
  | 34 => exact ⟨ivs_g6_2_34, hpr_g6_2_34⟩
  | 35 => exact ⟨ivs_g6_2_35, hpr_g6_2_35⟩
  | 36 => exact ⟨ivs_g6_2_36, hpr_g6_2_36⟩
  | 37 => exact ⟨ivs_g6_2_37, hpr_g6_2_37⟩
  | 38 => exact ⟨ivs_g6_2_38, hpr_g6_2_38⟩
  | 39 => exact ⟨ivs_g6_2_39, hpr_g6_2_39⟩
  | 40 => exact ⟨ivs_g6_2_40, hpr_g6_2_40⟩
  | 41 => exact ⟨ivs_g6_2_41, hpr_g6_2_41⟩
  | 42 => exact ⟨ivs_g6_2_42, hpr_g6_2_42⟩
  | 43 => exact ⟨ivs_g6_2_43, hpr_g6_2_43⟩
  | 44 => exact ⟨ivs_g6_2_44, hpr_g6_2_44⟩
  | 45 => exact ⟨ivs_g6_2_45, hpr_g6_2_45⟩
  | 46 => exact ⟨ivs_g6_2_46, hpr_g6_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
