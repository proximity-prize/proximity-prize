import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup14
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

private abbrev pB_g2_1_0 := baseRank_98_46
private abbrev pT_g2_1_0 := tailRank_98_46
private theorem hpT_g2_1_0 : buildWUTables 98 46 = (pB_g2_1_0, pT_g2_1_0) := rank_eq_98_46
private abbrev pB_g2_1_1 := baseRank_69_30
private abbrev pT_g2_1_1 := tailRank_69_30
private theorem hpT_g2_1_1 : buildWUTables 69 30 = (pB_g2_1_1, pT_g2_1_1) := rank_eq_69_30
private abbrev pB_g2_1_2 := baseRank_91_42
private abbrev pT_g2_1_2 := tailRank_91_42
private theorem hpT_g2_1_2 : buildWUTables 91 42 = (pB_g2_1_2, pT_g2_1_2) := rank_eq_91_42
private def pTbl_g2_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g2_1_0, pT_g2_1_0)
  | 1 => (pB_g2_1_1, pT_g2_1_1)
  | 2 => (pB_g2_1_2, pT_g2_1_2)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_12_0 : statsWU 293 98 46 = (610295, 103839826, 38662482, 20847831642) := groupStats_293_98_46
private def ivs_g2_1_12 : List AQInterval := [⟨0, 315, 11, 1576199, 1801810, 33317040895, 30429189060, 0⟩, ⟨0, 312, 9, 1801811, 2281553, 85707198292, 83376334568, 0⟩, ⟨0, 213, 1, 2281554, 6560000, 915528838777, 915497433636, 0⟩]
private def mask_g2_1_12 (i : Nat) : Bool := (i == 0)
private def pSt_g2_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (610295, 103839826, 38662482, 20847831642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_12 : checkProfileCanon true 12 2 1 ivs_g2_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_12) (mask := mask_g2_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_0.symm)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_12_0.symm)
    (by decide +kernel)

private theorem hst_g2_1_13_1 : statsWU 197 69 30 = (202740, 23334940, 8960240, 3158957040) := groupStats_197_69_30
private def ivs_g2_1_13 : List AQInterval := [⟨1, 222, 7, 1707270, 2038357, 10281557315, 9647966536, 0⟩, ⟨1, 208, 5, 2038358, 2612728, 36557805077, 36129922492, 0⟩, ⟨1, 150, 1, 2612729, 6560000, 133378720624, 133641136725, 0⟩]
private def mask_g2_1_13 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (202740, 23334940, 8960240, 3158957040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_13 : checkProfileCanon true 13 2 1 ivs_g2_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_13) (mask := mask_g2_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_13_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_14_1 : statsWU 196 69 30 = (201500, 23090660, 8903820, 3110833880) := groupStats_196_69_30
private def ivs_g2_1_14 : List AQInterval := [⟨1, 213, 6, 1838341, 2192718, 29726362749, 29207349719, 0⟩, ⟨1, 214, 5, 2192719, 2823629, 20815813147, 20195817435, 0⟩, ⟨1, 184, 2, 2823630, 6560000, 0, 0, 0⟩]
private def mask_g2_1_14 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (201500, 23090660, 8903820, 3110833880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_14 : checkProfileCanon true 14 2 1 ivs_g2_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_14) (mask := mask_g2_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_14_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_15_1 : statsWU 195 69 30 = (200260, 22847620, 8847400, 3063198040) := groupStats_195_69_30
private def ivs_g2_1_15 : List AQInterval := [⟨1, 220, 6, 1969412, 2408754, 2991581806, 2461366826, 0⟩, ⟨1, 204, 4, 2408755, 3158477, 60543581722, 60068858884, 0⟩, ⟨1, 185, 2, 3158478, 6560000, 0, 0, 0⟩]
private def mask_g2_1_15 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (200260, 22847620, 8847400, 3063198040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_15 : checkProfileCanon true 15 2 1 ivs_g2_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_15) (mask := mask_g2_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_15_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_16_1 : statsWU 194 69 30 = (199020, 22605820, 8790980, 3016047040) := groupStats_194_69_30
private def ivs_g2_1_16 : List AQInterval := [⟨1, 227, 6, 2100483, 2566161, 568942555, 20321898, 0⟩, ⟨1, 210, 4, 2566162, 3398990, 60623143365, 59943471005, 0⟩, ⟨1, 187, 2, 3398991, 6560000, 0, 0, 0⟩]
private def mask_g2_1_16 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (199020, 22605820, 8790980, 3016047040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_16 : checkProfileCanon true 16 2 1 ivs_g2_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_16) (mask := mask_g2_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_16_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_17_2 : statsWU 283 91 42 = (512775, 83833875, 30162006, 16229235225) := groupStats_283_91_42
private def ivs_g2_1_17 : List AQInterval := [⟨2, 309, 8, 2231554, 2494952, 14211435311, 12597396271, 0⟩, ⟨2, 314, 7, 2494953, 3100196, 42502050482, 40948446421, 0⟩, ⟨2, 214, 1, 3100197, 6560000, 679152456088, 679059139832, 0⟩]
private def mask_g2_1_17 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (512775, 83833875, 30162006, 16229235225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_17 : checkProfileCanon true 17 2 1 ivs_g2_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_17) (mask := mask_g2_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_17_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_18_1 : statsWU 192 69 30 = (196540, 22125940, 8678140, 2923189640) := groupStats_192_69_30
private def ivs_g2_1_18 : List AQInterval := [⟨1, 222, 5, 2362625, 2971225, 29504552781, 29048211109, 0⟩, ⟨1, 177, 2, 2971226, 4212004, 183937447894, 183491321548, 0⟩, ⟨1, 238, 3, 4212005, 6560000, 0, 0, 0⟩]
private def mask_g2_1_18 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (196540, 22125940, 8678140, 2923189640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_18 : checkProfileCanon true 18 2 1 ivs_g2_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_18) (mask := mask_g2_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_18_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_19_2 : statsWU 281 91 42 = (508475, 82619125, 29902544, 15886067275) := groupStats_281_91_42
private def ivs_g2_1_19 : List AQInterval := [⟨2, 305, 7, 2493696, 2792529, 28464008427, 21648699377, 0⟩, ⟨2, 309, 6, 2792530, 3505974, 101500323274, 98141190951, 0⟩, ⟨2, 236, 2, 3505975, 6560000, 156301630743, 156110525911, 0⟩]
private def mask_g2_1_19 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (508475, 82619125, 29902544, 15886067275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_19 : checkProfileCanon true 19 2 1 ivs_g2_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_19) (mask := mask_g2_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_19_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_20_2 : statsWU 280 91 42 = (506325, 82014975, 29772813, 15716301125) := groupStats_280_91_42
private def ivs_g2_1_20 : List AQInterval := [⟨2, 317, 7, 2624767, 3057869, 60762794204, 59182182926, 0⟩, ⟨2, 298, 5, 3057870, 3922037, 148700189219, 146905552093, 0⟩, ⟨2, 277, 3, 3922038, 6560000, 0, 0, 0⟩]
private def mask_g2_1_20 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (506325, 82014975, 29772813, 15716301125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_20 : checkProfileCanon true 20 2 1 ivs_g2_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_20) (mask := mask_g2_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_20_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_21_2 : statsWU 279 91 42 = (504175, 81412975, 29643082, 15547741125) := groupStats_279_91_42
private def ivs_g2_1_21 : List AQInterval := [⟨2, 324, 7, 2755838, 3245410, 0, 0, 0⟩, ⟨2, 306, 5, 3245411, 4198427, 128145545015, 126258303314, 0⟩, ⟨2, 278, 3, 4198428, 6560000, 0, 0, 0⟩]
private def mask_g2_1_21 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (504175, 81412975, 29643082, 15547741125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_21 : checkProfileCanon true 21 2 1 ivs_g2_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_21) (mask := mask_g2_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_21_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_22_2 : statsWU 278 91 42 = (502025, 80813125, 29513351, 15380382975) := groupStats_278_91_42
private def ivs_g2_1_22 : List AQInterval := [⟨2, 307, 6, 2886909, 3368051, 67597597762, 66352308357, 0⟩, ⟨2, 310, 5, 3368052, 4349550, 86574329975, 85172951326, 0⟩, ⟨2, 280, 3, 4349551, 6560000, 0, 0, 0⟩]
private def mask_g2_1_22 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (502025, 80813125, 29513351, 15380382975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_22 : checkProfileCanon true 22 2 1 ivs_g2_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_22) (mask := mask_g2_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_22_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_23_2 : statsWU 277 91 42 = (499875, 80215425, 29383620, 15214222375) := groupStats_277_91_42
private def ivs_g2_1_23 : List AQInterval := [⟨2, 314, 6, 3017980, 3581238, 30357130682, 29071252525, 0⟩, ⟨2, 291, 4, 3581239, 4698462, 191331540111, 190101178115, 0⟩, ⟨2, 329, 4, 4698463, 6560000, 0, 0, 0⟩]
private def mask_g2_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499875, 80215425, 29383620, 15214222375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_23 : checkProfileCanon true 23 2 1 ivs_g2_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_23) (mask := mask_g2_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_23_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_24_2 : statsWU 276 91 42 = (497725, 79619875, 29253889, 15049255025) := groupStats_276_91_42
private def ivs_g2_1_24 : List AQInterval := [⟨2, 322, 6, 3149051, 3770595, 40209120953, 38812168574, 0⟩, ⟨2, 298, 4, 3770596, 5002008, 176753166083, 175477179224, 0⟩, ⟨2, 330, 4, 5002009, 6560000, 0, 0, 0⟩]
private def mask_g2_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (497725, 79619875, 29253889, 15049255025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_24 : checkProfileCanon true 24 2 1 ivs_g2_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_24) (mask := mask_g2_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_25_2 : statsWU 275 91 42 = (495575, 79026475, 29124158, 14885476625) := groupStats_275_91_42
private def ivs_g2_1_25 : List AQInterval := [⟨2, 328, 6, 3280122, 3936338, 6283453246, 4903146152, 0⟩, ⟨2, 272, 3, 3936339, 5287862, 296830907953, 295947895348, 0⟩, ⟨2, 332, 4, 5287863, 6560000, 0, 0, 0⟩]
private def mask_g2_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (495575, 79026475, 29124158, 14885476625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_25 : checkProfileCanon true 25 2 1 ivs_g2_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_25) (mask := mask_g2_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_25_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_26_2 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) := groupStats_274_91_42
private def ivs_g2_1_26 : List AQInterval := [⟨2, 306, 5, 3411193, 4057165, 103859024778, 102464057645, 0⟩, ⟨2, 274, 3, 4057166, 5426989, 262983199158, 262140356612, 0⟩, ⟨2, 333, 4, 5426990, 6560000, 0, 0, 0⟩]
private def mask_g2_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (493425, 78435225, 28994427, 14722882875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_26 : checkProfileCanon true 26 2 1 ivs_g2_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_26) (mask := mask_g2_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_26_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_27_2 : statsWU 273 91 42 = (491275, 77846125, 28864696, 14561469475) := groupStats_273_91_42
private def ivs_g2_1_27 : List AQInterval := [⟨2, 312, 5, 3542264, 4282396, 66897304213, 65545631819, 0⟩, ⟨2, 281, 3, 4282397, 5873062, 240779106973, 239868631593, 0⟩, ⟨2, 333, 4, 5873063, 6560000, 0, 0, 0⟩]
private def mask_g2_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491275, 77846125, 28864696, 14561469475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_27 : checkProfileCanon true 27 2 1 ivs_g2_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_27) (mask := mask_g2_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_28_2 : statsWU 272 91 42 = (489125, 77259175, 28734965, 14401232125) := groupStats_272_91_42
private def ivs_g2_1_28 : List AQInterval := [⟨2, 318, 5, 3673335, 4476469, 50175590460, 48325560999, 0⟩, ⟨2, 253, 2, 4476470, 6535769, 450969175589, 450156669851, 0⟩, ⟨2, 343, 4, 6535770, 6560000, 0, 0, 0⟩]
private def mask_g2_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489125, 77259175, 28734965, 14401232125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_28 : checkProfileCanon true 28 2 1 ivs_g2_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_28) (mask := mask_g2_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_29_2 : statsWU 271 91 42 = (486975, 76674375, 28605234, 14242166525) := groupStats_271_91_42
private def ivs_g2_1_29 : List AQInterval := [⟨2, 324, 5, 3804406, 4661994, 35517223689, 33907897075, 0⟩, ⟨2, 251, 2, 4661995, 6560000, 333709047602, 333279893627, 0⟩]
private def mask_g2_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (486975, 76674375, 28605234, 14242166525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_29 : checkProfileCanon true 29 2 1 ivs_g2_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_29) (mask := mask_g2_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_30_2 : statsWU 270 91 42 = (484825, 76091725, 28475503, 14084268375) := groupStats_270_91_42
private def ivs_g2_1_30 : List AQInterval := [⟨2, 330, 5, 3935477, 4829649, 28246612288, 27089866273, 0⟩, ⟨2, 289, 3, 4829650, 6560000, 23139292474, 22542662008, 0⟩]
private def mask_g2_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (484825, 76091725, 28475503, 14084268375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_30 : checkProfileCanon true 30 2 1 ivs_g2_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_30) (mask := mask_g2_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_31_2 : statsWU 269 91 42 = (482675, 75511225, 28345772, 13927533375) := groupStats_269_91_42
private def ivs_g2_1_31 : List AQInterval := [⟨2, 334, 5, 4066548, 4953032, 0, 0, 0⟩, ⟨2, 289, 3, 4953033, 6560000, 0, 0, 0⟩]
private def mask_g2_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (482675, 75511225, 28345772, 13927533375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_31 : checkProfileCanon true 31 2 1 ivs_g2_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_31) (mask := mask_g2_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_32_2 : statsWU 268 91 42 = (480525, 74932875, 28216041, 13771957225) := groupStats_268_91_42
private def ivs_g2_1_32 : List AQInterval := [⟨2, 306, 4, 4197619, 5144324, 132648581981, 130826136007, 0⟩, ⟨2, 337, 4, 5144325, 6560000, 0, 0, 0⟩]
private def mask_g2_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (480525, 74932875, 28216041, 13771957225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_32 : checkProfileCanon true 32 2 1 ivs_g2_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_32) (mask := mask_g2_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_33_2 : statsWU 267 91 42 = (478375, 74356675, 28086310, 13617535625) := groupStats_267_91_42
private def ivs_g2_1_33 : List AQInterval := [⟨2, 311, 4, 4328690, 5358178, 111415104065, 109868435776, 0⟩, ⟨2, 338, 4, 5358179, 6560000, 0, 0, 0⟩]
private def mask_g2_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478375, 74356675, 28086310, 13617535625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_33 : checkProfileCanon true 33 2 1 ivs_g2_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_33) (mask := mask_g2_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_34_2 : statsWU 266 91 42 = (476225, 73782625, 27956579, 13464264275) := groupStats_266_91_42
private def ivs_g2_1_34 : List AQInterval := [⟨2, 317, 4, 4459761, 5569175, 114555557115, 112180084322, 0⟩, ⟨2, 338, 4, 5569176, 6560000, 0, 0, 0⟩]
private def mask_g2_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476225, 73782625, 27956579, 13464264275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_34 : checkProfileCanon true 34 2 1 ivs_g2_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_34) (mask := mask_g2_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_35_2 : statsWU 265 91 42 = (474075, 73210725, 27826848, 13312138875) := groupStats_265_91_42
private def ivs_g2_1_35 : List AQInterval := [⟨2, 321, 4, 4590832, 5759403, 76578275380, 75458005336, 0⟩, ⟨2, 339, 4, 5759404, 6560000, 0, 0, 0⟩]
private def mask_g2_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474075, 73210725, 27826848, 13312138875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_35 : checkProfileCanon true 35 2 1 ivs_g2_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_35) (mask := mask_g2_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_36_2 : statsWU 264 91 42 = (471925, 72640975, 27697117, 13161155125) := groupStats_264_91_42
private def ivs_g2_1_36 : List AQInterval := [⟨2, 325, 4, 4721903, 5939730, 43174400985, 42259229266, 0⟩, ⟨2, 340, 4, 5939731, 6560000, 0, 0, 0⟩]
private def mask_g2_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (471925, 72640975, 27697117, 13161155125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_36 : checkProfileCanon true 36 2 1 ivs_g2_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_36) (mask := mask_g2_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_37_2 : statsWU 263 91 42 = (469775, 72073375, 27567386, 13011308725) := groupStats_263_91_42
private def ivs_g2_1_37 : List AQInterval := [⟨2, 329, 4, 4852974, 6099509, 19470335847, 18216175391, 0⟩, ⟨2, 299, 3, 6099510, 6560000, 0, 0, 0⟩]
private def mask_g2_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (469775, 72073375, 27567386, 13011308725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_37 : checkProfileCanon true 37 2 1 ivs_g2_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_37) (mask := mask_g2_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_38_2 : statsWU 262 91 42 = (467625, 71507925, 27437655, 12862595375) := groupStats_262_91_42
private def ivs_g2_1_38 : List AQInterval := [⟨2, 333, 4, 4984045, 6246619, 597725305, 0, 0⟩, ⟨2, 301, 3, 6246620, 6560000, 0, 0, 0⟩]
private def mask_g2_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467625, 71507925, 27437655, 12862595375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_38 : checkProfileCanon true 38 2 1 ivs_g2_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_38) (mask := mask_g2_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_39_2 : statsWU 261 91 42 = (465475, 70944625, 27307924, 12715010775) := groupStats_261_91_42
private def ivs_g2_1_39 : List AQInterval := [⟨2, 338, 4, 5115116, 6393826, 0, 0, 0⟩, ⟨2, 304, 3, 6393827, 6560000, 0, 0, 0⟩]
private def mask_g2_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465475, 70944625, 27307924, 12715010775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_39 : checkProfileCanon true 39 2 1 ivs_g2_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_39) (mask := mask_g2_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_40_2 : statsWU 260 91 42 = (463325, 70383475, 27178193, 12568550625) := groupStats_260_91_42
private def ivs_g2_1_40 : List AQInterval := [⟨2, 296, 3, 5246187, 6560000, 87821158275, 87142054371, 0⟩]
private def mask_g2_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463325, 70383475, 27178193, 12568550625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_40 : checkProfileCanon true 40 2 1 ivs_g2_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_40) (mask := mask_g2_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_41_2 : statsWU 259 91 42 = (461175, 69824475, 27048462, 12423210625) := groupStats_259_91_42
private def ivs_g2_1_41 : List AQInterval := [⟨2, 295, 3, 5377258, 6560000, 5441549874, 4873638835, 0⟩]
private def mask_g2_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461175, 69824475, 27048462, 12423210625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_41 : checkProfileCanon true 41 2 1 ivs_g2_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_41) (mask := mask_g2_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_41_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_42_2 : statsWU 258 91 42 = (459025, 69267625, 26918731, 12278986475) := groupStats_258_91_42
private def ivs_g2_1_42 : List AQInterval := [⟨2, 296, 3, 5508329, 6560000, 0, 0, 0⟩]
private def mask_g2_1_42 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459025, 69267625, 26918731, 12278986475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_42 : checkProfileCanon true 42 2 1 ivs_g2_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_42) (mask := mask_g2_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_42_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_43_2 : statsWU 257 91 42 = (456875, 68712925, 26789000, 12135873875) := groupStats_257_91_42
private def ivs_g2_1_43 : List AQInterval := [⟨2, 296, 3, 5639400, 6560000, 0, 0, 0⟩]
private def mask_g2_1_43 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456875, 68712925, 26789000, 12135873875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_43 : checkProfileCanon true 43 2 1 ivs_g2_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_43) (mask := mask_g2_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_43_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_44_2 : statsWU 256 91 42 = (454725, 68160375, 26659269, 11993868525) := groupStats_256_91_42
private def ivs_g2_1_44 : List AQInterval := [⟨2, 297, 3, 5770471, 6560000, 0, 0, 0⟩]
private def mask_g2_1_44 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454725, 68160375, 26659269, 11993868525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_44 : checkProfileCanon true 44 2 1 ivs_g2_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_44) (mask := mask_g2_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_44_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_45_2 : statsWU 255 91 42 = (452575, 67609975, 26529538, 11852966125) := groupStats_255_91_42
private def ivs_g2_1_45 : List AQInterval := [⟨2, 298, 3, 5901542, 6560000, 0, 0, 0⟩]
private def mask_g2_1_45 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (452575, 67609975, 26529538, 11852966125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_45 : checkProfileCanon true 45 2 1 ivs_g2_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_45) (mask := mask_g2_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_45_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_46_2 : statsWU 254 91 42 = (450425, 67061725, 26399807, 11713162375) := groupStats_254_91_42
private def ivs_g2_1_46 : List AQInterval := [⟨2, 299, 3, 6032613, 6560000, 0, 0, 0⟩]
private def mask_g2_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (450425, 67061725, 26399807, 11713162375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_46 : checkProfileCanon true 46 2 1 ivs_g2_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_46) (mask := mask_g2_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_2_1_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 46) (hok : 12 ≤ d) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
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
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g2_1_12, hpr_g2_1_12⟩
  | 13 => exact ⟨ivs_g2_1_13, hpr_g2_1_13⟩
  | 14 => exact ⟨ivs_g2_1_14, hpr_g2_1_14⟩
  | 15 => exact ⟨ivs_g2_1_15, hpr_g2_1_15⟩
  | 16 => exact ⟨ivs_g2_1_16, hpr_g2_1_16⟩
  | 17 => exact ⟨ivs_g2_1_17, hpr_g2_1_17⟩
  | 18 => exact ⟨ivs_g2_1_18, hpr_g2_1_18⟩
  | 19 => exact ⟨ivs_g2_1_19, hpr_g2_1_19⟩
  | 20 => exact ⟨ivs_g2_1_20, hpr_g2_1_20⟩
  | 21 => exact ⟨ivs_g2_1_21, hpr_g2_1_21⟩
  | 22 => exact ⟨ivs_g2_1_22, hpr_g2_1_22⟩
  | 23 => exact ⟨ivs_g2_1_23, hpr_g2_1_23⟩
  | 24 => exact ⟨ivs_g2_1_24, hpr_g2_1_24⟩
  | 25 => exact ⟨ivs_g2_1_25, hpr_g2_1_25⟩
  | 26 => exact ⟨ivs_g2_1_26, hpr_g2_1_26⟩
  | 27 => exact ⟨ivs_g2_1_27, hpr_g2_1_27⟩
  | 28 => exact ⟨ivs_g2_1_28, hpr_g2_1_28⟩
  | 29 => exact ⟨ivs_g2_1_29, hpr_g2_1_29⟩
  | 30 => exact ⟨ivs_g2_1_30, hpr_g2_1_30⟩
  | 31 => exact ⟨ivs_g2_1_31, hpr_g2_1_31⟩
  | 32 => exact ⟨ivs_g2_1_32, hpr_g2_1_32⟩
  | 33 => exact ⟨ivs_g2_1_33, hpr_g2_1_33⟩
  | 34 => exact ⟨ivs_g2_1_34, hpr_g2_1_34⟩
  | 35 => exact ⟨ivs_g2_1_35, hpr_g2_1_35⟩
  | 36 => exact ⟨ivs_g2_1_36, hpr_g2_1_36⟩
  | 37 => exact ⟨ivs_g2_1_37, hpr_g2_1_37⟩
  | 38 => exact ⟨ivs_g2_1_38, hpr_g2_1_38⟩
  | 39 => exact ⟨ivs_g2_1_39, hpr_g2_1_39⟩
  | 40 => exact ⟨ivs_g2_1_40, hpr_g2_1_40⟩
  | 41 => exact ⟨ivs_g2_1_41, hpr_g2_1_41⟩
  | 42 => exact ⟨ivs_g2_1_42, hpr_g2_1_42⟩
  | 43 => exact ⟨ivs_g2_1_43, hpr_g2_1_43⟩
  | 44 => exact ⟨ivs_g2_1_44, hpr_g2_1_44⟩
  | 45 => exact ⟨ivs_g2_1_45, hpr_g2_1_45⟩
  | 46 => exact ⟨ivs_g2_1_46, hpr_g2_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
