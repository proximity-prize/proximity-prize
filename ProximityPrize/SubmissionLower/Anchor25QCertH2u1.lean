import ProximityPrize.SubmissionLower.AnchorRankGroup41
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
private abbrev pB_g2_1_9 := baseRank_69_31
private abbrev pT_g2_1_9 := tailRank_69_31
private theorem hpT_g2_1_9 : buildWUTables 69 31 = (pB_g2_1_9, pT_g2_1_9) := rank_eq_69_31
private def pTbl_g2_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 9 => (pB_g2_1_9, pT_g2_1_9)
  | 0 => (pB_g2_1_0, pT_g2_1_0)
  | 1 => (pB_g2_1_1, pT_g2_1_1)
  | 2 => (pB_g2_1_2, pT_g2_1_2)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_12_0 : statsWU 293 98 46 = (610295, 103839826, 38662482, 20847831642) := groupStats_293_98_46
private theorem hst_g2_1_12_9 : statsWU 179 69 31 = (181584, 19251856, 8020880, 2380592864) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 69 31 = (43056, 2074384, 1700096, 108364256)) (by decide +kernel : tailPlate 69 31 = (1248, 56944)) (by decide +kernel)
private def ivs_g2_1_12 : List AQInterval := [⟨9, 192, 6, 1576172, 2546424, 61938364320, 61598915028, 0⟩, ⟨0, 208, 1, 2546425, 6560000, 0, 0, 0⟩]
private def mask_g2_1_12 (i : Nat) : Bool := (i == 0) || (((i == 9)))
private def pSt_g2_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (610295, 103839826, 38662482, 20847831642)
  | 9 => (181584, 19251856, 8020880, 2380592864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_12 : checkProfileCanon true 12 2 1 ivs_g2_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_12) (mask := mask_g2_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_0.symm | inr hi => subst hi; exact hpT_g2_1_9.symm)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_12_0.symm | inr hi => subst hi; exact hst_g2_1_12_9.symm)
    (by decide +kernel)

private theorem hst_g2_1_13_1 : statsWU 197 69 30 = (202740, 23334940, 8960240, 3158957040) := groupStats_197_69_30
private def ivs_g2_1_13 : List AQInterval := [⟨1, 221, 7, 1707243, 2018319, 8584504482, 8148518685, 0⟩, ⟨1, 222, 7, 2018320, 2052986, 0, 0, 0⟩, ⟨1, 210, 5, 2052987, 2609019, 80594430150, 80278800858, 0⟩, ⟨1, 208, 5, 2609020, 2649509, 0, 0, 0⟩, ⟨1, 150, 1, 2649510, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_14 : List AQInterval := [⟨1, 213, 6, 1838314, 2188610, 32059895395, 31696789667, 0⟩, ⟨1, 213, 6, 2188611, 2226261, 0, 0, 0⟩, ⟨1, 214, 5, 2226262, 2846686, 0, 0, 0⟩, ⟨1, 184, 2, 2846687, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_15 : List AQInterval := [⟨1, 219, 6, 1969385, 2382294, 0, 0, 0⟩, ⟨1, 220, 6, 2382295, 2410598, 0, 0, 0⟩, ⟨1, 202, 4, 2410599, 3109599, 32204248964, 31981492264, 0⟩, ⟨1, 204, 4, 3109600, 3241864, 0, 0, 0⟩, ⟨1, 185, 2, 3241865, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_16 : List AQInterval := [⟨1, 226, 6, 2100456, 2538851, 0, 0, 0⟩, ⟨1, 227, 6, 2538852, 2564874, 0, 0, 0⟩, ⟨1, 207, 4, 2564875, 3345367, 15426643722, 15203887419, 0⟩, ⟨1, 210, 4, 3345368, 3503497, 0, 0, 0⟩, ⟨1, 187, 2, 3503498, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_17 : List AQInterval := [⟨2, 308, 8, 2231527, 2469179, 12371491797, 11215400007, 0⟩, ⟨2, 309, 8, 2469180, 2498529, 0, 0, 0⟩, ⟨2, 312, 7, 2498530, 3068965, 0, 0, 0⟩, ⟨2, 314, 7, 3068966, 3120711, 0, 0, 0⟩, ⟨2, 214, 1, 3120712, 6560000, 763129262278, 762900510878, 0⟩]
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
private def ivs_g2_1_18 : List AQInterval := [⟨1, 222, 5, 2362598, 2957169, 35295217459, 34980169772, 0⟩, ⟨1, 222, 5, 2957170, 3030672, 0, 0, 0⟩, ⟨1, 177, 2, 3030673, 4361533, 159938924481, 159809700981, 0⟩, ⟨1, 177, 2, 4361534, 5261650, 0, 0, 0⟩, ⟨1, 238, 3, 5261651, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_19 : List AQInterval := [⟨2, 305, 7, 2493669, 2743726, 96570216100, 95532426737, 0⟩, ⟨2, 305, 7, 2743727, 2805762, 0, 0, 0⟩, ⟨2, 310, 6, 2805763, 3474875, 168349698185, 167414991460, 0⟩, ⟨2, 309, 6, 3474876, 3569733, 0, 0, 0⟩, ⟨2, 236, 2, 3569734, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_20 : List AQInterval := [⟨2, 316, 7, 2624740, 3031644, 59446953517, 58388924300, 0⟩, ⟨2, 317, 7, 3031645, 3103577, 0, 0, 0⟩, ⟨2, 301, 5, 3103578, 3958004, 219127720799, 218354492236, 0⟩, ⟨2, 298, 5, 3958005, 4018249, 0, 0, 0⟩, ⟨2, 277, 3, 4018250, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_21 : List AQInterval := [⟨2, 324, 7, 2755811, 3237914, 8790937918, 7733000408, 0⟩, ⟨2, 305, 5, 3237915, 4184197, 104542187974, 103809843662, 0⟩, ⟨2, 306, 5, 4184198, 4294919, 0, 0, 0⟩, ⟨2, 278, 3, 4294920, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_22 : List AQInterval := [⟨2, 307, 6, 2886882, 3361247, 75396218842, 74520945002, 0⟩, ⟨2, 307, 6, 3361248, 3409907, 0, 0, 0⟩, ⟨2, 310, 5, 3409908, 4369864, 63262187974, 62534964962, 0⟩, ⟨2, 310, 5, 4369865, 4416903, 0, 0, 0⟩, ⟨2, 280, 3, 4416904, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_23 : List AQInterval := [⟨2, 315, 6, 3017953, 3525233, 113232911526, 112310339106, 0⟩, ⟨2, 314, 6, 3525234, 3598548, 0, 0, 0⟩, ⟨2, 292, 4, 3598549, 4728853, 203086563840, 202491212715, 0⟩, ⟨2, 291, 4, 4728854, 4860090, 0, 0, 0⟩, ⟨2, 329, 4, 4860091, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_24 : List AQInterval := [⟨2, 320, 6, 3149024, 3747531, 0, 0, 0⟩, ⟨2, 322, 6, 3747532, 3808425, 0, 0, 0⟩, ⟨2, 299, 4, 3808426, 5032104, 185716936922, 185113054267, 0⟩, ⟨2, 298, 4, 5032105, 5174990, 0, 0, 0⟩, ⟨2, 330, 4, 5174991, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_25 : List AQInterval := [⟨2, 328, 6, 3280095, 3918340, 21472898185, 20556413363, 0⟩, ⟨2, 328, 6, 3918341, 3939399, 0, 0, 0⟩, ⟨2, 272, 3, 3939400, 5261130, 310315753174, 309861664574, 0⟩, ⟨2, 272, 3, 5261131, 5694871, 0, 0, 0⟩, ⟨2, 332, 4, 5694872, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_26 : List AQInterval := [⟨2, 306, 5, 3411166, 4049716, 109454176760, 108716771095, 0⟩, ⟨2, 306, 5, 4049717, 4140231, 0, 0, 0⟩, ⟨2, 277, 3, 4140232, 5566608, 294750939710, 294293436910, 0⟩, ⟨2, 274, 3, 5566609, 5763599, 0, 0, 0⟩, ⟨2, 333, 4, 5763600, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_27 : List AQInterval := [⟨2, 313, 5, 3542237, 4217308, 144398098496, 143625286783, 0⟩, ⟨2, 312, 5, 4217309, 4341038, 0, 0, 0⟩, ⟨2, 284, 3, 4341039, 5957528, 291141312783, 290673567780, 0⟩, ⟨2, 281, 3, 5957529, 6221049, 0, 0, 0⟩, ⟨2, 333, 4, 6221050, 6558883, 0, 0, 0⟩, ⟨2, 334, 4, 6558884, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_28 : List AQInterval := [⟨2, 319, 5, 3673308, 4433665, 107966087369, 107193378082, 0⟩, ⟨2, 318, 5, 4433666, 4524634, 0, 0, 0⟩, ⟨2, 253, 2, 4524635, 6560000, 440552908848, 440223865323, 0⟩]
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
private def ivs_g2_1_29 : List AQInterval := [⟨2, 325, 5, 3804379, 4644787, 71486076260, 70713482500, 0⟩, ⟨2, 324, 5, 4644788, 4703004, 0, 0, 0⟩, ⟨2, 253, 2, 4703005, 6560000, 407356117824, 407034756249, 0⟩]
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
private def ivs_g2_1_30 : List AQInterval := [⟨2, 328, 5, 3935450, 4797665, 0, 0, 0⟩, ⟨2, 330, 5, 4797666, 4862557, 0, 0, 0⟩, ⟨2, 289, 3, 4862558, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_31 : List AQInterval := [⟨2, 334, 5, 4066521, 4950801, 0, 0, 0⟩, ⟨2, 289, 3, 4950802, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_32 : List AQInterval := [⟨2, 306, 4, 4197592, 5086895, 166558510046, 165946334458, 0⟩, ⟨2, 306, 4, 5086896, 5306065, 0, 0, 0⟩, ⟨2, 337, 4, 5306066, 6560000, 964847701, 348465104, 0⟩]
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
private def ivs_g2_1_33 : List AQInterval := [⟨2, 309, 4, 4328663, 5328996, 70843354865, 70260847087, 0⟩, ⟨2, 311, 4, 5328997, 5502448, 0, 0, 0⟩, ⟨2, 338, 4, 5502449, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_34 : List AQInterval := [⟨2, 316, 4, 4459734, 5429613, 162238456564, 161605584572, 0⟩, ⟨2, 317, 4, 5429614, 5737669, 0, 0, 0⟩, ⟨2, 338, 4, 5737670, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_35 : List AQInterval := [⟨2, 321, 4, 4590805, 5646225, 132753647701, 132120915056, 0⟩, ⟨2, 321, 4, 5646226, 5872017, 0, 0, 0⟩, ⟨2, 339, 4, 5872018, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_36 : List AQInterval := [⟨2, 322, 4, 4721876, 5878990, 0, 0, 0⟩, ⟨2, 325, 4, 5878991, 6003818, 0, 0, 0⟩, ⟨2, 340, 4, 6003819, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_37 : List AQInterval := [⟨2, 328, 4, 4852947, 6082991, 5102492170, 4503250445, 0⟩, ⟨2, 329, 4, 6082992, 6128364, 0, 0, 0⟩, ⟨2, 299, 3, 6128365, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_38 : List AQInterval := [⟨2, 332, 4, 4984018, 6206126, 0, 0, 0⟩, ⟨2, 333, 4, 6206127, 6244085, 0, 0, 0⟩, ⟨2, 301, 3, 6244086, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_39 : List AQInterval := [⟨2, 337, 4, 5115089, 6353996, 0, 0, 0⟩, ⟨2, 338, 4, 6353997, 6391005, 0, 0, 0⟩, ⟨2, 304, 3, 6391006, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_40 : List AQInterval := [⟨2, 298, 3, 5246160, 6560000, 147122119514, 146674914100, 0⟩]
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
private def ivs_g2_1_41 : List AQInterval := [⟨2, 297, 3, 5377231, 6560000, 96066146442, 95635965579, 0⟩]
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
private def ivs_g2_1_42 : List AQInterval := [⟨2, 296, 3, 5508302, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_43 : List AQInterval := [⟨2, 296, 3, 5639373, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_44 : List AQInterval := [⟨2, 297, 3, 5770444, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_45 : List AQInterval := [⟨2, 298, 3, 5901515, 6560000, 0, 0, 0⟩]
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
private def ivs_g2_1_46 : List AQInterval := [⟨2, 299, 3, 6032586, 6560000, 17150973370, 16741273340, 0⟩]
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
