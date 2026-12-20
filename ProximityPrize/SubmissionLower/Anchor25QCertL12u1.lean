import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g12_1_0 := baseRank_88_46
private abbrev pT_g12_1_0 := tailRank_88_46
private theorem hpT_g12_1_0 : buildWUTables 88 46 = (pB_g12_1_0, pT_g12_1_0) := rank_eq_88_46
private abbrev pB_g12_1_2 := baseRank_81_42
private abbrev pT_g12_1_2 := tailRank_81_42
private theorem hpT_g12_1_2 : buildWUTables 81 42 = (pB_g12_1_2, pT_g12_1_2) := rank_eq_81_42
private abbrev pB_g12_1_11 := baseRank_76_42
private abbrev pT_g12_1_11 := tailRank_76_42
private theorem hpT_g12_1_11 : buildWUTables 76 42 = (pB_g12_1_11, pT_g12_1_11) := rank_eq_76_42
private abbrev pB_g12_1_12 := baseRank_65_37
private abbrev pT_g12_1_12 := tailRank_65_37
private theorem hpT_g12_1_12 : buildWUTables 65 37 = (pB_g12_1_12, pT_g12_1_12) := rank_eq_65_37
private abbrev pB_g12_1_14 := baseRank_67_35
private abbrev pT_g12_1_14 := tailRank_67_35
private theorem hpT_g12_1_14 : buildWUTables 67 35 = (pB_g12_1_14, pT_g12_1_14) := rank_eq_67_35
private def pTbl_g12_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_1_0, pT_g12_1_0)
  | 2 => (pB_g12_1_2, pT_g12_1_2)
  | 11 => (pB_g12_1_11, pT_g12_1_11)
  | 12 => (pB_g12_1_12, pT_g12_1_12)
  | 14 => (pB_g12_1_14, pT_g12_1_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_1_11_0 : statsWU 294 88 46 = (508275, 85556925, 29052870, 17155571175) := groupStats_294_88_46
private theorem hst_g12_1_11_2 : statsWU 289 81 42 = (429639, 70535990, 22634829, 13870466050) := groupStats_289_81_42
private theorem hst_g12_1_11_11 : statsWU 273 76 42 = (358956, 55624998, 17743492, 10331200854) := groupStats_273_76_42
private def ivs_g12_1_11 : List AQInterval := [⟨2, 261, 3, 1418369, 2572404, 0, 0, 0⟩, ⟨0, 272, 3, 2572405, 3078879, 0, 0, 0⟩, ⟨11, 245, 2, 3078880, 4050975, 55899334374, 55623984702, 0⟩, ⟨11, 246, 2, 4050976, 4370819, 0, 0, 0⟩, ⟨11, 219, 1, 4370820, 6000000, 0, 0, 0⟩]
private def mask_g12_1_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508275, 85556925, 29052870, 17155571175)
  | 2 => (429639, 70535990, 22634829, 13870466050)
  | 11 => (358956, 55624998, 17743492, 10331200854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_11 : checkProfileCanon false 11 12 1 ivs_g12_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_11) (mask := mask_g12_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_1_2.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_1_11_2.symm | inr hi => subst hi; exact hst_g12_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_12_0 : statsWU 293 88 46 = (506250, 84961575, 28934400, 16980538275) := groupStats_293_88_46
private theorem hst_g12_1_12_2 : statsWU 288 81 42 = (427917, 70038332, 22542128, 13726642888) := groupStats_288_81_42
private theorem hst_g12_1_12_11 : statsWU 272 76 42 = (357435, 55209765, 17666675, 10217842245) := groupStats_272_76_42
private def ivs_g12_1_12 : List AQInterval := [⟨2, 262, 3, 1549440, 2565548, 0, 0, 0⟩, ⟨0, 272, 3, 2565549, 3063727, 0, 0, 0⟩, ⟨11, 245, 2, 3063728, 4036253, 55899334374, 55623984702, 0⟩, ⟨11, 245, 2, 4036254, 4260200, 0, 0, 0⟩, ⟨11, 224, 1, 4260201, 6000000, 213203682243, 213035211720, 0⟩]
private def mask_g12_1_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506250, 84961575, 28934400, 16980538275)
  | 2 => (427917, 70038332, 22542128, 13726642888)
  | 11 => (357435, 55209765, 17666675, 10217842245)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_12 : checkProfileCanon false 12 12 1 ivs_g12_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_12) (mask := mask_g12_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_1_2.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_1_12_2.symm | inr hi => subst hi; exact hst_g12_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_13_0 : statsWU 292 88 46 = (504225, 84368250, 28815930, 16806694050) := groupStats_292_88_46
private theorem hst_g12_1_13_11 : statsWU 271 76 42 = (355914, 54796053, 17589858, 10105312581) := groupStats_271_76_42
private def ivs_g12_1_13 : List AQInterval := [⟨0, 264, 3, 1680511, 2642989, 50766603245, 50205793105, 0⟩, ⟨0, 265, 3, 2642990, 2797662, 0, 0, 0⟩, ⟨0, 275, 3, 2797663, 3098049, 0, 0, 0⟩, ⟨11, 245, 2, 3098050, 4020943, 55899334374, 55623984702, 0⟩, ⟨11, 245, 2, 4020944, 4243140, 0, 0, 0⟩, ⟨11, 229, 1, 4243141, 6000000, 223505672184, 223331163291, 0⟩]
private def mask_g12_1_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504225, 84368250, 28815930, 16806694050)
  | 11 => (355914, 54796053, 17589858, 10105312581)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_13 : checkProfileCanon false 13 12 1 ivs_g12_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_13) (mask := mask_g12_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_13_0.symm | inr hi => subst hi; exact hst_g12_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_14_0 : statsWU 291 88 46 = (502200, 83776950, 28697460, 16634034450) := groupStats_291_88_46
private theorem hst_g12_1_14_11 : statsWU 270 76 42 = (354393, 54383862, 17513041, 9993608820) := groupStats_270_76_42
private def ivs_g12_1_14 : List AQInterval := [⟨0, 268, 3, 1811582, 2711608, 56456173711, 55882932707, 0⟩, ⟨0, 268, 3, 2711609, 2905429, 0, 0, 0⟩, ⟨11, 240, 2, 2905430, 3563770, 61647346374, 61375619724, 0⟩, ⟨11, 240, 2, 3563771, 3659424, 39081362469, 38820504885, 0⟩, ⟨11, 240, 2, 3659425, 3673503, 27855370545, 27599947494, 0⟩, ⟨11, 251, 2, 3673504, 4737174, 0, 0, 0⟩, ⟨11, 223, 1, 4737175, 6000000, 0, 0, 0⟩]
private def mask_g12_1_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502200, 83776950, 28697460, 16634034450)
  | 11 => (354393, 54383862, 17513041, 9993608820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_14 : checkProfileCanon false 14 12 1 ivs_g12_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_14) (mask := mask_g12_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_14_0.symm | inr hi => subst hi; exact hst_g12_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_15_0 : statsWU 290 88 46 = (500175, 83187675, 28578990, 16462555425) := groupStats_290_88_46
private theorem hst_g12_1_15_11 : statsWU 269 76 42 = (352872, 53973192, 17436224, 9882727920) := groupStats_269_76_42
private def ivs_g12_1_15 : List AQInterval := [⟨0, 269, 3, 1942653, 2925475, 0, 0, 0⟩, ⟨0, 270, 3, 2925476, 2958508, 0, 0, 0⟩, ⟨11, 242, 2, 2958509, 3607593, 75311330391, 75030546186, 0⟩, ⟨11, 242, 2, 3607594, 3884099, 18729370545, 18475759005, 0⟩, ⟨11, 256, 2, 3884100, 5070720, 0, 0, 0⟩, ⟨11, 222, 1, 5070721, 6000000, 0, 0, 0⟩]
private def mask_g12_1_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500175, 83187675, 28578990, 16462555425)
  | 11 => (352872, 53973192, 17436224, 9882727920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_15 : checkProfileCanon false 15 12 1 ivs_g12_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_15) (mask := mask_g12_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_15_0.symm | inr hi => subst hi; exact hst_g12_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_16_0 : statsWU 289 88 46 = (498150, 82600425, 28460520, 16292252925) := groupStats_289_88_46
private theorem hst_g12_1_16_11 : statsWU 268 76 42 = (351351, 53564043, 17359407, 9772666839) := groupStats_268_76_42
private def ivs_g12_1_16 : List AQInterval := [⟨0, 273, 3, 2073724, 3004426, 0, 0, 0⟩, ⟨11, 241, 2, 3004427, 3670970, 51425350389, 51157246761, 0⟩, ⟨11, 243, 2, 3670971, 3974003, 8563374588, 8313386070, 0⟩, ⟨11, 257, 2, 3974004, 5119711, 0, 0, 0⟩, ⟨11, 225, 1, 5119712, 6000000, 0, 0, 0⟩]
private def mask_g12_1_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498150, 82600425, 28460520, 16292252925)
  | 11 => (351351, 53564043, 17359407, 9772666839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_16 : checkProfileCanon false 16 12 1 ivs_g12_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_16) (mask := mask_g12_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_16_0.symm | inr hi => subst hi; exact hst_g12_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_17_0 : statsWU 288 88 46 = (496125, 82015200, 28342050, 16123122900) := groupStats_288_88_46
private theorem hst_g12_1_17_11 : statsWU 267 76 42 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_42
private def ivs_g12_1_17 : List AQInterval := [⟨0, 273, 3, 2204795, 2973439, 0, 0, 0⟩, ⟨11, 241, 2, 2973440, 3489152, 74149334374, 73870362077, 0⟩, ⟨11, 242, 2, 3489153, 3838221, 18729370545, 18475759005, 0⟩, ⟨11, 253, 2, 3838222, 4843710, 0, 0, 0⟩, ⟨11, 230, 1, 4843711, 6000000, 192971678211, 192805623036, 0⟩]
private def mask_g12_1_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 82015200, 28342050, 16123122900)
  | 11 => (349830, 53156415, 17282590, 9663422535)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_17 : checkProfileCanon false 17 12 1 ivs_g12_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_17) (mask := mask_g12_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_17_0.symm | inr hi => subst hi; exact hst_g12_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_18_0 : statsWU 287 88 46 = (494100, 81432000, 28223580, 15955161300) := groupStats_287_88_46
private theorem hst_g12_1_18_2 : statsWU 282 81 42 = (417585, 67088546, 21985922, 12884448850) := groupStats_282_81_42
private theorem hst_g12_1_18_11 : statsWU 266 76 42 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_42
private theorem hst_g12_1_18_14 : statsWU 256 67 35 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 67 35 = (39865, 1865325, 1538075, 94607975)) (by decide +kernel : tailPlate 67 35 = (1190, 52955)) (by decide +kernel)
private def ivs_g12_1_18 : List AQInterval := [⟨0, 272, 3, 2335866, 2934930, 0, 0, 0⟩, ⟨14, 237, 2, 2934931, 4055638, 19065075813, 18854608248, 0⟩, ⟨11, 258, 2, 4055639, 5152830, 0, 0, 0⟩, ⟨2, 279, 2, 5152831, 6000000, 0, 0, 0⟩]
private def mask_g12_1_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11) || (((i == 14)))))
private def pSt_g12_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494100, 81432000, 28223580, 15955161300)
  | 2 => (417585, 67088546, 21985922, 12884448850)
  | 11 => (348309, 52750308, 17205773, 9554991966)
  | 14 => (265965, 38380475, 11599525, 6671970025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_18 : checkProfileCanon false 18 12 1 ivs_g12_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_18) (mask := mask_g12_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_1_11.symm | inr hi => subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_1_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_1_18_11.symm | inr hi => subst hi; exact hst_g12_1_18_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_19_11 : statsWU 265 76 42 = (346788, 52345722, 17128956, 9447372090) := groupStats_265_76_42
private theorem hst_g12_1_19_12 : statsWU 250 65 37 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_37
private def ivs_g12_1_19 : List AQInterval := [⟨12, 235, 2, 2466937, 3726798, 29148282350, 28939159027, 0⟩, ⟨12, 234, 2, 3726799, 3936980, 0, 0, 0⟩, ⟨11, 255, 2, 3936981, 4954691, 0, 0, 0⟩, ⟨12, 218, 1, 4954692, 6000000, 179404562100, 179287858392, 0⟩]
private def mask_g12_1_19 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (346788, 52345722, 17128956, 9447372090)
  | 12 => (245157, 34523566, 10372890, 5859895954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_19 : checkProfileCanon false 19 12 1 ivs_g12_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_19) (mask := mask_g12_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_11.symm | inr hi => subst hi; exact hpT_g12_1_12.symm)
    (by intro i hi; unfold mask_g12_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_19_11.symm | inr hi => subst hi; exact hst_g12_1_19_12.symm)
    (by decide +kernel)

private theorem hst_g12_1_20_11 : statsWU 264 76 42 = (345267, 51942657, 17052139, 9340559865) := groupStats_264_76_42
private theorem hst_g12_1_20_12 : statsWU 249 65 37 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_37
private def ivs_g12_1_20 : List AQInterval := [⟨12, 233, 2, 2598008, 3860343, 0, 0, 0⟩, ⟨12, 235, 2, 3860344, 3959366, 0, 0, 0⟩, ⟨11, 256, 2, 3959367, 5006985, 0, 0, 0⟩, ⟨11, 259, 2, 5006986, 5182955, 0, 0, 0⟩, ⟨12, 221, 1, 5182956, 6000000, 176601358980, 176483764404, 0⟩]
private def mask_g12_1_20 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345267, 51942657, 17052139, 9340559865)
  | 12 => (244035, 34243066, 10324457, 5789770954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_20 : checkProfileCanon false 20 12 1 ivs_g12_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_20) (mask := mask_g12_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_11.symm | inr hi => subst hi; exact hpT_g12_1_12.symm)
    (by intro i hi; unfold mask_g12_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_20_11.symm | inr hi => subst hi; exact hst_g12_1_20_12.symm)
    (by decide +kernel)

private theorem hst_g12_1_21_0 : statsWU 284 88 46 = (488025, 79694550, 27868170, 15458246550) := groupStats_284_88_46
private theorem hst_g12_1_21_11 : statsWU 263 76 42 = (343746, 51541113, 16975322, 9234552249) := groupStats_263_76_42
private theorem hst_g12_1_21_12 : statsWU 248 65 37 = (242913, 33963688, 10276024, 5720205832) := groupStats_248_65_37
private def ivs_g12_1_21 : List AQInterval := [⟨12, 236, 2, 2729079, 3974772, 0, 0, 0⟩, ⟨11, 256, 2, 3974773, 4992912, 0, 0, 0⟩, ⟨0, 280, 2, 4992913, 6000000, 0, 0, 0⟩]
private def mask_g12_1_21 (i : Nat) : Bool := (i == 0) || ((i == 11) || ((i == 12)))
private def pSt_g12_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (488025, 79694550, 27868170, 15458246550)
  | 11 => (343746, 51541113, 16975322, 9234552249)
  | 12 => (242913, 33963688, 10276024, 5720205832)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_21 : checkProfileCanon false 21 12 1 ivs_g12_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_21) (mask := mask_g12_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_1_11.symm | inr hi => subst hi; exact hpT_g12_1_12.symm)
    (by intro i hi; unfold mask_g12_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_1_21_11.symm | inr hi => subst hi; exact hst_g12_1_21_12.symm)
    (by decide +kernel)

private theorem hst_g12_1_22_0 : statsWU 283 88 46 = (486000, 79119450, 27749700, 15294918150) := groupStats_283_88_46
private theorem hst_g12_1_22_11 : statsWU 262 76 42 = (342225, 51141090, 16898505, 9129346200) := groupStats_262_76_42
private theorem hst_g12_1_22_14 : statsWU 252 67 35 = (261205, 37169055, 11387705, 6363657685) := groupStats_252_67_35
private def ivs_g12_1_22 : List AQInterval := [⟨14, 241, 2, 2860150, 4031458, 37045856462, 36825475807, 0⟩, ⟨14, 240, 2, 4031459, 4242644, 0, 0, 0⟩, ⟨11, 260, 2, 4242645, 5208598, 0, 0, 0⟩, ⟨0, 280, 2, 5208599, 6000000, 0, 0, 0⟩]
private def mask_g12_1_22 (i : Nat) : Bool := (i == 0) || ((i == 11) || ((i == 14)))
private def pSt_g12_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (486000, 79119450, 27749700, 15294918150)
  | 11 => (342225, 51141090, 16898505, 9129346200)
  | 14 => (261205, 37169055, 11387705, 6363657685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_22 : checkProfileCanon false 22 12 1 ivs_g12_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_22) (mask := mask_g12_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_1_11.symm | inr hi => subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_1_22_11.symm | inr hi => subst hi; exact hst_g12_1_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_23_2 : statsWU 277 81 42 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_42
private theorem hst_g12_1_23_14 : statsWU 251 67 35 = (260015, 36869175, 11334750, 6288087925) := groupStats_251_67_35
private def ivs_g12_1_23 : List AQInterval := [⟨14, 243, 2, 2991221, 4182593, 25621856462, 25402893097, 0⟩, ⟨14, 242, 2, 4182594, 4331471, 0, 0, 0⟩, ⟨2, 272, 2, 4331472, 5341831, 58632815010, 58313899749, 0⟩, ⟨2, 270, 2, 5341832, 5368889, 0, 0, 0⟩, ⟨2, 280, 2, 5368890, 6000000, 0, 0, 0⟩]
private def mask_g12_1_23 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (408975, 64677746, 21522417, 12209407630)
  | 14 => (260015, 36869175, 11334750, 6288087925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_23 : checkProfileCanon false 23 12 1 ivs_g12_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_23) (mask := mask_g12_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_2.symm | inr hi => subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_23_2.symm | inr hi => subst hi; exact hst_g12_1_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_24_2 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_42
private theorem hst_g12_1_24_14 : statsWU 250 67 35 = (258825, 36570485, 11281795, 6213116735) := groupStats_250_67_35
private def ivs_g12_1_24 : List AQInterval := [⟨14, 242, 2, 3122292, 4304271, 0, 0, 0⟩, ⟨14, 243, 2, 4304272, 4356327, 0, 0, 0⟩, ⟨2, 271, 2, 4356328, 5346558, 34965628278, 34654916625, 0⟩, ⟨2, 272, 2, 5346559, 5509216, 0, 0, 0⟩, ⟨2, 280, 2, 5509217, 6000000, 0, 0, 0⟩]
private def mask_g12_1_24 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (407253, 64200752, 21429716, 12077280292)
  | 14 => (258825, 36570485, 11281795, 6213116735)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_24 : checkProfileCanon false 24 12 1 ivs_g12_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_24) (mask := mask_g12_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_2.symm | inr hi => subst hi; exact hpT_g12_1_14.symm)
    (by intro i hi; unfold mask_g12_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_24_2.symm | inr hi => subst hi; exact hst_g12_1_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_1_25_0 : statsWU 280 88 46 = (479925, 77406300, 27394290, 14811805800) := groupStats_280_88_46
private theorem hst_g12_1_25_11 : statsWU 259 76 42 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_42
private def ivs_g12_1_25 : List AQInterval := [⟨11, 248, 2, 3253363, 3959129, 58999322455, 58718625590, 0⟩, ⟨11, 248, 2, 3959130, 4305855, 0, 0, 0⟩, ⟨11, 260, 2, 4305856, 5163181, 0, 0, 0⟩, ⟨0, 280, 2, 5163182, 5996867, 0, 0, 0⟩, ⟨0, 281, 2, 5996868, 6000000, 0, 0, 0⟩]
private def mask_g12_1_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (479925, 77406300, 27394290, 14811805800)
  | 11 => (337662, 49950147, 16668054, 8818507035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_25 : checkProfileCanon false 25 12 1 ivs_g12_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_25) (mask := mask_g12_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_25_0.symm | inr hi => subst hi; exact hst_g12_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_26_2 : statsWU 274 81 42 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_42
private theorem hst_g12_1_26_11 : statsWU 258 76 42 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_42
private def ivs_g12_1_26 : List AQInterval := [⟨11, 249, 2, 3384434, 4207237, 37535334374, 37263629956, 0⟩, ⟨11, 251, 2, 4207238, 4553345, 0, 0, 0⟩, ⟨2, 270, 2, 4553346, 5326693, 0, 0, 0⟩, ⟨2, 281, 2, 5326694, 6000000, 0, 0, 0⟩]
private def mask_g12_1_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403809, 63251930, 21244314, 11815878970)
  | 11 => (336141, 49556208, 16591237, 8716476834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_26 : checkProfileCanon false 26 12 1 ivs_g12_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_26) (mask := mask_g12_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_2.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_26_2.symm | inr hi => subst hi; exact hst_g12_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_27_2 : statsWU 273 81 42 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_42
private theorem hst_g12_1_27_11 : statsWU 257 76 42 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_42
private def ivs_g12_1_27 : List AQInterval := [⟨11, 252, 2, 3515505, 4450077, 29513330391, 29241637089, 0⟩, ⟨11, 253, 2, 4450078, 4692279, 0, 0, 0⟩, ⟨2, 273, 2, 4692280, 5542610, 0, 0, 0⟩, ⟨2, 281, 2, 5542611, 6000000, 0, 0, 0⟩]
private def mask_g12_1_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (402087, 62780102, 21151613, 11686598098)
  | 11 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_27 : checkProfileCanon false 27 12 1 ivs_g12_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_27) (mask := mask_g12_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_2.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_27_2.symm | inr hi => subst hi; exact hst_g12_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_28_0 : statsWU 277 88 46 = (473850, 75711375, 27038880, 14338917675) := groupStats_277_88_46
private theorem hst_g12_1_28_11 : statsWU 256 76 42 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_42
private def ivs_g12_1_28 : List AQInterval := [⟨11, 254, 2, 3646576, 4626341, 20387330391, 20117448600, 0⟩, ⟨11, 255, 2, 4626342, 4818160, 0, 0, 0⟩, ⟨0, 278, 2, 4818161, 5799875, 0, 0, 0⟩, ⟨0, 281, 2, 5799876, 6000000, 0, 0, 0⟩]
private def mask_g12_1_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (473850, 75711375, 27038880, 14338917675)
  | 11 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_28 : checkProfileCanon false 28 12 1 ivs_g12_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_28) (mask := mask_g12_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_28_0.symm | inr hi => subst hi; exact hst_g12_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_29_0 : statsWU 276 88 46 = (471825, 75150450, 26920410, 14183541450) := groupStats_276_88_46
private theorem hst_g12_1_29_11 : statsWU 255 76 42 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_42
private def ivs_g12_1_29 : List AQInterval := [⟨11, 258, 2, 3777647, 4772993, 24675314563, 24398297888, 0⟩, ⟨11, 257, 2, 4772994, 4929688, 0, 0, 0⟩, ⟨0, 281, 2, 4929689, 5938682, 37115906459, 36756565879, 0⟩, ⟨0, 281, 2, 5938683, 6000000, 0, 0, 0⟩]
private def mask_g12_1_29 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (471825, 75150450, 26920410, 14183541450)
  | 11 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_29 : checkProfileCanon false 29 12 1 ivs_g12_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_29) (mask := mask_g12_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_29_0.symm | inr hi => subst hi; exact hst_g12_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_30_0 : statsWU 275 88 46 = (469800, 74591550, 26801940, 14029285050) := groupStats_275_88_46
private theorem hst_g12_1_30_11 : statsWU 254 76 42 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_42
private def ivs_g12_1_30 : List AQInterval := [⟨11, 260, 2, 3908718, 4932219, 15549314563, 15274109399, 0⟩, ⟨11, 259, 2, 4932220, 5023660, 0, 0, 0⟩, ⟨0, 281, 2, 5023661, 6000000, 0, 0, 0⟩]
private def mask_g12_1_30 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (469800, 74591550, 26801940, 14029285050)
  | 11 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_30 : checkProfileCanon false 30 12 1 ivs_g12_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_30) (mask := mask_g12_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_1_0.symm | inr hi => subst hi; exact hpT_g12_1_11.symm)
    (by intro i hi; unfold mask_g12_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_1_30_0.symm | inr hi => subst hi; exact hst_g12_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g12_1_31_2 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_42
private def ivs_g12_1_31 : List AQInterval := [⟨2, 268, 2, 4039789, 4679305, 111688806215, 111359817079, 0⟩, ⟨2, 268, 2, 4679306, 5065240, 0, 0, 0⟩, ⟨2, 278, 2, 5065241, 5811395, 0, 0, 0⟩, ⟨2, 282, 2, 5811396, 6000000, 0, 0, 0⟩]
private def mask_g12_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_31 : checkProfileCanon false 31 12 1 ivs_g12_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_31) (mask := mask_g12_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_32_2 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_42
private def ivs_g12_1_32 : List AQInterval := [⟨2, 270, 2, 4170860, 5002824, 74460015010, 74139136187, 0⟩, ⟨2, 271, 2, 5002825, 5313213, 0, 0, 0⟩, ⟨2, 282, 2, 5313214, 6000000, 0, 0, 0⟩]
private def mask_g12_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_32 : checkProfileCanon false 32 12 1 ivs_g12_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_32) (mask := mask_g12_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_33_2 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_42
private def ivs_g12_1_33 : List AQInterval := [⟨2, 273, 2, 4301931, 5239087, 60159210607, 59838357986, 0⟩, ⟨2, 274, 2, 5239088, 5527291, 0, 0, 0⟩, ⟨2, 283, 2, 5527292, 6000000, 0, 0, 0⟩]
private def mask_g12_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_33 : checkProfileCanon false 33 12 1 ivs_g12_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_33) (mask := mask_g12_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_34_2 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_42
private def ivs_g12_1_34 : List AQInterval := [⟨2, 275, 2, 4433002, 5416135, 43628010607, 43309208888, 0⟩, ⟨2, 276, 2, 5416136, 5644547, 0, 0, 0⟩, ⟨2, 283, 2, 5644548, 6000000, 0, 0, 0⟩]
private def mask_g12_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_34 : checkProfileCanon false 34 12 1 ivs_g12_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_34) (mask := mask_g12_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_35_2 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_42
private def ivs_g12_1_35 : List AQInterval := [⟨2, 277, 2, 4564073, 5585431, 27096810607, 26780059790, 0⟩, ⟨2, 278, 2, 5585432, 5749864, 0, 0, 0⟩, ⟨2, 283, 2, 5749865, 6000000, 0, 0, 0⟩]
private def mask_g12_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_35 : checkProfileCanon false 35 12 1 ivs_g12_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_35) (mask := mask_g12_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_36_2 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_42
private def ivs_g12_1_36 : List AQInterval := [⟨2, 277, 2, 4695144, 5673829, 0, 0, 0⟩, ⟨2, 279, 2, 5673830, 5789416, 0, 0, 0⟩, ⟨2, 284, 2, 5789417, 6000000, 0, 0, 0⟩]
private def mask_g12_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386589, 58611140, 20317304, 10565044000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_36 : checkProfileCanon false 36 12 1 ivs_g12_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_36) (mask := mask_g12_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_37_2 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_42
private def ivs_g12_1_37 : List AQInterval := [⟨2, 282, 2, 4826215, 5826699, 16850397467, 16529701264, 0⟩, ⟨2, 284, 2, 5826700, 6000000, 0, 0, 0⟩]
private def mask_g12_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384867, 58156532, 20224603, 10445027488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_37 : checkProfileCanon false 37 12 1 ivs_g12_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_37) (mask := mask_g12_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_38_2 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_42
private def ivs_g12_1_38 : List AQInterval := [⟨2, 283, 2, 4957286, 5940161, 0, 0, 0⟩, ⟨2, 286, 2, 5940162, 6000000, 0, 0, 0⟩]
private def mask_g12_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g12_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (383145, 57703646, 20131902, 10325918470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_38 : checkProfileCanon false 38 12 1 ivs_g12_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_38) (mask := mask_g12_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_2.symm)
    (by intro i hi; unfold mask_g12_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g12_1_39_0 : statsWU 266 88 46 = (451575, 69652575, 25735710, 12690701325) := groupStats_266_88_46
private def ivs_g12_1_39 : List AQInterval := [⟨0, 283, 2, 5088357, 6000000, 0, 0, 0⟩]
private def mask_g12_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451575, 69652575, 25735710, 12690701325)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_39 : checkProfileCanon false 39 12 1 ivs_g12_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_39) (mask := mask_g12_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_40_0 : statsWU 265 88 46 = (449550, 69113925, 25617240, 12547420425) := groupStats_265_88_46
private def ivs_g12_1_40 : List AQInterval := [⟨0, 283, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449550, 69113925, 25617240, 12547420425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_40 : checkProfileCanon false 40 12 1 ivs_g12_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_40) (mask := mask_g12_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g12_1_41_0 : statsWU 264 88 46 = (447525, 68577300, 25498770, 12405214800) := groupStats_264_88_46
private def ivs_g12_1_41 : List AQInterval := [⟨0, 283, 2, 5350499, 6000000, 0, 0, 0⟩]
private def mask_g12_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447525, 68577300, 25498770, 12405214800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_1_41 : checkProfileCanon false 41 12 1 ivs_g12_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_1) (ySt := yStLit) (pSt := pSt_g12_1_41) (mask := mask_g12_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_1_0.symm)
    (by intro i hi; unfold mask_g12_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_1_41_0.symm)
    (by decide +kernel)

theorem groupLo_12_1_ok (d : Nat) (hd1 : 11 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 12 1 ivs = true := by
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
  | 11 => exact ⟨ivs_g12_1_11, hpr_g12_1_11⟩
  | 12 => exact ⟨ivs_g12_1_12, hpr_g12_1_12⟩
  | 13 => exact ⟨ivs_g12_1_13, hpr_g12_1_13⟩
  | 14 => exact ⟨ivs_g12_1_14, hpr_g12_1_14⟩
  | 15 => exact ⟨ivs_g12_1_15, hpr_g12_1_15⟩
  | 16 => exact ⟨ivs_g12_1_16, hpr_g12_1_16⟩
  | 17 => exact ⟨ivs_g12_1_17, hpr_g12_1_17⟩
  | 18 => exact ⟨ivs_g12_1_18, hpr_g12_1_18⟩
  | 19 => exact ⟨ivs_g12_1_19, hpr_g12_1_19⟩
  | 20 => exact ⟨ivs_g12_1_20, hpr_g12_1_20⟩
  | 21 => exact ⟨ivs_g12_1_21, hpr_g12_1_21⟩
  | 22 => exact ⟨ivs_g12_1_22, hpr_g12_1_22⟩
  | 23 => exact ⟨ivs_g12_1_23, hpr_g12_1_23⟩
  | 24 => exact ⟨ivs_g12_1_24, hpr_g12_1_24⟩
  | 25 => exact ⟨ivs_g12_1_25, hpr_g12_1_25⟩
  | 26 => exact ⟨ivs_g12_1_26, hpr_g12_1_26⟩
  | 27 => exact ⟨ivs_g12_1_27, hpr_g12_1_27⟩
  | 28 => exact ⟨ivs_g12_1_28, hpr_g12_1_28⟩
  | 29 => exact ⟨ivs_g12_1_29, hpr_g12_1_29⟩
  | 30 => exact ⟨ivs_g12_1_30, hpr_g12_1_30⟩
  | 31 => exact ⟨ivs_g12_1_31, hpr_g12_1_31⟩
  | 32 => exact ⟨ivs_g12_1_32, hpr_g12_1_32⟩
  | 33 => exact ⟨ivs_g12_1_33, hpr_g12_1_33⟩
  | 34 => exact ⟨ivs_g12_1_34, hpr_g12_1_34⟩
  | 35 => exact ⟨ivs_g12_1_35, hpr_g12_1_35⟩
  | 36 => exact ⟨ivs_g12_1_36, hpr_g12_1_36⟩
  | 37 => exact ⟨ivs_g12_1_37, hpr_g12_1_37⟩
  | 38 => exact ⟨ivs_g12_1_38, hpr_g12_1_38⟩
  | 39 => exact ⟨ivs_g12_1_39, hpr_g12_1_39⟩
  | 40 => exact ⟨ivs_g12_1_40, hpr_g12_1_40⟩
  | 41 => exact ⟨ivs_g12_1_41, hpr_g12_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
