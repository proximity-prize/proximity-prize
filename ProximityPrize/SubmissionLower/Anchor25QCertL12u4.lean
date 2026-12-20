import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g12_4_0 := baseRank_88_43
private abbrev pT_g12_4_0 := tailRank_88_43
private theorem hpT_g12_4_0 : buildWUTables 88 43 = (pB_g12_4_0, pT_g12_4_0) := rank_eq_88_43
private abbrev pB_g12_4_2 := baseRank_81_39
private abbrev pT_g12_4_2 := tailRank_81_39
private theorem hpT_g12_4_2 : buildWUTables 81 39 = (pB_g12_4_2, pT_g12_4_2) := rank_eq_81_39
private abbrev pB_g12_4_11 := baseRank_76_39
private abbrev pT_g12_4_11 := tailRank_76_39
private theorem hpT_g12_4_11 : buildWUTables 76 39 = (pB_g12_4_11, pT_g12_4_11) := rank_eq_76_39
private abbrev pB_g12_4_12 := baseRank_65_34
private abbrev pT_g12_4_12 := tailRank_65_34
private theorem hpT_g12_4_12 : buildWUTables 65 34 = (pB_g12_4_12, pT_g12_4_12) := rank_eq_65_34
private abbrev pB_g12_4_14 := baseRank_67_32
private abbrev pT_g12_4_14 := tailRank_67_32
private theorem hpT_g12_4_14 : buildWUTables 67 32 = (pB_g12_4_14, pT_g12_4_14) := rank_eq_67_32
private abbrev pB_g12_4_23 := baseRank_67_35
private abbrev pT_g12_4_23 := tailRank_67_35
private theorem hpT_g12_4_23 : buildWUTables 67 35 = (pB_g12_4_23, pT_g12_4_23) := rank_eq_67_35
private def pTbl_g12_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 23 => (pB_g12_4_23, pT_g12_4_23)
  | 0 => (pB_g12_4_0, pT_g12_4_0)
  | 2 => (pB_g12_4_2, pT_g12_4_2)
  | 11 => (pB_g12_4_11, pT_g12_4_11)
  | 12 => (pB_g12_4_12, pT_g12_4_12)
  | 14 => (pB_g12_4_14, pT_g12_4_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_4_8_0 : statsWU 297 88 43 = (514096, 87311818, 29385928, 17679093014) := groupStats_297_88_43
private theorem hst_g12_4_8_2 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) := groupStats_292_81_39
private theorem hst_g12_4_8_11 : statsWU 276 76 39 = (363519, 56879823, 17973943, 10676280771) := groupStats_276_76_39
private def ivs_g12_4_8 : List AQInterval := [⟨2, 255, 3, 1025156, 2187806, 63128347758, 62623375668, 0⟩, ⟨2, 254, 3, 2187807, 2384946, 0, 0, 0⟩, ⟨0, 270, 3, 2384947, 3046559, 0, 0, 0⟩, ⟨11, 247, 2, 3046560, 4259207, 58239326418, 57960353724, 0⟩, ⟨11, 245, 2, 4259208, 4462019, 0, 0, 0⟩, ⟨11, 209, 1, 4462020, 6000000, 0, 0, 0⟩]
private def mask_g12_4_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514096, 87311818, 29385928, 17679093014)
  | 2 => (434300, 71955340, 22872280, 14291290800)
  | 11 => (363519, 56879823, 17973943, 10676280771)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_8 : checkProfileCanon false 8 12 4 ivs_g12_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_8) (mask := mask_g12_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_8_2.symm | inr hi => subst hi; exact hst_g12_4_8_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_9_0 : statsWU 296 88 43 = (512072, 86710690, 29267546, 17500557998) := groupStats_296_88_43
private theorem hst_g12_4_9_2 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) := groupStats_291_81_39
private theorem hst_g12_4_9_11 : statsWU 275 76 39 = (361998, 56460027, 17897126, 10560417075) := groupStats_275_76_39
private def ivs_g12_4_9 : List AQInterval := [⟨2, 253, 3, 1156227, 2337059, 0, 0, 0⟩, ⟨2, 256, 3, 2337060, 2443965, 0, 0, 0⟩, ⟨0, 270, 3, 2443966, 3034673, 0, 0, 0⟩, ⟨11, 246, 2, 3034674, 4164315, 57059330391, 56782169208, 0⟩, ⟨11, 245, 2, 4164316, 4382215, 0, 0, 0⟩, ⟨11, 212, 1, 4382216, 6000000, 0, 0, 0⟩]
private def mask_g12_4_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512072, 86710690, 29267546, 17500557998)
  | 2 => (432580, 71453100, 22779740, 14144636720)
  | 11 => (361998, 56460027, 17897126, 10560417075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_9 : checkProfileCanon false 9 12 4 ivs_g12_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_9) (mask := mask_g12_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_9_2.symm | inr hi => subst hi; exact hst_g12_4_9_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_10_0 : statsWU 295 88 43 = (510048, 86111586, 29149164, 17323223214) := groupStats_295_88_43
private theorem hst_g12_4_10_2 : statsWU 290 81 39 = (430860, 70952580, 22687200, 13998985400) := groupStats_290_81_39
private theorem hst_g12_4_10_11 : statsWU 274 76 39 = (360477, 56041752, 17820309, 10445391450) := groupStats_274_76_39
private def ivs_g12_4_10 : List AQInterval := [⟨2, 258, 3, 1287298, 2492485, 0, 0, 0⟩, ⟨2, 259, 3, 2492486, 2517707, 0, 0, 0⟩, ⟨0, 272, 3, 2517708, 3084761, 0, 0, 0⟩, ⟨11, 246, 2, 3084762, 4134609, 57059330391, 56782169208, 0⟩, ⟨11, 245, 2, 4134610, 4318098, 0, 0, 0⟩, ⟨11, 215, 1, 4318099, 6000000, 0, 0, 0⟩]
private def mask_g12_4_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510048, 86111586, 29149164, 17323223214)
  | 2 => (430860, 70952580, 22687200, 13998985400)
  | 11 => (360477, 56041752, 17820309, 10445391450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_10 : checkProfileCanon false 10 12 4 ivs_g12_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_10) (mask := mask_g12_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_10_2.symm | inr hi => subst hi; exact hst_g12_4_10_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_11_0 : statsWU 294 88 43 = (508024, 85514506, 29030782, 17147084614) := groupStats_294_88_43
private theorem hst_g12_4_11_2 : statsWU 289 81 39 = (429140, 70453780, 22594660, 13854333400) := groupStats_289_81_39
private theorem hst_g12_4_11_11 : statsWU 273 76 39 = (358956, 55624998, 17743492, 10331200854) := groupStats_273_76_39
private def ivs_g12_4_11 : List AQInterval := [⟨2, 262, 3, 1418369, 2546132, 0, 0, 0⟩, ⟨0, 272, 3, 2546133, 3069931, 0, 0, 0⟩, ⟨11, 245, 2, 3069932, 4050975, 55899334374, 55623984702, 0⟩, ⟨11, 245, 2, 4050976, 4276006, 0, 0, 0⟩, ⟨11, 220, 1, 4276007, 6000000, 0, 0, 0⟩]
private def mask_g12_4_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508024, 85514506, 29030782, 17147084614)
  | 2 => (429140, 70453780, 22594660, 13854333400)
  | 11 => (358956, 55624998, 17743492, 10331200854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_11 : checkProfileCanon false 11 12 4 ivs_g12_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_11) (mask := mask_g12_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_11_2.symm | inr hi => subst hi; exact hst_g12_4_11_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_12_0 : statsWU 293 88 43 = (506000, 84919450, 28912400, 16972138150) := groupStats_293_88_43
private theorem hst_g12_4_12_2 : statsWU 288 81 39 = (427420, 69956700, 22502120, 13710677280) := groupStats_288_81_39
private theorem hst_g12_4_12_11 : statsWU 272 76 39 = (357435, 55209765, 17666675, 10217842245) := groupStats_272_76_39
private def ivs_g12_4_12 : List AQInterval := [⟨2, 262, 3, 1549440, 2520784, 0, 0, 0⟩, ⟨0, 272, 3, 2520785, 3055012, 0, 0, 0⟩, ⟨11, 245, 2, 3055013, 4036253, 55899334374, 55623984702, 0⟩, ⟨11, 245, 2, 4036254, 4260200, 0, 0, 0⟩, ⟨11, 224, 1, 4260201, 6000000, 213203682243, 213035211720, 0⟩]
private def mask_g12_4_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506000, 84919450, 28912400, 16972138150)
  | 2 => (427420, 69956700, 22502120, 13710677280)
  | 11 => (357435, 55209765, 17666675, 10217842245)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_12 : checkProfileCanon false 12 12 4 ivs_g12_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_12) (mask := mask_g12_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_12_2.symm | inr hi => subst hi; exact hst_g12_4_12_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_13_0 : statsWU 292 88 43 = (503976, 84326418, 28794018, 16798379774) := groupStats_292_88_43
private theorem hst_g12_4_13_11 : statsWU 271 76 39 = (355914, 54796053, 17589858, 10105312581) := groupStats_271_76_39
private def ivs_g12_4_13 : List AQInterval := [⟨0, 265, 3, 1680511, 2671248, 50132995820, 49569316561, 0⟩, ⟨0, 265, 3, 2671249, 2791173, 0, 0, 0⟩, ⟨0, 274, 3, 2791174, 3075996, 0, 0, 0⟩, ⟨11, 245, 2, 3075997, 4020943, 55899334374, 55623984702, 0⟩, ⟨11, 245, 2, 4020944, 4243140, 0, 0, 0⟩, ⟨0, 272, 2, 4243141, 5720767, 0, 0, 0⟩, ⟨0, 275, 2, 5720768, 5997225, 0, 0, 0⟩, ⟨0, 276, 2, 5997226, 6000000, 0, 0, 0⟩]
private def mask_g12_4_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503976, 84326418, 28794018, 16798379774)
  | 11 => (355914, 54796053, 17589858, 10105312581)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_13 : checkProfileCanon false 13 12 4 ivs_g12_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_13) (mask := mask_g12_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_13_0.symm | inr hi => subst hi; exact hst_g12_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_14_0 : statsWU 291 88 43 = (501952, 83735410, 28675636, 16625805438) := groupStats_291_88_43
private theorem hst_g12_4_14_11 : statsWU 270 76 39 = (354393, 54383862, 17513041, 9993608820) := groupStats_270_76_39
private def ivs_g12_4_14 : List AQInterval := [⟨0, 268, 3, 1811582, 2708790, 54171373711, 53598416165, 0⟩, ⟨0, 268, 3, 2708791, 2896445, 0, 0, 0⟩, ⟨11, 240, 2, 2896446, 3563770, 61647346374, 61375619724, 0⟩, ⟨11, 240, 2, 3563771, 3659424, 39081362469, 38820504885, 0⟩, ⟨11, 240, 2, 3659425, 3673503, 27855370545, 27599947494, 0⟩, ⟨11, 251, 2, 3673504, 4737174, 0, 0, 0⟩, ⟨11, 223, 1, 4737175, 6000000, 0, 0, 0⟩]
private def mask_g12_4_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501952, 83735410, 28675636, 16625805438)
  | 11 => (354393, 54383862, 17513041, 9993608820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_14 : checkProfileCanon false 14 12 4 ivs_g12_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_14) (mask := mask_g12_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_14_0.symm | inr hi => subst hi; exact hst_g12_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_15_0 : statsWU 290 88 43 = (499928, 83146426, 28557254, 16454411094) := groupStats_290_88_43
private theorem hst_g12_4_15_11 : statsWU 269 76 39 = (352872, 53973192, 17436224, 9882727920) := groupStats_269_76_39
private def ivs_g12_4_15 : List AQInterval := [⟨0, 269, 3, 1942653, 2916003, 0, 0, 0⟩, ⟨11, 240, 2, 2916004, 3541734, 61647346374, 61375619724, 0⟩, ⟨11, 242, 2, 3541735, 3884099, 18729370545, 18475759005, 0⟩, ⟨11, 254, 2, 3884100, 4938899, 0, 0, 0⟩, ⟨11, 222, 1, 4938900, 6000000, 0, 0, 0⟩]
private def mask_g12_4_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499928, 83146426, 28557254, 16454411094)
  | 11 => (352872, 53973192, 17436224, 9882727920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_15 : checkProfileCanon false 15 12 4 ivs_g12_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_15) (mask := mask_g12_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_15_0.symm | inr hi => subst hi; exact hst_g12_4_15_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_16_0 : statsWU 289 88 43 = (497904, 82559466, 28438872, 16284192694) := groupStats_289_88_43
private theorem hst_g12_4_16_11 : statsWU 268 76 39 = (351351, 53564043, 17359407, 9772666839) := groupStats_268_76_39
private def ivs_g12_4_16 : List AQInterval := [⟨0, 273, 3, 2073724, 2990377, 0, 0, 0⟩, ⟨11, 241, 2, 2990378, 3670970, 51425350389, 51157246761, 0⟩, ⟨11, 243, 2, 3670971, 3974003, 8563374588, 8313386070, 0⟩, ⟨11, 255, 2, 3974004, 4993660, 0, 0, 0⟩, ⟨11, 226, 1, 4993661, 6000000, 184779686283, 184618461804, 0⟩]
private def mask_g12_4_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497904, 82559466, 28438872, 16284192694)
  | 11 => (351351, 53564043, 17359407, 9772666839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_16 : checkProfileCanon false 16 12 4 ivs_g12_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_16) (mask := mask_g12_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_16_0.symm | inr hi => subst hi; exact hst_g12_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_17_0 : statsWU 288 88 43 = (495880, 81974530, 28320490, 16115146190) := groupStats_288_88_43
private theorem hst_g12_4_17_11 : statsWU 267 76 39 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_39
private def ivs_g12_4_17 : List AQInterval := [⟨0, 273, 3, 2204795, 2954371, 0, 0, 0⟩, ⟨11, 241, 2, 2954372, 3489152, 74149334374, 73870362077, 0⟩, ⟨11, 241, 2, 3489153, 3706867, 17689374588, 17437574559, 0⟩, ⟨11, 241, 2, 3706868, 3717738, 28901366505, 28644131943, 0⟩, ⟨11, 252, 2, 3717739, 4771922, 0, 0, 0⟩, ⟨0, 279, 2, 4771923, 6000000, 0, 0, 0⟩]
private def mask_g12_4_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495880, 81974530, 28320490, 16115146190)
  | 11 => (349830, 53156415, 17282590, 9663422535)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_17 : checkProfileCanon false 17 12 4 ivs_g12_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_17) (mask := mask_g12_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_17_0.symm | inr hi => subst hi; exact hst_g12_4_17_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_18_0 : statsWU 287 88 43 = (493856, 81391618, 28202108, 15947267534) := groupStats_287_88_43
private theorem hst_g12_4_18_2 : statsWU 282 81 39 = (417100, 67010340, 21946880, 12869461400) := groupStats_282_81_39
private theorem hst_g12_4_18_11 : statsWU 266 76 39 = (348309, 52750308, 17205773, 9554991966) := groupStats_266_76_39
private theorem hst_g12_4_18_23 : statsWU 271 67 35 = (283815, 43092875, 12393850, 7916376825) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 67 35 = (39865, 1865325, 1538075, 94607975)) (by decide +kernel : tailPlate 67 35 = (1190, 52955)) (by decide +kernel)
private def ivs_g12_4_18 : List AQInterval := [⟨0, 272, 3, 2335866, 2914131, 0, 0, 0⟩, ⟨23, 249, 2, 2914132, 4027671, 31077826017, 30846099102, 0⟩, ⟨11, 258, 2, 4027672, 5152830, 0, 0, 0⟩, ⟨2, 279, 2, 5152831, 6000000, 0, 0, 0⟩]
private def mask_g12_4_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11) || (((i == 23)))))
private def pSt_g12_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493856, 81391618, 28202108, 15947267534)
  | 2 => (417100, 67010340, 21946880, 12869461400)
  | 11 => (348309, 52750308, 17205773, 9554991966)
  | 23 => (283815, 43092875, 12393850, 7916376825)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_18 : checkProfileCanon false 18 12 4 ivs_g12_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_18) (mask := mask_g12_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_11.symm | inr hi => subst hi; exact hpT_g12_4_23.symm)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_18_11.symm | inr hi => subst hi; exact hst_g12_4_18_23.symm)
    (by decide +kernel)

private theorem hst_g12_4_19_11 : statsWU 265 76 39 = (346788, 52345722, 17128956, 9447372090) := groupStats_265_76_39
private theorem hst_g12_4_19_12 : statsWU 250 65 34 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_34
private def ivs_g12_4_19 : List AQInterval := [⟨12, 235, 2, 2466937, 3726798, 29148282350, 28939159027, 0⟩, ⟨12, 234, 2, 3726799, 3936980, 0, 0, 0⟩, ⟨11, 255, 2, 3936981, 4954691, 0, 0, 0⟩, ⟨12, 218, 1, 4954692, 6000000, 179404562100, 179287858392, 0⟩]
private def mask_g12_4_19 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (346788, 52345722, 17128956, 9447372090)
  | 12 => (245157, 34523566, 10372890, 5859895954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_19 : checkProfileCanon false 19 12 4 ivs_g12_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_19) (mask := mask_g12_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_11.symm | inr hi => subst hi; exact hpT_g12_4_12.symm)
    (by intro i hi; unfold mask_g12_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_19_11.symm | inr hi => subst hi; exact hst_g12_4_19_12.symm)
    (by decide +kernel)

private theorem hst_g12_4_20_11 : statsWU 264 76 39 = (345267, 51942657, 17052139, 9340559865) := groupStats_264_76_39
private theorem hst_g12_4_20_12 : statsWU 249 65 34 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_34
private def ivs_g12_4_20 : List AQInterval := [⟨12, 233, 2, 2598008, 3860343, 0, 0, 0⟩, ⟨12, 235, 2, 3860344, 3959366, 0, 0, 0⟩, ⟨11, 256, 2, 3959367, 5006985, 0, 0, 0⟩, ⟨11, 259, 2, 5006986, 5182955, 0, 0, 0⟩, ⟨12, 221, 1, 5182956, 6000000, 176601358980, 176483764404, 0⟩]
private def mask_g12_4_20 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345267, 51942657, 17052139, 9340559865)
  | 12 => (244035, 34243066, 10324457, 5789770954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_20 : checkProfileCanon false 20 12 4 ivs_g12_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_20) (mask := mask_g12_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_11.symm | inr hi => subst hi; exact hpT_g12_4_12.symm)
    (by intro i hi; unfold mask_g12_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_20_11.symm | inr hi => subst hi; exact hst_g12_4_20_12.symm)
    (by decide +kernel)

private theorem hst_g12_4_21_0 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) := groupStats_284_88_43
private theorem hst_g12_4_21_11 : statsWU 263 76 39 = (343746, 51541113, 16975322, 9234552249) := groupStats_263_76_39
private theorem hst_g12_4_21_12 : statsWU 248 65 34 = (242913, 33963688, 10276024, 5720205832) := groupStats_248_65_34
private def ivs_g12_4_21 : List AQInterval := [⟨12, 236, 2, 2729079, 3974772, 0, 0, 0⟩, ⟨11, 256, 2, 3974773, 4992912, 0, 0, 0⟩, ⟨0, 280, 2, 4992913, 6000000, 0, 0, 0⟩]
private def mask_g12_4_21 (i : Nat) : Bool := (i == 0) || ((i == 11) || ((i == 12)))
private def pSt_g12_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 11 => (343746, 51541113, 16975322, 9234552249)
  | 12 => (242913, 33963688, 10276024, 5720205832)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_21 : checkProfileCanon false 21 12 4 ivs_g12_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_21) (mask := mask_g12_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_11.symm | inr hi => subst hi; exact hpT_g12_4_12.symm)
    (by intro i hi; unfold mask_g12_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_21_11.symm | inr hi => subst hi; exact hst_g12_4_21_12.symm)
    (by decide +kernel)

private theorem hst_g12_4_22_2 : statsWU 278 81 39 = (410220, 65080500, 21576720, 12328132680) := groupStats_278_81_39
private theorem hst_g12_4_22_14 : statsWU 252 67 32 = (260766, 37106388, 11358512, 6352949394) := groupStats_252_67_32
private def ivs_g12_4_22 : List AQInterval := [⟨14, 242, 2, 2860150, 4046639, 35177053262, 34955634055, 0⟩, ⟨14, 241, 2, 4046640, 4277077, 0, 0, 0⟩, ⟨2, 269, 2, 4277078, 5180086, 48568828278, 48256428978, 0⟩, ⟨2, 269, 2, 5180087, 5295606, 0, 0, 0⟩, ⟨2, 280, 2, 5295607, 6000000, 0, 0, 0⟩]
private def mask_g12_4_22 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (410220, 65080500, 21576720, 12328132680)
  | 14 => (260766, 37106388, 11358512, 6352949394)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_22 : checkProfileCanon false 22 12 4 ivs_g12_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_22) (mask := mask_g12_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_22_2.symm | inr hi => subst hi; exact hst_g12_4_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_23_2 : statsWU 277 81 39 = (408500, 64602340, 21484180, 12195204200) := groupStats_277_81_39
private theorem hst_g12_4_23_14 : statsWU 251 67 32 = (259578, 36807012, 11305690, 6277506642) := groupStats_251_67_32
private def ivs_g12_4_23 : List AQInterval := [⟨14, 243, 2, 2991221, 4173956, 22655456462, 22436861116, 0⟩, ⟨14, 242, 2, 4173957, 4304724, 0, 0, 0⟩, ⟨2, 271, 2, 4304725, 5285650, 53256819423, 52940323083, 0⟩, ⟨2, 270, 2, 5285651, 5361012, 0, 0, 0⟩, ⟨2, 280, 2, 5361013, 6000000, 0, 0, 0⟩]
private def mask_g12_4_23 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (408500, 64602340, 21484180, 12195204200)
  | 14 => (259578, 36807012, 11305690, 6277506642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_23 : checkProfileCanon false 23 12 4 ivs_g12_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_23) (mask := mask_g12_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_23_2.symm | inr hi => subst hi; exact hst_g12_4_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_24_2 : statsWU 276 81 39 = (406780, 64125900, 21391640, 12063230320) := groupStats_276_81_39
private theorem hst_g12_4_24_14 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) := groupStats_250_67_32
private def ivs_g12_4_24 : List AQInterval := [⟨14, 243, 2, 3122292, 4326450, 0, 0, 0⟩, ⟨14, 244, 2, 4326451, 4371790, 0, 0, 0⟩, ⟨2, 272, 2, 4371791, 5403944, 34386423846, 34074024546, 0⟩, ⟨2, 272, 2, 5403945, 5498411, 0, 0, 0⟩, ⟨2, 280, 2, 5498412, 6000000, 0, 0, 0⟩]
private def mask_g12_4_24 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (406780, 64125900, 21391640, 12063230320)
  | 14 => (258390, 36508824, 11252868, 6202661454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_24 : checkProfileCanon false 24 12 4 ivs_g12_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_24) (mask := mask_g12_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_14.symm)
    (by intro i hi; unfold mask_g12_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_24_2.symm | inr hi => subst hi; exact hst_g12_4_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_4_25_0 : statsWU 280 88 43 = (479688, 77367906, 27373434, 14804476654) := groupStats_280_88_43
private theorem hst_g12_4_25_11 : statsWU 259 76 39 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_39
private def ivs_g12_4_25 : List AQInterval := [⟨11, 248, 2, 3253363, 3959129, 58999322455, 58718625590, 0⟩, ⟨11, 248, 2, 3959130, 4305855, 0, 0, 0⟩, ⟨11, 260, 2, 4305856, 5163181, 0, 0, 0⟩, ⟨0, 281, 2, 5163182, 6000000, 0, 0, 0⟩]
private def mask_g12_4_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (479688, 77367906, 27373434, 14804476654)
  | 11 => (337662, 49950147, 16668054, 8818507035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_25 : checkProfileCanon false 25 12 4 ivs_g12_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_25) (mask := mask_g12_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_25_0.symm | inr hi => subst hi; exact hst_g12_4_25_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_26_2 : statsWU 274 81 39 = (403340, 63178180, 21206560, 11802132600) := groupStats_274_81_39
private theorem hst_g12_4_26_11 : statsWU 258 76 39 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_39
private def ivs_g12_4_26 : List AQInterval := [⟨11, 249, 2, 3384434, 4207237, 37535334374, 37263629956, 0⟩, ⟨11, 251, 2, 4207238, 4553345, 0, 0, 0⟩, ⟨2, 270, 2, 4553346, 5319090, 0, 0, 0⟩, ⟨2, 281, 2, 5319091, 6000000, 0, 0, 0⟩]
private def mask_g12_4_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403340, 63178180, 21206560, 11802132600)
  | 11 => (336141, 49556208, 16591237, 8716476834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_26 : checkProfileCanon false 26 12 4 ivs_g12_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_26) (mask := mask_g12_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_26_2.symm | inr hi => subst hi; exact hst_g12_4_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_27_2 : statsWU 273 81 39 = (401620, 62706900, 21114020, 11673001880) := groupStats_273_81_39
private theorem hst_g12_4_27_11 : statsWU 257 76 39 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_39
private def ivs_g12_4_27 : List AQInterval := [⟨11, 252, 2, 3515505, 4450077, 29513330391, 29241637089, 0⟩, ⟨11, 253, 2, 4450078, 4692279, 0, 0, 0⟩, ⟨2, 273, 2, 4692280, 5531120, 0, 0, 0⟩, ⟨2, 281, 2, 5531121, 6000000, 0, 0, 0⟩]
private def mask_g12_4_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (401620, 62706900, 21114020, 11673001880)
  | 11 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_27 : checkProfileCanon false 27 12 4 ivs_g12_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_27) (mask := mask_g12_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_27_2.symm | inr hi => subst hi; exact hst_g12_4_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_28_2 : statsWU 272 81 39 = (399900, 62237340, 21021480, 11544812000) := groupStats_272_81_39
private theorem hst_g12_4_28_11 : statsWU 256 76 39 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_39
private def ivs_g12_4_28 : List AQInterval := [⟨11, 254, 2, 3646576, 4626341, 20387330391, 20117448600, 0⟩, ⟨11, 255, 2, 4626342, 4818160, 0, 0, 0⟩, ⟨2, 276, 2, 4818161, 5719840, 0, 0, 0⟩, ⟨2, 281, 2, 5719841, 6000000, 0, 0, 0⟩]
private def mask_g12_4_28 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (399900, 62237340, 21021480, 11544812000)
  | 11 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_28 : checkProfileCanon false 28 12 4 ivs_g12_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_28) (mask := mask_g12_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_28_2.symm | inr hi => subst hi; exact hst_g12_4_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_29_0 : statsWU 276 88 43 = (471592, 75113170, 26899906, 14176522558) := groupStats_276_88_43
private theorem hst_g12_4_29_11 : statsWU 255 76 39 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_39
private def ivs_g12_4_29 : List AQInterval := [⟨11, 258, 2, 3777647, 4772993, 24675314563, 24398297888, 0⟩, ⟨11, 257, 2, 4772994, 4929688, 0, 0, 0⟩, ⟨0, 281, 2, 4929689, 5937448, 35685506459, 35326343338, 0⟩, ⟨0, 281, 2, 5937449, 6000000, 0, 0, 0⟩]
private def mask_g12_4_29 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (471592, 75113170, 26899906, 14176522558)
  | 11 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_29 : checkProfileCanon false 29 12 4 ivs_g12_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_29) (mask := mask_g12_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_29_0.symm | inr hi => subst hi; exact hst_g12_4_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_30_2 : statsWU 270 81 39 = (396460, 61303380, 20836400, 11291241000) := groupStats_270_81_39
private theorem hst_g12_4_30_11 : statsWU 254 76 39 = (330057, 47995662, 16283969, 8316189180) := groupStats_254_76_39
private def ivs_g12_4_30 : List AQInterval := [⟨11, 260, 2, 3908718, 4932219, 15549314563, 15274109399, 0⟩, ⟨2, 279, 2, 4932220, 5866860, 0, 0, 0⟩, ⟨2, 282, 2, 5866861, 6000000, 0, 0, 0⟩]
private def mask_g12_4_30 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g12_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396460, 61303380, 20836400, 11291241000)
  | 11 => (330057, 47995662, 16283969, 8316189180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_30 : checkProfileCanon false 30 12 4 ivs_g12_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_30) (mask := mask_g12_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_30_2.symm | inr hi => subst hi; exact hst_g12_4_30_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_31_2 : statsWU 269 81 39 = (394740, 60838980, 20743860, 11165853000) := groupStats_269_81_39
private def ivs_g12_4_31 : List AQInterval := [⟨2, 268, 2, 4039789, 4684382, 108607206215, 108278599390, 0⟩, ⟨2, 268, 2, 4684383, 5063041, 0, 0, 0⟩, ⟨2, 281, 2, 5063042, 5956947, 0, 0, 0⟩, ⟨2, 282, 2, 5956948, 6000000, 0, 0, 0⟩]
private def mask_g12_4_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394740, 60838980, 20743860, 11165853000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_31 : checkProfileCanon false 31 12 4 ivs_g12_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_31) (mask := mask_g12_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_32_2 : statsWU 268 81 39 = (393020, 60376300, 20651320, 11041392080) := groupStats_268_81_39
private def ivs_g12_4_32 : List AQInterval := [⟨2, 271, 2, 4170860, 5054454, 73666410607, 73343882249, 0⟩, ⟨2, 271, 2, 5054455, 5304368, 0, 0, 0⟩, ⟨2, 283, 2, 5304369, 6000000, 0, 0, 0⟩]
private def mask_g12_4_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393020, 60376300, 20651320, 11041392080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_32 : checkProfileCanon false 32 12 4 ivs_g12_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_32) (mask := mask_g12_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_33_2 : statsWU 267 81 39 = (391300, 59915340, 20558780, 10917854800) := groupStats_267_81_39
private def ivs_g12_4_33 : List AQInterval := [⟨2, 273, 2, 4301931, 5237011, 57154410607, 56833930769, 0⟩, ⟨2, 274, 2, 5237012, 5513906, 0, 0, 0⟩, ⟨2, 283, 2, 5513907, 6000000, 0, 0, 0⟩]
private def mask_g12_4_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391300, 59915340, 20558780, 10917854800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_33 : checkProfileCanon false 33 12 4 ivs_g12_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_33) (mask := mask_g12_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_34_2 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) := groupStats_266_81_39
private def ivs_g12_4_34 : List AQInterval := [⟨2, 275, 2, 4433002, 5413240, 40642410607, 40323979289, 0⟩, ⟨2, 276, 2, 5413241, 5632770, 0, 0, 0⟩, ⟨2, 283, 2, 5632771, 5998422, 0, 0, 0⟩, ⟨2, 284, 2, 5998423, 6000000, 0, 0, 0⟩]
private def mask_g12_4_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389580, 59456100, 20466240, 10795237720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_34 : checkProfileCanon false 34 12 4 ivs_g12_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_34) (mask := mask_g12_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_35_2 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) := groupStats_265_81_39
private def ivs_g12_4_35 : List AQInterval := [⟨2, 277, 2, 4564073, 5581733, 24130410607, 23814027809, 0⟩, ⟨2, 278, 2, 5581734, 5735015, 0, 0, 0⟩, ⟨2, 284, 2, 5735016, 6000000, 0, 0, 0⟩]
private def mask_g12_4_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387860, 58998580, 20373700, 10673537400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_35 : checkProfileCanon false 35 12 4 ivs_g12_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_35) (mask := mask_g12_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_36_2 : statsWU 264 81 39 = (386140, 58542780, 20281160, 10552750400) := groupStats_264_81_39
private def ivs_g12_4_36 : List AQInterval := [⟨2, 280, 2, 4695144, 5664522, 30357597467, 30035225527, 0⟩, ⟨2, 279, 2, 5664523, 5772137, 0, 0, 0⟩, ⟨2, 285, 2, 5772138, 6000000, 0, 0, 0⟩]
private def mask_g12_4_36 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386140, 58542780, 20281160, 10552750400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_36 : checkProfileCanon false 36 12 4 ivs_g12_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_36) (mask := mask_g12_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_36_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_37_2 : statsWU 263 81 39 = (384420, 58088700, 20188620, 10432873280) := groupStats_263_81_39
private def ivs_g12_4_37 : List AQInterval := [⟨2, 281, 2, 4826215, 5852513, 0, 0, 0⟩, ⟨2, 282, 2, 5852514, 5896677, 0, 0, 0⟩, ⟨2, 285, 2, 5896678, 5997295, 0, 0, 0⟩, ⟨2, 286, 2, 5997296, 6000000, 0, 0, 0⟩]
private def mask_g12_4_37 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384420, 58088700, 20188620, 10432873280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_37 : checkProfileCanon false 37 12 4 ivs_g12_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_37) (mask := mask_g12_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_37_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_38_0 : statsWU 267 88 43 = (453376, 70158418, 25834468, 12828708574) := groupStats_267_88_43
private def ivs_g12_4_38 : List AQInterval := [⟨0, 285, 2, 4957286, 6000000, 45311086284, 44942719512, 0⟩]
private def mask_g12_4_38 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (453376, 70158418, 25834468, 12828708574)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_38 : checkProfileCanon false 38 12 4 ivs_g12_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_38) (mask := mask_g12_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_38_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_39_0 : statsWU 266 88 43 = (451352, 69618010, 25716086, 12684419638) := groupStats_266_88_43
private def ivs_g12_4_39 : List AQInterval := [⟨0, 283, 2, 5088357, 6000000, 0, 0, 0⟩]
private def mask_g12_4_39 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451352, 69618010, 25716086, 12684419638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_39 : checkProfileCanon false 39 12 4 ivs_g12_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_39) (mask := mask_g12_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_39_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_40_0 : statsWU 265 88 43 = (449328, 69079626, 25597704, 12541209494) := groupStats_265_88_43
private def ivs_g12_4_40 : List AQInterval := [⟨0, 283, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_4_40 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449328, 69079626, 25597704, 12541209494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_40 : checkProfileCanon false 40 12 4 ivs_g12_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_40) (mask := mask_g12_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_40_0.symm)
    (by decide +kernel)

private theorem hst_g12_4_41_0 : statsWU 264 88 43 = (447304, 68543266, 25479322, 12399074094) := groupStats_264_88_43
private def ivs_g12_4_41 : List AQInterval := [⟨0, 283, 2, 5350499, 5995146, 0, 0, 0⟩, ⟨0, 284, 2, 5995147, 6000000, 0, 0, 0⟩]
private def mask_g12_4_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447304, 68543266, 25479322, 12399074094)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_41 : checkProfileCanon false 41 12 4 ivs_g12_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_41) (mask := mask_g12_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_0.symm)
    (by intro i hi; unfold mask_g12_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_41_0.symm)
    (by decide +kernel)

theorem groupLo_12_4_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 12 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g12_4_8, hpr_g12_4_8⟩
  | 9 => exact ⟨ivs_g12_4_9, hpr_g12_4_9⟩
  | 10 => exact ⟨ivs_g12_4_10, hpr_g12_4_10⟩
  | 11 => exact ⟨ivs_g12_4_11, hpr_g12_4_11⟩
  | 12 => exact ⟨ivs_g12_4_12, hpr_g12_4_12⟩
  | 13 => exact ⟨ivs_g12_4_13, hpr_g12_4_13⟩
  | 14 => exact ⟨ivs_g12_4_14, hpr_g12_4_14⟩
  | 15 => exact ⟨ivs_g12_4_15, hpr_g12_4_15⟩
  | 16 => exact ⟨ivs_g12_4_16, hpr_g12_4_16⟩
  | 17 => exact ⟨ivs_g12_4_17, hpr_g12_4_17⟩
  | 18 => exact ⟨ivs_g12_4_18, hpr_g12_4_18⟩
  | 19 => exact ⟨ivs_g12_4_19, hpr_g12_4_19⟩
  | 20 => exact ⟨ivs_g12_4_20, hpr_g12_4_20⟩
  | 21 => exact ⟨ivs_g12_4_21, hpr_g12_4_21⟩
  | 22 => exact ⟨ivs_g12_4_22, hpr_g12_4_22⟩
  | 23 => exact ⟨ivs_g12_4_23, hpr_g12_4_23⟩
  | 24 => exact ⟨ivs_g12_4_24, hpr_g12_4_24⟩
  | 25 => exact ⟨ivs_g12_4_25, hpr_g12_4_25⟩
  | 26 => exact ⟨ivs_g12_4_26, hpr_g12_4_26⟩
  | 27 => exact ⟨ivs_g12_4_27, hpr_g12_4_27⟩
  | 28 => exact ⟨ivs_g12_4_28, hpr_g12_4_28⟩
  | 29 => exact ⟨ivs_g12_4_29, hpr_g12_4_29⟩
  | 30 => exact ⟨ivs_g12_4_30, hpr_g12_4_30⟩
  | 31 => exact ⟨ivs_g12_4_31, hpr_g12_4_31⟩
  | 32 => exact ⟨ivs_g12_4_32, hpr_g12_4_32⟩
  | 33 => exact ⟨ivs_g12_4_33, hpr_g12_4_33⟩
  | 34 => exact ⟨ivs_g12_4_34, hpr_g12_4_34⟩
  | 35 => exact ⟨ivs_g12_4_35, hpr_g12_4_35⟩
  | 36 => exact ⟨ivs_g12_4_36, hpr_g12_4_36⟩
  | 37 => exact ⟨ivs_g12_4_37, hpr_g12_4_37⟩
  | 38 => exact ⟨ivs_g12_4_38, hpr_g12_4_38⟩
  | 39 => exact ⟨ivs_g12_4_39, hpr_g12_4_39⟩
  | 40 => exact ⟨ivs_g12_4_40, hpr_g12_4_40⟩
  | 41 => exact ⟨ivs_g12_4_41, hpr_g12_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
