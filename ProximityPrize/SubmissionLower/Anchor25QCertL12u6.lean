import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g12_6_0 := baseRank_88_41
private abbrev pT_g12_6_0 := tailRank_88_41
private theorem hpT_g12_6_0 : buildWUTables 88 41 = (pB_g12_6_0, pT_g12_6_0) := rank_eq_88_41
private abbrev pB_g12_6_2 := baseRank_81_37
private abbrev pT_g12_6_2 := tailRank_81_37
private theorem hpT_g12_6_2 : buildWUTables 81 37 = (pB_g12_6_2, pT_g12_6_2) := rank_eq_81_37
private abbrev pB_g12_6_4 := baseRank_43_19
private abbrev pT_g12_6_4 := tailRank_43_19
private theorem hpT_g12_6_4 : buildWUTables 43 19 = (pB_g12_6_4, pT_g12_6_4) := rank_eq_43_19
private abbrev pB_g12_6_11 := baseRank_76_37
private abbrev pT_g12_6_11 := tailRank_76_37
private theorem hpT_g12_6_11 : buildWUTables 76 37 = (pB_g12_6_11, pT_g12_6_11) := rank_eq_76_37
private abbrev pB_g12_6_12 := baseRank_65_32
private abbrev pT_g12_6_12 := tailRank_65_32
private theorem hpT_g12_6_12 : buildWUTables 65 32 = (pB_g12_6_12, pT_g12_6_12) := rank_eq_65_32
private abbrev pB_g12_6_14 := baseRank_67_30
private abbrev pT_g12_6_14 := tailRank_67_30
private theorem hpT_g12_6_14 : buildWUTables 67 30 = (pB_g12_6_14, pT_g12_6_14) := rank_eq_67_30
private abbrev pB_g12_6_16 := baseRank_72_32
private abbrev pT_g12_6_16 := tailRank_72_32
private theorem hpT_g12_6_16 : buildWUTables 72 32 = (pB_g12_6_16, pT_g12_6_16) := rank_eq_72_32
private abbrev pB_g12_6_22 := baseRank_62_30
private abbrev pT_g12_6_22 := tailRank_62_30
private theorem hpT_g12_6_22 : buildWUTables 62 30 = (pB_g12_6_22, pT_g12_6_22) := rank_eq_62_30
private abbrev pB_g12_6_37 := baseRank_87_41
private abbrev pT_g12_6_37 := tailRank_87_41
private theorem hpT_g12_6_37 : buildWUTables 87 41 = (pB_g12_6_37, pT_g12_6_37) := rank_eq_87_41
private def pTbl_g12_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 37 => (pB_g12_6_37, pT_g12_6_37)
  | 0 => (pB_g12_6_0, pT_g12_6_0)
  | 2 => (pB_g12_6_2, pT_g12_6_2)
  | 4 => (pB_g12_6_4, pT_g12_6_4)
  | 11 => (pB_g12_6_11, pT_g12_6_11)
  | 12 => (pB_g12_6_12, pT_g12_6_12)
  | 14 => (pB_g12_6_14, pT_g12_6_14)
  | 16 => (pB_g12_6_16, pT_g12_6_16)
  | 22 => (pB_g12_6_22, pT_g12_6_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_6_6_0 : statsWU 299 88 41 = (516096, 88168920, 29445808, 17968359528) := groupStats_299_88_41
private theorem hst_g12_6_6_2 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) := groupStats_294_81_37
private def ivs_g12_6_6 : List AQInterval := [⟨2, 250, 3, 763014, 1878154, 84232341404, 83722228561, 0⟩, ⟨2, 249, 3, 1878155, 2140966, 0, 0, 0⟩, ⟨0, 265, 3, 2140967, 2826513, 0, 0, 0⟩, ⟨2, 255, 2, 2826514, 4109484, 169752819423, 169421870298, 0⟩, ⟨2, 255, 2, 4109485, 4820872, 0, 0, 0⟩, ⟨2, 269, 2, 4820873, 6000000, 0, 0, 0⟩]
private def mask_g12_6_6 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g12_6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516096, 88168920, 29445808, 17968359528)
  | 2 => (435195, 72539340, 22856582, 14502695250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_6 : checkProfileCanon false 6 12 6 ivs_g12_6_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_6) (mask := mask_g12_6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_6_0.symm | inr hi => subst hi; exact hst_g12_6_6_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_7_0 : statsWU 298 88 41 = (514080, 87566136, 29328117, 17788127112) := groupStats_298_88_41
private theorem hst_g12_6_7_2 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) := groupStats_293_81_37
private theorem hst_g12_6_7_11 : statsWU 277 76 37 = (364800, 57263340, 18032520, 10785880100) := groupStats_277_76_37
private def ivs_g12_6_7 : List AQInterval := [⟨2, 253, 3, 894085, 2025545, 62344341404, 61836944041, 0⟩, ⟨2, 252, 3, 2025546, 2244462, 0, 0, 0⟩, ⟨0, 267, 3, 2244463, 2890903, 0, 0, 0⟩, ⟨11, 245, 2, 2890904, 4095582, 66435326418, 66154726818, 0⟩, ⟨11, 244, 2, 4095583, 4451289, 0, 0, 0⟩, ⟨11, 265, 2, 4451290, 6000000, 0, 0, 0⟩]
private def mask_g12_6_7 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514080, 87566136, 29328117, 17788127112)
  | 2 => (433485, 72036600, 22764831, 14354889690)
  | 11 => (364800, 57263340, 18032520, 10785880100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_7 : checkProfileCanon false 7 12 6 ivs_g12_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_7) (mask := mask_g12_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_7_2.symm | inr hi => subst hi; exact hst_g12_6_7_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_8_0 : statsWU 297 88 41 = (512064, 86965368, 29210426, 17609098248) := groupStats_297_88_41
private theorem hst_g12_6_8_2 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) := groupStats_292_81_37
private theorem hst_g12_6_8_11 : statsWU 276 76 37 = (363280, 56842300, 17955779, 10669252020) := groupStats_276_76_37
private def ivs_g12_6_8 : List AQInterval := [⟨2, 253, 3, 1025156, 2267972, 0, 0, 0⟩, ⟨2, 254, 3, 2267973, 2299207, 0, 0, 0⟩, ⟨0, 268, 3, 2299208, 2913678, 0, 0, 0⟩, ⟨11, 244, 2, 2913679, 3993224, 65261330391, 64982541111, 0⟩, ⟨11, 244, 2, 3993225, 4359464, 0, 0, 0⟩, ⟨11, 210, 1, 4359465, 6000000, 0, 0, 0⟩]
private def mask_g12_6_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512064, 86965368, 29210426, 17609098248)
  | 2 => (431775, 71535570, 22673080, 14208087900)
  | 11 => (363280, 56842300, 17955779, 10669252020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_8 : checkProfileCanon false 8 12 6 ivs_g12_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_8) (mask := mask_g12_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_8_2.symm | inr hi => subst hi; exact hst_g12_6_8_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_9_0 : statsWU 296 88 41 = (510048, 86366616, 29092735, 17431268904) := groupStats_296_88_41
private theorem hst_g12_6_9_2 : statsWU 291 81 37 = (430065, 71036250, 22581329, 14062286460) := groupStats_291_81_37
private theorem hst_g12_6_9_11 : statsWU 275 76 37 = (361760, 56422780, 17879038, 10553464500) := groupStats_275_76_37
private def ivs_g12_6_9 : List AQInterval := [⟨2, 257, 3, 1156227, 2363409, 0, 0, 0⟩, ⟨2, 258, 3, 2363410, 2380750, 0, 0, 0⟩, ⟨0, 269, 3, 2380751, 2932996, 0, 0, 0⟩, ⟨11, 243, 2, 2932997, 3966999, 52731342366, 52459794366, 0⟩, ⟨11, 244, 2, 3967000, 4278738, 0, 0, 0⟩, ⟨11, 213, 1, 4278739, 6000000, 0, 0, 0⟩]
private def mask_g12_6_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510048, 86366616, 29092735, 17431268904)
  | 2 => (430065, 71036250, 22581329, 14062286460)
  | 11 => (361760, 56422780, 17879038, 10553464500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_9 : checkProfileCanon false 9 12 6 ivs_g12_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_9) (mask := mask_g12_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_9_2.symm | inr hi => subst hi; exact hst_g12_6_9_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_10_0 : statsWU 295 88 41 = (508032, 85769880, 28975044, 17254635048) := groupStats_295_88_41
private theorem hst_g12_6_10_2 : statsWU 290 81 37 = (428355, 70538640, 22489578, 13917481950) := groupStats_290_81_37
private theorem hst_g12_6_10_11 : statsWU 274 76 37 = (360240, 56004780, 17802297, 10438514500) := groupStats_274_76_37
private def ivs_g12_6_10 : List AQInterval := [⟨2, 259, 3, 1287298, 2371227, 0, 0, 0⟩, ⟨0, 269, 3, 2371228, 2919772, 0, 0, 0⟩, ⟨11, 243, 2, 2919773, 3863246, 64107334374, 63830355414, 0⟩, ⟨11, 243, 2, 3863247, 4109454, 0, 0, 0⟩, ⟨11, 220, 1, 4109455, 6000000, 0, 0, 0⟩]
private def mask_g12_6_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508032, 85769880, 28975044, 17254635048)
  | 2 => (428355, 70538640, 22489578, 13917481950)
  | 11 => (360240, 56004780, 17802297, 10438514500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_10 : checkProfileCanon false 10 12 6 ivs_g12_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_10) (mask := mask_g12_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_10_2.symm | inr hi => subst hi; exact hst_g12_6_10_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_11_0 : statsWU 294 88 41 = (506016, 85175160, 28857353, 17079192648) := groupStats_294_88_41
private theorem hst_g12_6_11_11 : statsWU 273 76 37 = (358720, 55588300, 17725556, 10324398980) := groupStats_273_76_37
private def ivs_g12_6_11 : List AQInterval := [⟨0, 261, 3, 1418369, 2375711, 86814581052, 86240488086, 0⟩, ⟨0, 261, 3, 2375712, 2598954, 0, 0, 0⟩, ⟨0, 272, 3, 2598955, 2975463, 0, 0, 0⟩, ⟨11, 243, 2, 2975464, 3917231, 52731342366, 52459794366, 0⟩, ⟨11, 243, 2, 3917232, 4067661, 0, 0, 0⟩, ⟨11, 223, 1, 4067662, 6000000, 0, 0, 0⟩]
private def mask_g12_6_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506016, 85175160, 28857353, 17079192648)
  | 11 => (358720, 55588300, 17725556, 10324398980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_11 : checkProfileCanon false 11 12 6 ivs_g12_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_11) (mask := mask_g12_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_11_0.symm | inr hi => subst hi; exact hst_g12_6_11_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_12_0 : statsWU 293 88 41 = (504000, 84582456, 28739662, 16904937672) := groupStats_293_88_41
private theorem hst_g12_6_12_11 : statsWU 272 76 37 = (357200, 55173340, 17648815, 10211114900) := groupStats_272_76_37
private def ivs_g12_6_12 : List AQInterval := [⟨0, 264, 3, 1549440, 2544101, 61009781052, 60438889494, 0⟩, ⟨0, 264, 3, 2544102, 2718335, 0, 0, 0⟩, ⟨0, 273, 3, 2718336, 2961929, 0, 0, 0⟩, ⟨11, 242, 2, 2961930, 3827783, 51627346374, 51357608694, 0⟩, ⟨11, 243, 2, 3827784, 4047934, 0, 0, 0⟩, ⟨0, 270, 2, 4047935, 5571696, 0, 0, 0⟩, ⟨0, 275, 2, 5571697, 6000000, 0, 0, 0⟩]
private def mask_g12_6_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504000, 84582456, 28739662, 16904937672)
  | 11 => (357200, 55173340, 17648815, 10211114900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_12 : checkProfileCanon false 12 12 6 ivs_g12_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_12) (mask := mask_g12_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_12_0.symm | inr hi => subst hi; exact hst_g12_6_12_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_13_0 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) := groupStats_292_88_41
private theorem hst_g12_6_13_11 : statsWU 271 76 37 = (355680, 54759900, 17572074, 10098659220) := groupStats_271_76_37
private def ivs_g12_6_13 : List AQInterval := [⟨0, 266, 3, 1680511, 2683192, 33675388422, 33110813928, 0⟩, ⟨0, 266, 3, 2683193, 2780247, 0, 0, 0⟩, ⟨11, 239, 2, 2780248, 3337300, 82347334374, 82066734774, 0⟩, ⟨11, 249, 2, 3337301, 4419564, 36747334374, 36475786374, 0⟩, ⟨11, 225, 1, 4419565, 6000000, 206565682243, 206398529363, 0⟩]
private def mask_g12_6_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501984, 83991768, 28621971, 16731866088)
  | 11 => (355680, 54759900, 17572074, 10098659220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_13 : checkProfileCanon false 13 12 6 ivs_g12_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_13) (mask := mask_g12_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_13_0.symm | inr hi => subst hi; exact hst_g12_6_13_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_14_0 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) := groupStats_291_88_41
private theorem hst_g12_6_14_11 : statsWU 270 76 37 = (354160, 54347980, 17495333, 9987028900) := groupStats_270_76_37
private def ivs_g12_6_14 : List AQInterval := [⟨0, 267, 3, 1811582, 2798812, 0, 0, 0⟩, ⟨0, 269, 3, 2798813, 2855966, 0, 0, 0⟩, ⟨11, 239, 2, 2855967, 3476880, 59657350389, 59387612709, 0⟩, ⟨11, 240, 2, 3476881, 3661253, 38217362469, 37956676389, 0⟩, ⟨11, 240, 2, 3661254, 3675542, 27009370545, 26754115425, 0⟩, ⟨11, 252, 2, 3675543, 4805442, 0, 0, 0⟩, ⟨11, 222, 1, 4805443, 6000000, 0, 0, 0⟩]
private def mask_g12_6_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499968, 83403096, 28504280, 16559973864)
  | 11 => (354160, 54347980, 17495333, 9987028900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_14 : checkProfileCanon false 14 12 6 ivs_g12_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_14) (mask := mask_g12_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_14_0.symm | inr hi => subst hi; exact hst_g12_6_14_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_15_0 : statsWU 290 88 41 = (497952, 82816440, 28386589, 16389256968) := groupStats_290_88_41
private theorem hst_g12_6_15_11 : statsWU 269 76 37 = (352640, 53937580, 17418592, 9876220900) := groupStats_269_76_37
private def ivs_g12_6_15 : List AQInterval := [⟨0, 271, 3, 1942653, 2867221, 0, 0, 0⟩, ⟨11, 240, 2, 2867222, 3465239, 72091338366, 71814359406, 0⟩, ⟨11, 240, 2, 3465240, 3638330, 38217362469, 37956676389, 0⟩, ⟨11, 240, 2, 3638331, 3650268, 27009370545, 26754115425, 0⟩, ⟨11, 252, 2, 3650269, 4710077, 17371338366, 17105221326, 0⟩, ⟨11, 252, 2, 4710078, 4792498, 0, 0, 0⟩, ⟨11, 225, 1, 4792499, 6000000, 190325686283, 190163360923, 0⟩]
private def mask_g12_6_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497952, 82816440, 28386589, 16389256968)
  | 11 => (352640, 53937580, 17418592, 9876220900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_15 : checkProfileCanon false 15 12 6 ivs_g12_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_15) (mask := mask_g12_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_15_0.symm | inr hi => subst hi; exact hst_g12_6_15_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_16_0 : statsWU 289 88 41 = (495936, 82231800, 28268898, 16219711368) := groupStats_289_88_41
private theorem hst_g12_6_16_11 : statsWU 268 76 37 = (351120, 53528700, 17341851, 9766232180) := groupStats_268_76_37
private theorem hst_g12_6_16_37 : statsWU 290 87 41 = (488565, 81141599, 27560533, 16050666709) := groupStats_290_87_41
private def ivs_g12_6_16 : List AQInterval := [⟨0, 271, 3, 2073724, 2832140, 0, 0, 0⟩, ⟨37, 270, 3, 2832141, 2846997, 0, 0, 0⟩, ⟨11, 238, 2, 2846998, 3148608, 81211338366, 80932549086, 0⟩, ⟨11, 245, 2, 3148609, 4048553, 43611342366, 43341604686, 0⟩, ⟨11, 259, 2, 4048554, 5212566, 2595326418, 2327399058, 0⟩, ⟨0, 279, 2, 5212567, 6000000, 0, 0, 0⟩]
private def mask_g12_6_16 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 37))))
private def pSt_g12_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495936, 82231800, 28268898, 16219711368)
  | 11 => (351120, 53528700, 17341851, 9766232180)
  | 37 => (488565, 81141599, 27560533, 16050666709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_16 : checkProfileCanon false 16 12 6 ivs_g12_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_16) (mask := mask_g12_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_11.symm | inr hi => subst hi; exact hpT_g12_6_37.symm)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_16_11.symm | inr hi => subst hi; exact hst_g12_6_16_37.symm)
    (by decide +kernel)

private theorem hst_g12_6_17_4 : statsWU 174 43 19 = (76750, 7481000, 2132470, 883149750) := groupStats_174_43_19
private theorem hst_g12_6_17_22 : statsWU 242 62 30 = (216876, 29516278, 8750184, 4847817634) := groupStats_242_62_30
private def ivs_g12_6_17 : List AQInterval := [⟨22, 224, 2, 2204795, 3572977, 0, 0, 0⟩, ⟨22, 225, 2, 3572978, 3612895, 0, 0, 0⟩, ⟨4, 161, 1, 3612896, 5093293, 20259109331, 20220600331, 0⟩, ⟨4, 160, 1, 5093294, 5485715, 0, 0, 0⟩, ⟨4, 165, 1, 5485716, 6000000, 0, 0, 0⟩]
private def mask_g12_6_17 (i : Nat) : Bool := (i == 4) || ((i == 22))
private def pSt_g12_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (76750, 7481000, 2132470, 883149750)
  | 22 => (216876, 29516278, 8750184, 4847817634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_17 : checkProfileCanon false 17 12 6 ivs_g12_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_17) (mask := mask_g12_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_4.symm | inr hi => subst hi; exact hpT_g12_6_22.symm)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_17_4.symm | inr hi => subst hi; exact hst_g12_6_17_22.symm)
    (by decide +kernel)

private theorem hst_g12_6_18_4 : statsWU 173 43 19 = (76250, 7394000, 2118300, 868011750) := groupStats_173_43_19
private theorem hst_g12_6_18_12 : statsWU 251 65 32 = (246279, 34805188, 10421323, 5930583076) := groupStats_251_65_32
private def ivs_g12_6_18 : List AQInterval := [⟨12, 233, 2, 2335866, 3580149, 39919482350, 39709022725, 0⟩, ⟨12, 232, 2, 3580150, 3853978, 0, 0, 0⟩, ⟨4, 163, 1, 3853979, 5469403, 13859109331, 13821394331, 0⟩, ⟨4, 161, 1, 5469404, 5588550, 0, 0, 0⟩, ⟨4, 165, 1, 5588551, 6000000, 0, 0, 0⟩]
private def mask_g12_6_18 (i : Nat) : Bool := (i == 4) || ((i == 12))
private def pSt_g12_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (76250, 7394000, 2118300, 868011750)
  | 12 => (246279, 34805188, 10421323, 5930583076)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_18 : checkProfileCanon false 18 12 6 ivs_g12_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_18) (mask := mask_g12_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_4.symm | inr hi => subst hi; exact hpT_g12_6_12.symm)
    (by intro i hi; unfold mask_g12_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_18_4.symm | inr hi => subst hi; exact hst_g12_6_18_12.symm)
    (by decide +kernel)

private theorem hst_g12_6_19_11 : statsWU 265 76 37 = (346560, 52311180, 17111628, 9441151300) := groupStats_265_76_37
private theorem hst_g12_6_19_12 : statsWU 250 65 32 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_32
private def ivs_g12_6_19 : List AQInterval := [⟨12, 235, 2, 2466937, 3726798, 29148282350, 28939159027, 0⟩, ⟨12, 234, 2, 3726799, 3936980, 0, 0, 0⟩, ⟨11, 255, 2, 3936981, 4947477, 0, 0, 0⟩, ⟨12, 218, 1, 4947478, 6000000, 179404562100, 179287858392, 0⟩]
private def mask_g12_6_19 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (346560, 52311180, 17111628, 9441151300)
  | 12 => (245157, 34523566, 10372890, 5859895954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_19 : checkProfileCanon false 19 12 6 ivs_g12_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_19) (mask := mask_g12_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_11.symm | inr hi => subst hi; exact hpT_g12_6_12.symm)
    (by intro i hi; unfold mask_g12_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_19_11.symm | inr hi => subst hi; exact hst_g12_6_19_12.symm)
    (by decide +kernel)

private theorem hst_g12_6_20_11 : statsWU 264 76 37 = (345040, 51908380, 17034887, 9334409300) := groupStats_264_76_37
private theorem hst_g12_6_20_12 : statsWU 249 65 32 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_32
private def ivs_g12_6_20 : List AQInterval := [⟨12, 233, 2, 2598008, 3860343, 0, 0, 0⟩, ⟨12, 235, 2, 3860344, 3959366, 0, 0, 0⟩, ⟨11, 256, 2, 3959367, 4998599, 0, 0, 0⟩, ⟨11, 257, 2, 4998600, 5061352, 0, 0, 0⟩, ⟨12, 221, 1, 5061353, 6000000, 176601358980, 176483764404, 0⟩]
private def mask_g12_6_20 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345040, 51908380, 17034887, 9334409300)
  | 12 => (244035, 34243066, 10324457, 5789770954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_20 : checkProfileCanon false 20 12 6 ivs_g12_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_20) (mask := mask_g12_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_11.symm | inr hi => subst hi; exact hpT_g12_6_12.symm)
    (by intro i hi; unfold mask_g12_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_20_11.symm | inr hi => subst hi; exact hst_g12_6_20_12.symm)
    (by decide +kernel)

private theorem hst_g12_6_21_2 : statsWU 279 81 37 = (409545, 65177790, 21480317, 12389451600) := groupStats_279_81_37
private theorem hst_g12_6_21_14 : statsWU 253 67 30 = (259749, 37091097, 11268252, 6374811201) := groupStats_253_67_30
private def ivs_g12_6_21 : List AQInterval := [⟨14, 237, 2, 2729079, 3962338, 0, 0, 0⟩, ⟨14, 240, 2, 3962339, 4126483, 0, 0, 0⟩, ⟨2, 270, 2, 4126484, 5169601, 57135215010, 56816485545, 0⟩, ⟨2, 268, 2, 5169602, 5192619, 0, 0, 0⟩, ⟨2, 281, 2, 5192620, 6000000, 0, 0, 0⟩]
private def mask_g12_6_21 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (409545, 65177790, 21480317, 12389451600)
  | 14 => (259749, 37091097, 11268252, 6374811201)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_21 : checkProfileCanon false 21 12 6 ivs_g12_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_21) (mask := mask_g12_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_21_2.symm | inr hi => subst hi; exact hst_g12_6_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_22_2 : statsWU 278 81 37 = (407835, 64700700, 21388566, 12256343490) := groupStats_278_81_37
private theorem hst_g12_6_22_14 : statsWU 252 67 30 = (258571, 36793063, 11216079, 6299408599) := groupStats_252_67_30
private def ivs_g12_6_22 : List AQInterval := [⟨14, 240, 2, 2860150, 4100007, 0, 0, 0⟩, ⟨14, 242, 2, 4100008, 4191252, 0, 0, 0⟩, ⟨2, 270, 2, 4191253, 5233100, 36162423846, 35849804211, 0⟩, ⟨2, 270, 2, 5233101, 5331762, 0, 0, 0⟩, ⟨2, 282, 2, 5331763, 6000000, 0, 0, 0⟩]
private def mask_g12_6_22 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (407835, 64700700, 21388566, 12256343490)
  | 14 => (258571, 36793063, 11216079, 6299408599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_22 : checkProfileCanon false 22 12 6 ivs_g12_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_22) (mask := mask_g12_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_22_2.symm | inr hi => subst hi; exact hst_g12_6_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_23_2 : statsWU 277 81 37 = (406125, 64225320, 21296815, 12124187850) := groupStats_277_81_37
private theorem hst_g12_6_23_14 : statsWU 251 67 30 = (257393, 36496207, 11163906, 6224600887) := groupStats_251_67_30
private def ivs_g12_6_23 : List AQInterval := [⟨14, 243, 2, 2991221, 4198487, 0, 0, 0⟩, ⟨14, 244, 2, 4198488, 4229671, 0, 0, 0⟩, ⟨2, 271, 2, 4229672, 5277422, 38424819423, 38110163178, 0⟩, ⟨2, 270, 2, 5277423, 5318958, 0, 0, 0⟩, ⟨2, 282, 2, 5318959, 6000000, 0, 0, 0⟩]
private def mask_g12_6_23 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (406125, 64225320, 21296815, 12124187850)
  | 14 => (257393, 36496207, 11163906, 6224600887)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_23 : checkProfileCanon false 23 12 6 ivs_g12_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_23) (mask := mask_g12_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_23_2.symm | inr hi => subst hi; exact hst_g12_6_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_24_2 : statsWU 276 81 37 = (404415, 63751650, 21205064, 11992981260) := groupStats_276_81_37
private theorem hst_g12_6_24_16 : statsWU 243 72 32 = (281424, 39102602, 13077284, 6480106006) := groupStats_243_72_32
private def ivs_g12_6_24 : List AQInterval := [⟨16, 237, 2, 3122292, 4246444, 22665026766, 22434640917, 0⟩, ⟨16, 238, 2, 4246445, 4434727, 0, 0, 0⟩, ⟨2, 271, 2, 4434728, 5378888, 0, 0, 0⟩, ⟨2, 282, 2, 5378889, 6000000, 0, 0, 0⟩]
private def mask_g12_6_24 (i : Nat) : Bool := (i == 2) || ((i == 16))
private def pSt_g12_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (404415, 63751650, 21205064, 11992981260)
  | 16 => (281424, 39102602, 13077284, 6480106006)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_24 : checkProfileCanon false 24 12 6 ivs_g12_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_24) (mask := mask_g12_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_16.symm)
    (by intro i hi; unfold mask_g12_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_24_2.symm | inr hi => subst hi; exact hst_g12_6_24_16.symm)
    (by decide +kernel)

private theorem hst_g12_6_25_0 : statsWU 280 88 41 = (477792, 77060760, 27209679, 14745844008) := groupStats_280_88_41
private theorem hst_g12_6_25_11 : statsWU 259 76 37 = (337440, 49917180, 16651182, 8812699700) := groupStats_259_76_37
private def ivs_g12_6_25 : List AQInterval := [⟨11, 248, 2, 3253363, 3961347, 58069322455, 57788810195, 0⟩, ⟨11, 248, 2, 3961348, 4305159, 0, 0, 0⟩, ⟨11, 258, 2, 4305160, 5046564, 0, 0, 0⟩, ⟨0, 281, 2, 5046565, 6000000, 0, 0, 0⟩]
private def mask_g12_6_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (477792, 77060760, 27209679, 14745844008)
  | 11 => (337440, 49917180, 16651182, 8812699700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_25 : checkProfileCanon false 25 12 6 ivs_g12_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_25) (mask := mask_g12_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_25_0.symm | inr hi => subst hi; exact hst_g12_6_25_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_26_2 : statsWU 274 81 37 = (400995, 62809440, 21021562, 11733401550) := groupStats_274_81_37
private theorem hst_g12_6_26_11 : statsWU 258 76 37 = (335920, 49523500, 16574441, 8710736580) := groupStats_258_76_37
private def ivs_g12_6_26 : List AQInterval := [⟨11, 249, 2, 3384434, 4207514, 36635334374, 36363808606, 0⟩, ⟨11, 251, 2, 4207515, 4549097, 0, 0, 0⟩, ⟨2, 271, 2, 4549098, 5352224, 0, 0, 0⟩, ⟨2, 283, 2, 5352225, 6000000, 0, 0, 0⟩]
private def mask_g12_6_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (400995, 62809440, 21021562, 11733401550)
  | 11 => (335920, 49523500, 16574441, 8710736580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_26 : checkProfileCanon false 26 12 6 ivs_g12_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_26) (mask := mask_g12_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_26_2.symm | inr hi => subst hi; exact hst_g12_6_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_27_2 : statsWU 273 81 37 = (399285, 62340900, 20929811, 11605021590) := groupStats_273_81_37
private theorem hst_g12_6_27_11 : statsWU 257 76 37 = (334400, 49131340, 16497700, 8609559300) := groupStats_257_76_37
private def ivs_g12_6_27 : List AQInterval := [⟨11, 252, 2, 3515505, 4449102, 28613330391, 28341815739, 0⟩, ⟨11, 253, 2, 4449103, 4685926, 0, 0, 0⟩, ⟨2, 276, 2, 4685927, 5662217, 0, 0, 0⟩, ⟨2, 283, 2, 5662218, 6000000, 0, 0, 0⟩]
private def mask_g12_6_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (399285, 62340900, 20929811, 11605021590)
  | 11 => (334400, 49131340, 16497700, 8609559300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_27 : checkProfileCanon false 27 12 6 ivs_g12_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_27) (mask := mask_g12_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_27_2.symm | inr hi => subst hi; exact hst_g12_6_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_28_0 : statsWU 277 88 41 = (471744, 75373368, 26856606, 14275057608) := groupStats_277_88_41
private theorem hst_g12_6_28_11 : statsWU 256 76 37 = (332880, 48740700, 16420959, 8509164820) := groupStats_256_76_37
private def ivs_g12_6_28 : List AQInterval := [⟨11, 254, 2, 3646576, 4624626, 19493330391, 19223626059, 0⟩, ⟨11, 255, 2, 4624627, 4810300, 0, 0, 0⟩, ⟨0, 279, 2, 4810301, 5847452, 0, 0, 0⟩, ⟨0, 282, 2, 5847453, 6000000, 0, 0, 0⟩]
private def mask_g12_6_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (471744, 75373368, 26856606, 14275057608)
  | 11 => (332880, 48740700, 16420959, 8509164820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_28 : checkProfileCanon false 28 12 6 ivs_g12_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_28) (mask := mask_g12_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_28_0.symm | inr hi => subst hi; exact hst_g12_6_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_29_2 : statsWU 271 81 37 = (395865, 61408950, 20746309, 11351064360) := groupStats_271_81_37
private def ivs_g12_6_29 : List AQInterval := [⟨2, 263, 2, 3777647, 4352691, 103560819423, 103238082243, 0⟩, ⟨2, 265, 2, 4352692, 4794599, 0, 0, 0⟩, ⟨2, 274, 2, 4794600, 5513960, 0, 0, 0⟩, ⟨2, 284, 2, 5513961, 6000000, 0, 0, 0⟩]
private def mask_g12_6_29 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395865, 61408950, 20746309, 11351064360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_29 : checkProfileCanon false 29 12 6 ivs_g12_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_29) (mask := mask_g12_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_29_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_30_2 : statsWU 270 81 37 = (394155, 60945540, 20654558, 11225480250) := groupStats_270_81_37
private def ivs_g12_6_30 : List AQInterval := [⟨2, 268, 2, 3908718, 4573577, 113733597467, 113400881692, 0⟩, ⟨2, 268, 2, 4573578, 5056531, 0, 0, 0⟩, ⟨2, 281, 2, 5056532, 5878312, 0, 0, 0⟩, ⟨2, 285, 2, 5878313, 6000000, 0, 0, 0⟩]
private def mask_g12_6_30 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394155, 60945540, 20654558, 11225480250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_30 : checkProfileCanon false 30 12 6 ivs_g12_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_30) (mask := mask_g12_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_30_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_31_2 : statsWU 269 81 37 = (392445, 60483840, 20562807, 11100821250) := groupStats_269_81_37
private def ivs_g12_6_31 : List AQInterval := [⟨2, 268, 2, 4039789, 4905109, 52309623846, 51995000949, 0⟩, ⟨2, 270, 2, 4905110, 5202310, 0, 0, 0⟩, ⟨2, 283, 2, 5202311, 5938036, 0, 0, 0⟩, ⟨2, 286, 2, 5938037, 6000000, 0, 0, 0⟩]
private def mask_g12_6_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392445, 60483840, 20562807, 11100821250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_31 : checkProfileCanon false 31 12 6 ivs_g12_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_31) (mask := mask_g12_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_32_0 : statsWU 273 88 41 = (463680, 73151736, 26385842, 13662987912) := groupStats_273_88_41
private theorem hst_g12_6_32_2 : statsWU 268 81 37 = (390735, 60023850, 20471056, 10977083940) := groupStats_268_81_37
private def ivs_g12_6_32 : List AQInterval := [⟨2, 273, 2, 4170860, 5139390, 62767201835, 62442543175, 0⟩, ⟨2, 273, 2, 5139391, 5405567, 0, 0, 0⟩, ⟨0, 282, 2, 5405568, 6000000, 1711111535, 1358178535, 0⟩]
private def mask_g12_6_32 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g12_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (463680, 73151736, 26385842, 13662987912)
  | 2 => (390735, 60023850, 20471056, 10977083940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_32 : checkProfileCanon false 32 12 6 ivs_g12_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_32) (mask := mask_g12_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_32_0.symm | inr hi => subst hi; exact hst_g12_6_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_33_0 : statsWU 272 88 41 = (461664, 72601368, 26268151, 13512737448) := groupStats_272_88_41
private theorem hst_g12_6_33_2 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) := groupStats_267_81_37
private def ivs_g12_6_33 : List AQInterval := [⟨2, 275, 2, 4301931, 5310430, 46351201835, 46028579785, 0⟩, ⟨2, 275, 2, 5310431, 5516006, 0, 0, 0⟩, ⟨0, 282, 2, 5516007, 6000000, 1621511535, 1268589651, 0⟩]
private def mask_g12_6_33 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g12_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (461664, 72601368, 26268151, 13512737448)
  | 2 => (389025, 59565570, 20379305, 10854264900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_33 : checkProfileCanon false 33 12 6 ivs_g12_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_33) (mask := mask_g12_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_2.symm)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_33_0.symm | inr hi => subst hi; exact hst_g12_6_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_6_34_0 : statsWU 271 88 41 = (459648, 72053016, 26150460, 13363585704) := groupStats_271_88_41
private def ivs_g12_6_34 : List AQInterval := [⟨0, 276, 2, 4433002, 5084416, 132376681276, 131995524752, 0⟩, ⟨0, 277, 2, 5084417, 5592530, 0, 0, 0⟩, ⟨0, 283, 2, 5592531, 6000000, 0, 0, 0⟩]
private def mask_g12_6_34 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (459648, 72053016, 26150460, 13363585704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_34 : checkProfileCanon false 34 12 6 ivs_g12_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_34) (mask := mask_g12_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_34_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_35_0 : statsWU 270 88 41 = (457632, 71506680, 26032769, 13215528648) := groupStats_270_88_41
private def ivs_g12_6_35 : List AQInterval := [⟨0, 280, 2, 4564073, 5383979, 118283871308, 117900505876, 0⟩, ⟨0, 280, 2, 5383980, 5828880, 0, 0, 0⟩, ⟨0, 283, 2, 5828881, 6000000, 0, 0, 0⟩]
private def mask_g12_6_35 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (457632, 71506680, 26032769, 13215528648)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_35 : checkProfileCanon false 35 12 6 ivs_g12_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_35) (mask := mask_g12_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_35_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_36_0 : statsWU 269 88 41 = (455616, 70962360, 25915078, 13068562248) := groupStats_269_88_41
private def ivs_g12_6_36 : List AQInterval := [⟨0, 282, 2, 4695144, 5712360, 74987881276, 74613844550, 0⟩, ⟨0, 283, 2, 5712361, 6000000, 0, 0, 0⟩]
private def mask_g12_6_36 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (455616, 70962360, 25915078, 13068562248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_36 : checkProfileCanon false 36 12 6 ivs_g12_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_36) (mask := mask_g12_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_36_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_37_0 : statsWU 268 88 41 = (453600, 70420056, 25797387, 12922682472) := groupStats_268_88_41
private def ivs_g12_6_37 : List AQInterval := [⟨0, 285, 2, 4826215, 5934840, 58341476284, 57967522928, 0⟩, ⟨0, 285, 2, 5934841, 6000000, 0, 0, 0⟩]
private def mask_g12_6_37 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (453600, 70420056, 25797387, 12922682472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_37 : checkProfileCanon false 37 12 6 ivs_g12_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_37) (mask := mask_g12_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_37_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_38_0 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) := groupStats_267_88_41
private def ivs_g12_6_38 : List AQInterval := [⟨0, 283, 2, 4957286, 6000000, 0, 0, 0⟩]
private def mask_g12_6_38 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451584, 69879768, 25679696, 12777885288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_38 : checkProfileCanon false 38 12 6 ivs_g12_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_38) (mask := mask_g12_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_38_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_39_0 : statsWU 266 88 41 = (449568, 69341496, 25562005, 12634166664) := groupStats_266_88_41
private def ivs_g12_6_39 : List AQInterval := [⟨0, 284, 2, 5088357, 6000000, 0, 0, 0⟩]
private def mask_g12_6_39 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449568, 69341496, 25562005, 12634166664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_39 : checkProfileCanon false 39 12 6 ivs_g12_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_39) (mask := mask_g12_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_39_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_40_0 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) := groupStats_265_88_41
private def ivs_g12_6_40 : List AQInterval := [⟨0, 284, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_6_40 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447552, 68805240, 25444314, 12491522568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_40 : checkProfileCanon false 40 12 6 ivs_g12_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_40) (mask := mask_g12_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_40_0.symm)
    (by decide +kernel)

private theorem hst_g12_6_41_0 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) := groupStats_264_88_41
private def ivs_g12_6_41 : List AQInterval := [⟨0, 284, 2, 5350499, 6000000, 0, 0, 0⟩]
private def mask_g12_6_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445536, 68271000, 25326623, 12349948968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_41 : checkProfileCanon false 41 12 6 ivs_g12_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_41) (mask := mask_g12_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_0.symm)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_41_0.symm)
    (by decide +kernel)

theorem groupLo_12_6_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 12 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g12_6_6, hpr_g12_6_6⟩
  | 7 => exact ⟨ivs_g12_6_7, hpr_g12_6_7⟩
  | 8 => exact ⟨ivs_g12_6_8, hpr_g12_6_8⟩
  | 9 => exact ⟨ivs_g12_6_9, hpr_g12_6_9⟩
  | 10 => exact ⟨ivs_g12_6_10, hpr_g12_6_10⟩
  | 11 => exact ⟨ivs_g12_6_11, hpr_g12_6_11⟩
  | 12 => exact ⟨ivs_g12_6_12, hpr_g12_6_12⟩
  | 13 => exact ⟨ivs_g12_6_13, hpr_g12_6_13⟩
  | 14 => exact ⟨ivs_g12_6_14, hpr_g12_6_14⟩
  | 15 => exact ⟨ivs_g12_6_15, hpr_g12_6_15⟩
  | 16 => exact ⟨ivs_g12_6_16, hpr_g12_6_16⟩
  | 17 => exact ⟨ivs_g12_6_17, hpr_g12_6_17⟩
  | 18 => exact ⟨ivs_g12_6_18, hpr_g12_6_18⟩
  | 19 => exact ⟨ivs_g12_6_19, hpr_g12_6_19⟩
  | 20 => exact ⟨ivs_g12_6_20, hpr_g12_6_20⟩
  | 21 => exact ⟨ivs_g12_6_21, hpr_g12_6_21⟩
  | 22 => exact ⟨ivs_g12_6_22, hpr_g12_6_22⟩
  | 23 => exact ⟨ivs_g12_6_23, hpr_g12_6_23⟩
  | 24 => exact ⟨ivs_g12_6_24, hpr_g12_6_24⟩
  | 25 => exact ⟨ivs_g12_6_25, hpr_g12_6_25⟩
  | 26 => exact ⟨ivs_g12_6_26, hpr_g12_6_26⟩
  | 27 => exact ⟨ivs_g12_6_27, hpr_g12_6_27⟩
  | 28 => exact ⟨ivs_g12_6_28, hpr_g12_6_28⟩
  | 29 => exact ⟨ivs_g12_6_29, hpr_g12_6_29⟩
  | 30 => exact ⟨ivs_g12_6_30, hpr_g12_6_30⟩
  | 31 => exact ⟨ivs_g12_6_31, hpr_g12_6_31⟩
  | 32 => exact ⟨ivs_g12_6_32, hpr_g12_6_32⟩
  | 33 => exact ⟨ivs_g12_6_33, hpr_g12_6_33⟩
  | 34 => exact ⟨ivs_g12_6_34, hpr_g12_6_34⟩
  | 35 => exact ⟨ivs_g12_6_35, hpr_g12_6_35⟩
  | 36 => exact ⟨ivs_g12_6_36, hpr_g12_6_36⟩
  | 37 => exact ⟨ivs_g12_6_37, hpr_g12_6_37⟩
  | 38 => exact ⟨ivs_g12_6_38, hpr_g12_6_38⟩
  | 39 => exact ⟨ivs_g12_6_39, hpr_g12_6_39⟩
  | 40 => exact ⟨ivs_g12_6_40, hpr_g12_6_40⟩
  | 41 => exact ⟨ivs_g12_6_41, hpr_g12_6_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
