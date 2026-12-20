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
private def pTbl_g12_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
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
private def ivs_g12_6_6 : List AQInterval := [⟨2, 249, 3, 763014, 2051991, 38084641264, 37240046968, 0⟩, ⟨0, 264, 3, 2051992, 2792291, 0, 0, 0⟩, ⟨2, 255, 2, 2792292, 4132478, 165277185637, 164788655003, 0⟩, ⟨2, 269, 2, 4132479, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_7 : List AQInterval := [⟨2, 252, 3, 894085, 2178981, 24718922946, 23963368570, 0⟩, ⟨0, 266, 3, 2178982, 2859956, 0, 0, 0⟩, ⟨11, 244, 2, 2859957, 4118749, 53789453230, 53384198713, 0⟩, ⟨11, 265, 2, 4118750, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_8 : List AQInterval := [⟨2, 254, 3, 1025156, 2296940, 3300624968, 2618964137, 0⟩, ⟨0, 268, 3, 2296941, 2919924, 0, 0, 0⟩, ⟨11, 244, 2, 2919925, 4106979, 48724105118, 48274243200, 0⟩, ⟨11, 210, 1, 4106980, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_9 : List AQInterval := [⟨2, 258, 3, 1156227, 2373463, 3808786275, 3144889995, 0⟩, ⟨0, 269, 3, 2373464, 2939896, 0, 0, 0⟩, ⟨11, 244, 2, 2939897, 4052151, 52293316801, 51794394993, 0⟩, ⟨11, 213, 1, 4052152, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_10 : List AQInterval := [⟨2, 259, 3, 1287298, 2380878, 0, 0, 0⟩, ⟨0, 269, 3, 2380879, 2926671, 0, 0, 0⟩, ⟨11, 243, 2, 2926672, 3951301, 51722281011, 51184075889, 0⟩, ⟨11, 220, 1, 3951302, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_11 : List AQInterval := [⟨0, 261, 3, 1418369, 2407732, 80379364311, 79323411228, 0⟩, ⟨0, 270, 3, 2407733, 2940517, 0, 0, 0⟩, ⟨11, 243, 2, 2940518, 3919733, 53582641874, 52795063741, 0⟩, ⟨11, 223, 1, 3919734, 6000000, 196392322125, 196172512976, 0⟩]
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
private def ivs_g12_6_12 : List AQInterval := [⟨0, 264, 3, 1549440, 2569440, 56454986405, 55431202359, 0⟩, ⟨0, 272, 3, 2569441, 2964924, 0, 0, 0⟩, ⟨11, 243, 2, 2964925, 3919129, 51039682073, 50442128069, 0⟩, ⟨0, 270, 2, 3919130, 5331411, 71001543213, 70443915963, 0⟩, ⟨0, 275, 2, 5331412, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_13 : List AQInterval := [⟨0, 266, 3, 1680511, 2713586, 26596155334, 25693340625, 0⟩, ⟨11, 237, 2, 2713587, 3182143, 79374838745, 77995516009, 0⟩, ⟨11, 246, 2, 3182144, 4238840, 32416329879, 31944862263, 0⟩, ⟨11, 225, 1, 4238841, 6000000, 192794685614, 192573490166, 0⟩]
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
private def ivs_g12_6_14 : List AQInterval := [⟨0, 269, 3, 1811582, 2839895, 8534533698, 7605321041, 0⟩, ⟨11, 240, 2, 2839896, 3536706, 66550809006, 65516812926, 0⟩, ⟨11, 252, 2, 3536707, 4703174, 21684874915, 21174502631, 0⟩, ⟨11, 222, 1, 4703175, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_15 : List AQInterval := [⟨0, 272, 3, 1942653, 2881176, 0, 0, 0⟩, ⟨11, 240, 2, 2881177, 3561401, 59650869981, 58940461697, 0⟩, ⟨11, 252, 2, 3561402, 4714366, 17956643524, 17439251986, 0⟩, ⟨11, 225, 1, 4714367, 6000000, 171907217913, 171732597482, 0⟩]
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
private def ivs_g12_6_16 : List AQInterval := [⟨0, 271, 3, 2073724, 2849727, 0, 0, 0⟩, ⟨11, 239, 2, 2849728, 3375372, 69825066526, 68765356618, 0⟩, ⟨11, 249, 2, 3375373, 4426771, 29939569866, 29368168173, 0⟩, ⟨0, 277, 2, 4426772, 5744527, 51977106904, 51431020427, 0⟩, ⟨0, 279, 2, 5744528, 6000000, 0, 0, 0⟩]
private def mask_g12_6_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495936, 82231800, 28268898, 16219711368)
  | 11 => (351120, 53528700, 17341851, 9766232180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_16 : checkProfileCanon false 16 12 6 ivs_g12_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_16) (mask := mask_g12_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_0.symm | inr hi => subst hi; exact hpT_g12_6_11.symm)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_16_0.symm | inr hi => subst hi; exact hst_g12_6_16_11.symm)
    (by decide +kernel)

private theorem hst_g12_6_17_4 : statsWU 174 43 19 = (76750, 7481000, 2132470, 883149750) := groupStats_174_43_19
private theorem hst_g12_6_17_22 : statsWU 242 62 30 = (216876, 29516278, 8750184, 4847817634) := groupStats_242_62_30
private def ivs_g12_6_17 : List AQInterval := [⟨22, 225, 2, 2204795, 3590724, 3343932084, 3094670331, 0⟩, ⟨4, 160, 1, 3590725, 5219867, 12535364411, 12461601101, 0⟩, ⟨4, 165, 1, 5219868, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_18 : List AQInterval := [⟨12, 232, 2, 2335866, 3714256, 22387857244, 22038347830, 0⟩, ⟨4, 161, 1, 3714257, 5358669, 10499553968, 10432761874, 0⟩, ⟨4, 165, 1, 5358670, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_19 : List AQInterval := [⟨12, 234, 2, 2466937, 3833569, 15792672788, 15427143752, 0⟩, ⟨11, 255, 2, 3833570, 4936929, 3632961848, 3235694301, 0⟩, ⟨12, 218, 1, 4936930, 6000000, 159719039186, 159550458945, 0⟩]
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
private def ivs_g12_6_20 : List AQInterval := [⟨12, 235, 2, 2598008, 3944757, 3862364587, 3576175695, 0⟩, ⟨11, 257, 2, 3944758, 5011814, 9085022178, 8621286994, 0⟩, ⟨12, 221, 1, 5011815, 6000000, 173938187280, 173650683407, 0⟩]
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
private def ivs_g12_6_21 : List AQInterval := [⟨14, 240, 2, 2729079, 4054796, 11898305422, 11558641119, 0⟩, ⟨2, 268, 2, 4054797, 5130624, 31809646458, 31276478464, 0⟩, ⟨2, 281, 2, 5130625, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_22 : List AQInterval := [⟨14, 242, 2, 2860150, 4158622, 5956681983, 5653237381, 0⟩, ⟨2, 270, 2, 4158623, 5242470, 36089681529, 35568856889, 0⟩, ⟨2, 281, 2, 5242471, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_23 : List AQInterval := [⟨14, 244, 2, 2991221, 4223076, 2279208066, 1980961991, 0⟩, ⟨2, 270, 2, 4223077, 5295898, 13986190175, 13523475928, 0⟩, ⟨2, 282, 2, 5295899, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_24 : List AQInterval := [⟨16, 238, 2, 3122292, 4309251, 22561608902, 22182960207, 0⟩, ⟨2, 271, 2, 4309252, 5374694, 5387691149, 4923311360, 0⟩, ⟨2, 282, 2, 5374695, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_25 : List AQInterval := [⟨11, 248, 2, 3253363, 4058119, 49917119091, 48767887481, 0⟩, ⟨11, 258, 2, 4058120, 5012903, 6318166054, 5820227595, 0⟩, ⟨0, 281, 2, 5012904, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_26 : List AQInterval := [⟨11, 251, 2, 3384434, 4314864, 40639946398, 39782590191, 0⟩, ⟨2, 271, 2, 4314865, 5328872, 12788351712, 12322944467, 0⟩, ⟨2, 283, 2, 5328873, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_27 : List AQInterval := [⟨11, 253, 2, 3515505, 4515040, 29436586517, 28930164835, 0⟩, ⟨2, 274, 2, 4515041, 5551214, 372624016, 0, 0⟩, ⟨2, 283, 2, 5551215, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_28 : List AQInterval := [⟨11, 255, 2, 3646576, 4688344, 20336844780, 19889728419, 0⟩, ⟨0, 279, 2, 4688345, 5760003, 42894578860, 42289772515, 0⟩, ⟨0, 281, 2, 5760004, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_29 : List AQInterval := [⟨2, 265, 2, 3777647, 4500100, 105787020759, 104503783909, 0⟩, ⟨2, 274, 2, 4500101, 5485930, 11556927854, 11006487667, 0⟩, ⟨2, 284, 2, 5485931, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_30 : List AQInterval := [⟨2, 268, 2, 3908718, 4784940, 85155685846, 84178080738, 0⟩, ⟨2, 278, 2, 4784941, 5742054, 0, 0, 0⟩, ⟨2, 284, 2, 5742055, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_31 : List AQInterval := [⟨2, 270, 2, 4039789, 5007231, 61806754947, 61024794199, 0⟩, ⟨2, 281, 2, 5007232, 5873903, 0, 0, 0⟩, ⟨2, 285, 2, 5873904, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_32 : List AQInterval := [⟨2, 273, 2, 4170860, 5198641, 53992438912, 53262334452, 0⟩, ⟨0, 282, 2, 5198642, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_33 : List AQInterval := [⟨2, 275, 2, 4301931, 5362899, 38687968109, 38068378886, 0⟩, ⟨0, 282, 2, 5362900, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_34 : List AQInterval := [⟨0, 277, 2, 4433002, 5258542, 115708427121, 111586858097, 0⟩, ⟨0, 282, 2, 5258543, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_35 : List AQInterval := [⟨0, 280, 2, 4564073, 5558802, 88695072050, 87795695927, 0⟩, ⟨0, 283, 2, 5558803, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_36 : List AQInterval := [⟨0, 283, 2, 4695144, 5783719, 73865479517, 73022429247, 0⟩, ⟨0, 283, 2, 5783720, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_37 : List AQInterval := [⟨0, 285, 2, 4826215, 5978170, 51117270102, 50397653661, 0⟩, ⟨0, 283, 2, 5978171, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_6_39 : List AQInterval := [⟨0, 283, 2, 5088357, 6000000, 0, 0, 0⟩]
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
