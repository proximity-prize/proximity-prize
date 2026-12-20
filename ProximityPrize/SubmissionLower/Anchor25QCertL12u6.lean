import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup29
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

private abbrev pB_g12_6_1 := baseRank_61_30
private abbrev pT_g12_6_1 := tailRank_61_30
private theorem hpT_g12_6_1 : buildWUTables 61 30 = (pB_g12_6_1, pT_g12_6_1) := rank_eq_61_30
private abbrev pB_g12_6_2 := baseRank_58_28
private abbrev pT_g12_6_2 := tailRank_58_28
private theorem hpT_g12_6_2 : buildWUTables 58 28 = (pB_g12_6_2, pT_g12_6_2) := rank_eq_58_28
private abbrev pB_g12_6_3 := baseRank_43_19
private abbrev pT_g12_6_3 := tailRank_43_19
private theorem hpT_g12_6_3 : buildWUTables 43 19 = (pB_g12_6_3, pT_g12_6_3) := rank_eq_43_19
private abbrev pB_g12_6_4 := baseRank_62_30
private abbrev pT_g12_6_4 := tailRank_62_30
private theorem hpT_g12_6_4 : buildWUTables 62 30 = (pB_g12_6_4, pT_g12_6_4) := rank_eq_62_30
private abbrev pB_g12_6_5 := baseRank_76_37
private abbrev pT_g12_6_5 := tailRank_76_37
private theorem hpT_g12_6_5 : buildWUTables 76 37 = (pB_g12_6_5, pT_g12_6_5) := rank_eq_76_37
private abbrev pB_g12_6_6 := baseRank_65_32
private abbrev pT_g12_6_6 := tailRank_65_32
private theorem hpT_g12_6_6 : buildWUTables 65 32 = (pB_g12_6_6, pT_g12_6_6) := rank_eq_65_32
private abbrev pB_g12_6_14 := baseRank_67_30
private abbrev pT_g12_6_14 := tailRank_67_30
private theorem hpT_g12_6_14 : buildWUTables 67 30 = (pB_g12_6_14, pT_g12_6_14) := rank_eq_67_30
private abbrev pB_g12_6_19 := baseRank_72_32
private abbrev pT_g12_6_19 := tailRank_72_32
private theorem hpT_g12_6_19 : buildWUTables 72 32 = (pB_g12_6_19, pT_g12_6_19) := rank_eq_72_32
private abbrev pB_g12_6_36 := baseRank_88_41
private abbrev pT_g12_6_36 := tailRank_88_41
private theorem hpT_g12_6_36 : buildWUTables 88 41 = (pB_g12_6_36, pT_g12_6_36) := rank_eq_88_41
private abbrev pB_g12_6_40 := baseRank_62_28
private abbrev pT_g12_6_40 := tailRank_62_28
private theorem hpT_g12_6_40 : buildWUTables 62 28 = (pB_g12_6_40, pT_g12_6_40) := rank_eq_62_28
private abbrev pB_g12_6_51 := baseRank_81_37
private abbrev pT_g12_6_51 := tailRank_81_37
private theorem hpT_g12_6_51 : buildWUTables 81 37 = (pB_g12_6_51, pT_g12_6_51) := rank_eq_81_37
private def pTbl_g12_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 1 => (pB_g12_6_1, pT_g12_6_1)
  | 2 => (pB_g12_6_2, pT_g12_6_2)
  | 3 => (pB_g12_6_3, pT_g12_6_3)
  | 4 => (pB_g12_6_4, pT_g12_6_4)
  | 5 => (pB_g12_6_5, pT_g12_6_5)
  | 6 => (pB_g12_6_6, pT_g12_6_6)
  | 14 => (pB_g12_6_14, pT_g12_6_14)
  | 19 => (pB_g12_6_19, pT_g12_6_19)
  | 36 => (pB_g12_6_36, pT_g12_6_36)
  | 40 => (pB_g12_6_40, pT_g12_6_40)
  | 51 => (pB_g12_6_51, pT_g12_6_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_6_6_5 : statsWU 278 76 37 = (366320, 57685900, 18109261, 10903351780) := groupStats_278_76_37
private theorem hst_g12_6_6_36 : statsWU 299 88 41 = (516096, 88168920, 29445808, 17968359528) := groupStats_299_88_41
private theorem hst_g12_6_6_51 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) := groupStats_294_81_37
private def ivs_g12_6_6 : List AQInterval := [⟨51, 249, 3, 763014, 1902714, 36025351626, 34989484490, 0⟩, ⟨36, 261, 3, 1902715, 2460093, 17155970184, 16147675779, 0⟩, ⟨36, 270, 3, 2460094, 2815863, 0, 0, 0⟩, ⟨5, 243, 2, 2815864, 3687102, 80487378365, 79861567698, 0⟩, ⟨5, 211, 1, 3687103, 6000000, 0, 0, 0⟩]
private def mask_g12_6_6 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_6_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366320, 57685900, 18109261, 10903351780)
  | 36 => (516096, 88168920, 29445808, 17968359528)
  | 51 => (435195, 72539340, 22856582, 14502695250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_6 : checkProfileCanon false 6 12 6 ivs_g12_6_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_6) (mask := mask_g12_6_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_6_36.symm | inr hi => subst hi; exact hst_g12_6_6_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_7_5 : statsWU 277 76 37 = (364800, 57263340, 18032520, 10785880100) := groupStats_277_76_37
private theorem hst_g12_6_7_36 : statsWU 298 88 41 = (514080, 87566136, 29328117, 17788127112) := groupStats_298_88_41
private theorem hst_g12_6_7_51 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) := groupStats_293_81_37
private def ivs_g12_6_7 : List AQInterval := [⟨51, 251, 3, 894085, 2031365, 18898944852, 17970352018, 0⟩, ⟨36, 263, 3, 2031366, 2577986, 0, 0, 0⟩, ⟨36, 272, 3, 2577987, 2835816, 0, 0, 0⟩, ⟨5, 242, 2, 2835817, 3545848, 80680548922, 79914204980, 0⟩, ⟨5, 216, 1, 3545849, 6000000, 0, 0, 0⟩]
private def mask_g12_6_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364800, 57263340, 18032520, 10785880100)
  | 36 => (514080, 87566136, 29328117, 17788127112)
  | 51 => (433485, 72036600, 22764831, 14354889690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_7 : checkProfileCanon false 7 12 6 ivs_g12_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_7) (mask := mask_g12_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_7_36.symm | inr hi => subst hi; exact hst_g12_6_7_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_8_5 : statsWU 276 76 37 = (363280, 56842300, 17955779, 10669252020) := groupStats_276_76_37
private theorem hst_g12_6_8_36 : statsWU 297 88 41 = (512064, 86965368, 29210426, 17609098248) := groupStats_297_88_41
private theorem hst_g12_6_8_51 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) := groupStats_292_81_37
private def ivs_g12_6_8 : List AQInterval := [⟨51, 254, 3, 1025156, 2152730, 9452523399, 8616748671, 0⟩, ⟨36, 265, 3, 2152731, 2651598, 0, 0, 0⟩, ⟨36, 272, 3, 2651599, 2823951, 0, 0, 0⟩, ⟨5, 240, 2, 2823952, 3211998, 93824055921, 90625865060, 0⟩, ⟨51, 259, 2, 3211999, 4109230, 104779620219, 104007002866, 0⟩, ⟨5, 212, 1, 4109231, 6000000, 0, 0, 0⟩]
private def mask_g12_6_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363280, 56842300, 17955779, 10669252020)
  | 36 => (512064, 86965368, 29210426, 17609098248)
  | 51 => (431775, 71535570, 22673080, 14208087900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_8 : checkProfileCanon false 8 12 6 ivs_g12_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_8) (mask := mask_g12_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_8_36.symm | inr hi => subst hi; exact hst_g12_6_8_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_9_2 : statsWU 250 58 28 = (199578, 27773706, 7545684, 4699644764) := groupStats_250_58_28
private theorem hst_g12_6_9_5 : statsWU 275 76 37 = (361760, 56422780, 17879038, 10553464500) := groupStats_275_76_37
private theorem hst_g12_6_9_6 : statsWU 260 65 32 = (256377, 37390276, 10857220, 6592432924) := groupStats_260_65_32
private theorem hst_g12_6_9_40 : statsWU 246 62 28 = (219240, 30277450, 8814260, 5052578650) := groupStats_246_62_28
private def ivs_g12_6_9 : List AQInterval := [⟨2, 213, 2, 1156227, 2506325, 15777961609, 15447748105, 0⟩, ⟨6, 230, 2, 2506326, 3487590, 10584681454, 10178644856, 0⟩, ⟨40, 206, 1, 3487591, 5592824, 139143536064, 138966214765, 0⟩, ⟨5, 275, 2, 5592825, 6000000, 0, 0, 0⟩]
private def mask_g12_6_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 40))))
private def pSt_g12_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199578, 27773706, 7545684, 4699644764)
  | 5 => (361760, 56422780, 17879038, 10553464500)
  | 6 => (256377, 37390276, 10857220, 6592432924)
  | 40 => (219240, 30277450, 8814260, 5052578650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_9 : checkProfileCanon false 9 12 6 ivs_g12_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_9) (mask := mask_g12_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_6.symm | inr hi => subst hi; exact hpT_g12_6_40.symm)
    (by intro i hi; unfold mask_g12_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_9_6.symm | inr hi => subst hi; exact hst_g12_6_9_40.symm)
    (by decide +kernel)

private theorem hst_g12_6_10_2 : statsWU 249 58 28 = (198679, 27548956, 7511087, 4643457264) := groupStats_249_58_28
private theorem hst_g12_6_10_3 : statsWU 181 43 19 = (80250, 8104000, 2231660, 994057750) := groupStats_181_43_19
private theorem hst_g12_6_10_5 : statsWU 274 76 37 = (360240, 56004780, 17802297, 10438514500) := groupStats_274_76_37
private theorem hst_g12_6_10_6 : statsWU 259 65 32 = (255255, 37098556, 10808787, 6516585724) := groupStats_259_65_32
private def ivs_g12_6_10 : List AQInterval := [⟨2, 215, 2, 1287298, 2621238, 12386217106, 12048793434, 0⟩, ⟨6, 231, 2, 2621239, 3589696, 1743965959, 1347097427, 0⟩, ⟨3, 161, 1, 3589697, 4846528, 10140159999, 10077771538, 0⟩, ⟨5, 213, 1, 4846529, 6000000, 0, 0, 0⟩]
private def mask_g12_6_10 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 6))))
private def pSt_g12_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198679, 27548956, 7511087, 4643457264)
  | 3 => (80250, 8104000, 2231660, 994057750)
  | 5 => (360240, 56004780, 17802297, 10438514500)
  | 6 => (255255, 37098556, 10808787, 6516585724)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_10 : checkProfileCanon false 10 12 6 ivs_g12_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_10) (mask := mask_g12_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_6.symm)
    (by intro i hi; unfold mask_g12_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_10_5.symm | inr hi => subst hi; exact hst_g12_6_10_6.symm)
    (by decide +kernel)

private theorem hst_g12_6_11_2 : statsWU 248 58 28 = (197780, 27325105, 7476490, 4587718365) := groupStats_248_58_28
private theorem hst_g12_6_11_3 : statsWU 180 43 19 = (79750, 8013500, 2217490, 977677250) := groupStats_180_43_19
private theorem hst_g12_6_11_5 : statsWU 273 76 37 = (358720, 55588300, 17725556, 10324398980) := groupStats_273_76_37
private theorem hst_g12_6_11_14 : statsWU 263 67 30 = (271529, 40136227, 11789982, 7162074491) := groupStats_263_67_30
private def ivs_g12_6_11 : List AQInterval := [⟨2, 216, 2, 1418369, 2727263, 5513013922, 5209751758, 0⟩, ⟨14, 236, 2, 2727264, 3676041, 12099020500, 11592034592, 0⟩, ⟨3, 162, 1, 3676042, 4806514, 12515392991, 12451553720, 0⟩, ⟨5, 215, 1, 4806515, 6000000, 0, 0, 0⟩]
private def mask_g12_6_11 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197780, 27325105, 7476490, 4587718365)
  | 3 => (79750, 8013500, 2217490, 977677250)
  | 5 => (358720, 55588300, 17725556, 10324398980)
  | 14 => (271529, 40136227, 11789982, 7162074491)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_11 : checkProfileCanon false 11 12 6 ivs_g12_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_11) (mask := mask_g12_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_11_5.symm | inr hi => subst hi; exact hst_g12_6_11_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_12_2 : statsWU 247 58 28 = (196881, 27102153, 7441893, 4532426269) := groupStats_247_58_28
private theorem hst_g12_6_12_3 : statsWU 179 43 19 = (79250, 7923500, 2203320, 961477250) := groupStats_179_43_19
private theorem hst_g12_6_12_5 : statsWU 272 76 37 = (357200, 55173340, 17648815, 10211114900) := groupStats_272_76_37
private theorem hst_g12_6_12_14 : statsWU 262 67 30 = (270351, 39826413, 11737809, 7080593409) := groupStats_262_67_30
private def ivs_g12_6_12 : List AQInterval := [⟨2, 218, 2, 1549440, 2815659, 3226550807, 2953011963, 0⟩, ⟨14, 237, 2, 2815660, 3745063, 8483038067, 8057233474, 0⟩, ⟨3, 162, 1, 3745064, 4760625, 12117942459, 12045038507, 0⟩, ⟨5, 218, 1, 4760626, 6000000, 0, 0, 0⟩]
private def mask_g12_6_12 (i : Nat) : Bool := (i == 2) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196881, 27102153, 7441893, 4532426269)
  | 3 => (79250, 7923500, 2203320, 961477250)
  | 5 => (357200, 55173340, 17648815, 10211114900)
  | 14 => (270351, 39826413, 11737809, 7080593409)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_12 : checkProfileCanon false 12 12 6 ivs_g12_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_12) (mask := mask_g12_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_12_5.symm | inr hi => subst hi; exact hst_g12_6_12_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_13_1 : statsWU 256 61 30 = (224688, 32104592, 8935936, 5566370912) := groupStats_256_61_30
private theorem hst_g12_6_13_3 : statsWU 178 43 19 = (78750, 7834000, 2189150, 945456750) := groupStats_178_43_19
private theorem hst_g12_6_13_5 : statsWU 271 76 37 = (355680, 54759900, 17572074, 10098659220) := groupStats_271_76_37
private theorem hst_g12_6_13_14 : statsWU 261 67 30 = (269173, 39517777, 11685636, 6999730777) := groupStats_261_67_30
private def ivs_g12_6_13 : List AQInterval := [⟨1, 225, 2, 1680511, 2901137, 19147488951, 18719193829, 0⟩, ⟨14, 238, 2, 2901138, 3806764, 5791981954, 5354345870, 0⟩, ⟨3, 162, 1, 3806765, 4719801, 11723772391, 11638187869, 0⟩, ⟨5, 221, 1, 4719802, 6000000, 0, 0, 0⟩]
private def mask_g12_6_13 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (224688, 32104592, 8935936, 5566370912)
  | 3 => (78750, 7834000, 2189150, 945456750)
  | 5 => (355680, 54759900, 17572074, 10098659220)
  | 14 => (269173, 39517777, 11685636, 6999730777)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_13 : checkProfileCanon false 13 12 6 ivs_g12_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_13) (mask := mask_g12_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_13_5.symm | inr hi => subst hi; exact hst_g12_6_13_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_14_1 : statsWU 255 61 30 = (223696, 31850640, 8895760, 5501359200) := groupStats_255_61_30
private theorem hst_g12_6_14_3 : statsWU 177 43 19 = (78250, 7745000, 2174980, 929614750) := groupStats_177_43_19
private theorem hst_g12_6_14_5 : statsWU 270 76 37 = (354160, 54347980, 17495333, 9987028900) := groupStats_270_76_37
private theorem hst_g12_6_14_14 : statsWU 260 67 30 = (267995, 39210319, 11633463, 6919484239) := groupStats_260_67_30
private def ivs_g12_6_14 : List AQInterval := [⟨1, 226, 2, 1811582, 3012332, 11198385073, 10815500768, 0⟩, ⟨14, 239, 2, 3012333, 3885438, 0, 0, 0⟩, ⟨3, 162, 1, 3885439, 4755896, 9678857783, 9598540674, 0⟩, ⟨5, 225, 1, 4755897, 6000000, 0, 0, 0⟩]
private def mask_g12_6_14 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 5) || ((i == 14))))
private def pSt_g12_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (223696, 31850640, 8895760, 5501359200)
  | 3 => (78250, 7745000, 2174980, 929614750)
  | 5 => (354160, 54347980, 17495333, 9987028900)
  | 14 => (267995, 39210319, 11633463, 6919484239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_14 : checkProfileCanon false 14 12 6 ivs_g12_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_14) (mask := mask_g12_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_14_5.symm | inr hi => subst hi; exact hst_g12_6_14_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_15_1 : statsWU 254 61 30 = (222704, 31597680, 8855584, 5436854400) := groupStats_254_61_30
private theorem hst_g12_6_15_5 : statsWU 269 76 37 = (352640, 53937580, 17418592, 9876220900) := groupStats_269_76_37
private theorem hst_g12_6_15_14 : statsWU 259 67 30 = (266817, 38904039, 11581290, 6839851439) := groupStats_259_67_30
private def ivs_g12_6_15 : List AQInterval := [⟨1, 228, 2, 1942653, 3119559, 7954531836, 7610044340, 0⟩, ⟨14, 240, 2, 3119560, 3925634, 0, 0, 0⟩, ⟨5, 256, 2, 3925635, 4745213, 4828198685, 4341949689, 0⟩, ⟨5, 230, 1, 4745214, 6000000, 204730870062, 204453711538, 0⟩]
private def mask_g12_6_15 (i : Nat) : Bool := (i == 1) || ((i == 5) || ((i == 14)))
private def pSt_g12_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (222704, 31597680, 8855584, 5436854400)
  | 5 => (352640, 53937580, 17418592, 9876220900)
  | 14 => (266817, 38904039, 11581290, 6839851439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_15 : checkProfileCanon false 15 12 6 ivs_g12_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_15) (mask := mask_g12_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_14.symm)
    (by intro i hi; unfold mask_g12_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_15_5.symm | inr hi => subst hi; exact hst_g12_6_15_14.symm)
    (by decide +kernel)

private theorem hst_g12_6_16_1 : statsWU 253 61 30 = (221712, 31345712, 8815408, 5372854528) := groupStats_253_61_30
private theorem hst_g12_6_16_3 : statsWU 175 43 19 = (77250, 7568500, 2146640, 898462250) := groupStats_175_43_19
private theorem hst_g12_6_16_5 : statsWU 268 76 37 = (351120, 53528700, 17341851, 9766232180) := groupStats_268_76_37
private theorem hst_g12_6_16_19 : statsWU 251 72 32 = (292248, 41781542, 13592260, 7143200482) := groupStats_251_72_32
private def ivs_g12_6_16 : List AQInterval := [⟨1, 230, 2, 2073724, 3214986, 5088201101, 4741808031, 0⟩, ⟨19, 235, 2, 3214987, 4016127, 9323887579, 8849642160, 0⟩, ⟨3, 163, 1, 4016128, 4830728, 9184849072, 9085003662, 0⟩, ⟨5, 233, 1, 4830729, 6000000, 230734883049, 230438569535, 0⟩]
private def mask_g12_6_16 (i : Nat) : Bool := (i == 1) || ((i == 3) || ((i == 5) || ((i == 19))))
private def pSt_g12_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (221712, 31345712, 8815408, 5372854528)
  | 3 => (77250, 7568500, 2146640, 898462250)
  | 5 => (351120, 53528700, 17341851, 9766232180)
  | 19 => (292248, 41781542, 13592260, 7143200482)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_16 : checkProfileCanon false 16 12 6 ivs_g12_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_16) (mask := mask_g12_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_19.symm)
    (by intro i hi; unfold mask_g12_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_16_5.symm | inr hi => subst hi; exact hst_g12_6_16_19.symm)
    (by decide +kernel)

private theorem hst_g12_6_17_3 : statsWU 174 43 19 = (76750, 7481000, 2132470, 883149750) := groupStats_174_43_19
private theorem hst_g12_6_17_4 : statsWU 242 62 30 = (216876, 29516278, 8750184, 4847817634) := groupStats_242_62_30
private theorem hst_g12_6_17_5 : statsWU 267 76 37 = (349600, 53121340, 17265110, 9657059700) := groupStats_267_76_37
private theorem hst_g12_6_17_19 : statsWU 250 72 32 = (290895, 41441939, 13527888, 7057960129) := groupStats_250_72_32
private theorem hst_g12_6_17_36 : statsWU 288 88 41 = (493920, 81649176, 28151207, 16051333032) := groupStats_288_88_41
private def ivs_g12_6_17 : List AQInterval := [⟨4, 224, 2, 2204795, 3294381, 3275183854, 2968967898, 0⟩, ⟨19, 236, 2, 3294382, 4089491, 5711808889, 5218811698, 0⟩, ⟨3, 163, 1, 4089492, 4893468, 6746450620, 6665870965, 0⟩, ⟨36, 282, 2, 4893469, 5908281, 0, 0, 0⟩, ⟨5, 222, 1, 5908282, 6000000, 0, 0, 0⟩]
private def mask_g12_6_17 (i : Nat) : Bool := (i == 3) || ((i == 4) || ((i == 5) || ((i == 19) || ((i == 36)))))
private def pSt_g12_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76750, 7481000, 2132470, 883149750)
  | 4 => (216876, 29516278, 8750184, 4847817634)
  | 5 => (349600, 53121340, 17265110, 9657059700)
  | 19 => (290895, 41441939, 13527888, 7057960129)
  | 36 => (493920, 81649176, 28151207, 16051333032)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_17 : checkProfileCanon false 17 12 6 ivs_g12_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_17) (mask := mask_g12_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_19.symm | inr hi => subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_17_19.symm | inr hi => subst hi; exact hst_g12_6_17_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_18_3 : statsWU 173 43 19 = (76250, 7394000, 2118300, 868011750) := groupStats_173_43_19
private theorem hst_g12_6_18_5 : statsWU 266 76 37 = (348080, 52715500, 17188369, 9548700420) := groupStats_266_76_37
private theorem hst_g12_6_18_6 : statsWU 251 65 32 = (246279, 34805188, 10421323, 5930583076) := groupStats_251_65_32
private theorem hst_g12_6_18_19 : statsWU 249 72 32 = (289542, 41103689, 13463516, 6973397629) := groupStats_249_72_32
private theorem hst_g12_6_18_36 : statsWU 287 88 41 = (491904, 81068568, 28033516, 15884117928) := groupStats_287_88_41
private def ivs_g12_6_18 : List AQInterval := [⟨6, 231, 2, 2335866, 3392676, 18122172298, 17693655148, 0⟩, ⟨19, 237, 2, 3392677, 4166436, 0, 0, 0⟩, ⟨3, 164, 1, 4166437, 4959642, 7380422588, 7295647158, 0⟩, ⟨36, 283, 2, 4959643, 5925123, 5738370298, 5070353289, 0⟩, ⟨5, 224, 1, 5925124, 6000000, 0, 0, 0⟩]
private def mask_g12_6_18 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19) || ((i == 36)))))
private def pSt_g12_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76250, 7394000, 2118300, 868011750)
  | 5 => (348080, 52715500, 17188369, 9548700420)
  | 6 => (246279, 34805188, 10421323, 5930583076)
  | 19 => (289542, 41103689, 13463516, 6973397629)
  | 36 => (491904, 81068568, 28033516, 15884117928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_18 : checkProfileCanon false 18 12 6 ivs_g12_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_18) (mask := mask_g12_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_19.symm | inr hi => subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_18_19.symm | inr hi => subst hi; exact hst_g12_6_18_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_19_5 : statsWU 265 76 37 = (346560, 52311180, 17111628, 9441151300) := groupStats_265_76_37
private theorem hst_g12_6_19_6 : statsWU 250 65 32 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_32
private theorem hst_g12_6_19_19 : statsWU 248 72 32 = (288189, 40766792, 13399144, 6889510276) := groupStats_248_72_32
private theorem hst_g12_6_19_36 : statsWU 286 88 41 = (489888, 80489976, 27915825, 15718062024) := groupStats_286_88_41
private theorem hst_g12_6_19_51 : statsWU 281 81 37 = (412965, 66137100, 21663819, 12658538910) := groupStats_281_81_37
private def ivs_g12_6_19 : List AQInterval := [⟨6, 233, 2, 2466937, 3506980, 13839622051, 13391031245, 0⟩, ⟨19, 239, 2, 3506981, 4253710, 3613839331, 3200920825, 0⟩, ⟨51, 271, 2, 4253711, 5036604, 30554871001, 29684216505, 0⟩, ⟨36, 284, 2, 5036605, 5999846, 293596874, 0, 0⟩, ⟨5, 226, 1, 5999847, 6000000, 0, 0, 0⟩]
private def mask_g12_6_19 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 19) || ((i == 36) || ((i == 51)))))
private def pSt_g12_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346560, 52311180, 17111628, 9441151300)
  | 6 => (245157, 34523566, 10372890, 5859895954)
  | 19 => (288189, 40766792, 13399144, 6889510276)
  | 36 => (489888, 80489976, 27915825, 15718062024)
  | 51 => (412965, 66137100, 21663819, 12658538910)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_19 : checkProfileCanon false 19 12 6 ivs_g12_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_19) (mask := mask_g12_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_19_36.symm | inr hi => subst hi; exact hst_g12_6_19_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_20_6 : statsWU 249 65 32 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_32
private theorem hst_g12_6_20_19 : statsWU 247 72 32 = (286836, 40431248, 13334772, 6806295364) := groupStats_247_72_32
private theorem hst_g12_6_20_36 : statsWU 285 88 41 = (487872, 79913400, 27798134, 15553161288) := groupStats_285_88_41
private theorem hst_g12_6_20_51 : statsWU 280 81 37 = (411255, 65656590, 21572068, 12523515600) := groupStats_280_81_37
private def ivs_g12_6_20 : List AQInterval := [⟨6, 234, 2, 2598008, 3616270, 5101940005, 4709027301, 0⟩, ⟨19, 240, 2, 3616271, 4315675, 0, 0, 0⟩, ⟨51, 271, 2, 4315676, 5100270, 13260116045, 12592238617, 0⟩, ⟨36, 285, 2, 5100271, 6000000, 0, 0, 0⟩]
private def mask_g12_6_20 (i : Nat) : Bool := (i == 6) || ((i == 19) || ((i == 36) || ((i == 51))))
private def pSt_g12_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (244035, 34243066, 10324457, 5789770954)
  | 19 => (286836, 40431248, 13334772, 6806295364)
  | 36 => (487872, 79913400, 27798134, 15553161288)
  | 51 => (411255, 65656590, 21572068, 12523515600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_20 : checkProfileCanon false 20 12 6 ivs_g12_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_20) (mask := mask_g12_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_20_36.symm | inr hi => subst hi; exact hst_g12_6_20_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_21_5 : statsWU 263 76 37 = (343520, 51507100, 16958146, 9228471380) := groupStats_263_76_37
private theorem hst_g12_6_21_14 : statsWU 253 67 30 = (259749, 37091097, 11268252, 6374811201) := groupStats_253_67_30
private theorem hst_g12_6_21_36 : statsWU 284 88 41 = (485856, 79338840, 27680443, 15389411688) := groupStats_284_88_41
private theorem hst_g12_6_21_51 : statsWU 279 81 37 = (409545, 65177790, 21480317, 12389451600) := groupStats_279_81_37
private def ivs_g12_6_21 : List AQInterval := [⟨14, 239, 2, 2729079, 3726870, 11096228581, 10679807317, 0⟩, ⟨5, 253, 2, 3726871, 4412881, 26034493821, 25283614287, 0⟩, ⟨51, 273, 2, 4412882, 5201986, 18722860263, 17879802660, 0⟩, ⟨36, 285, 2, 5201987, 6000000, 0, 0, 0⟩]
private def mask_g12_6_21 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343520, 51507100, 16958146, 9228471380)
  | 14 => (259749, 37091097, 11268252, 6374811201)
  | 36 => (485856, 79338840, 27680443, 15389411688)
  | 51 => (409545, 65177790, 21480317, 12389451600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_21 : checkProfileCanon false 21 12 6 ivs_g12_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_21) (mask := mask_g12_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_21_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_21_36.symm | inr hi => subst hi; exact hst_g12_6_21_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_22_5 : statsWU 262 76 37 = (342000, 51107340, 16881405, 9123334500) := groupStats_262_76_37
private theorem hst_g12_6_22_14 : statsWU 252 67 30 = (258571, 36793063, 11216079, 6299408599) := groupStats_252_67_30
private theorem hst_g12_6_22_36 : statsWU 283 88 41 = (483840, 78766296, 27562752, 15226809192) := groupStats_283_88_41
private theorem hst_g12_6_22_51 : statsWU 278 81 37 = (407835, 64700700, 21388566, 12256343490) := groupStats_278_81_37
private def ivs_g12_6_22 : List AQInterval := [⟨14, 240, 2, 2860150, 3831205, 2204229987, 1831974447, 0⟩, ⟨5, 254, 2, 3831206, 4529496, 13516792456, 12932298559, 0⟩, ⟨51, 274, 2, 4529497, 5327021, 1799249302, 1231371960, 0⟩, ⟨36, 285, 2, 5327022, 6000000, 0, 0, 0⟩]
private def mask_g12_6_22 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342000, 51107340, 16881405, 9123334500)
  | 14 => (258571, 36793063, 11216079, 6299408599)
  | 36 => (483840, 78766296, 27562752, 15226809192)
  | 51 => (407835, 64700700, 21388566, 12256343490)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_22 : checkProfileCanon false 22 12 6 ivs_g12_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_22) (mask := mask_g12_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_22_36.symm | inr hi => subst hi; exact hst_g12_6_22_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_23_5 : statsWU 261 76 37 = (340480, 50709100, 16804664, 9018995620) := groupStats_261_76_37
private theorem hst_g12_6_23_14 : statsWU 251 67 30 = (257393, 36496207, 11163906, 6224600887) := groupStats_251_67_30
private theorem hst_g12_6_23_36 : statsWU 282 88 41 = (481824, 78195768, 27445061, 15065349768) := groupStats_282_88_41
private theorem hst_g12_6_23_51 : statsWU 277 81 37 = (406125, 64225320, 21296815, 12124187850) := groupStats_277_81_37
private def ivs_g12_6_23 : List AQInterval := [⟨14, 242, 2, 2991221, 3911125, 0, 0, 0⟩, ⟨5, 255, 2, 3911126, 4608988, 8583315034, 8097030965, 0⟩, ⟨51, 275, 2, 4608989, 5385693, 0, 0, 0⟩, ⟨36, 285, 2, 5385694, 6000000, 0, 0, 0⟩]
private def mask_g12_6_23 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340480, 50709100, 16804664, 9018995620)
  | 14 => (257393, 36496207, 11163906, 6224600887)
  | 36 => (481824, 78195768, 27445061, 15065349768)
  | 51 => (406125, 64225320, 21296815, 12124187850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_23 : checkProfileCanon false 23 12 6 ivs_g12_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_23) (mask := mask_g12_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_23_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_23_36.symm | inr hi => subst hi; exact hst_g12_6_23_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_24_5 : statsWU 260 76 37 = (338960, 50312380, 16727923, 8915451700) := groupStats_260_76_37
private theorem hst_g12_6_24_14 : statsWU 250 67 30 = (256215, 36200529, 11111733, 6150385709) := groupStats_250_67_30
private theorem hst_g12_6_24_36 : statsWU 281 88 41 = (479808, 77627256, 27327370, 14905029384) := groupStats_281_88_41
private theorem hst_g12_6_24_51 : statsWU 276 81 37 = (404415, 63751650, 21205064, 11992981260) := groupStats_276_81_37
private def ivs_g12_6_24 : List AQInterval := [⟨14, 244, 2, 3122292, 3940722, 0, 0, 0⟩, ⟨5, 255, 2, 3940723, 4620007, 3685180080, 3199297097, 0⟩, ⟨51, 275, 2, 4620008, 5379321, 0, 0, 0⟩, ⟨36, 285, 2, 5379322, 6000000, 0, 0, 0⟩]
private def mask_g12_6_24 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36) || ((i == 51))))
private def pSt_g12_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338960, 50312380, 16727923, 8915451700)
  | 14 => (256215, 36200529, 11111733, 6150385709)
  | 36 => (479808, 77627256, 27327370, 14905029384)
  | 51 => (404415, 63751650, 21205064, 11992981260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_24 : checkProfileCanon false 24 12 6 ivs_g12_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_24) (mask := mask_g12_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_24_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_24_36.symm | inr hi => subst hi; exact hst_g12_6_24_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_25_5 : statsWU 259 76 37 = (337440, 49917180, 16651182, 8812699700) := groupStats_259_76_37
private theorem hst_g12_6_25_19 : statsWU 242 72 32 = (280071, 38773823, 13012912, 6400212709) := groupStats_242_72_32
private theorem hst_g12_6_25_36 : statsWU 280 88 41 = (477792, 77060760, 27209679, 14745844008) := groupStats_280_88_41
private def ivs_g12_6_25 : List AQInterval := [⟨19, 239, 2, 3253363, 4078468, 14959615761, 14477585109, 0⟩, ⟨5, 257, 2, 4078469, 4755999, 0, 0, 0⟩, ⟨36, 280, 2, 4756000, 5554820, 40636752225, 39666013891, 0⟩, ⟨36, 285, 2, 5554821, 6000000, 0, 0, 0⟩]
private def mask_g12_6_25 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36)))
private def pSt_g12_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337440, 49917180, 16651182, 8812699700)
  | 19 => (280071, 38773823, 13012912, 6400212709)
  | 36 => (477792, 77060760, 27209679, 14745844008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_25 : checkProfileCanon false 25 12 6 ivs_g12_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_25) (mask := mask_g12_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_19.symm | inr hi => subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_25_19.symm | inr hi => subst hi; exact hst_g12_6_25_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_26_5 : statsWU 258 76 37 = (335920, 49523500, 16574441, 8710736580) := groupStats_258_76_37
private theorem hst_g12_6_26_36 : statsWU 279 88 41 = (475776, 76496280, 27091988, 14587789608) := groupStats_279_88_41
private theorem hst_g12_6_26_51 : statsWU 274 81 37 = (400995, 62809440, 21021562, 11733401550) := groupStats_274_81_37
private def ivs_g12_6_26 : List AQInterval := [⟨5, 248, 2, 3384434, 3863534, 53425265346, 52382106493, 0⟩, ⟨5, 254, 2, 3863535, 4505565, 11698023729, 11100585511, 0⟩, ⟨51, 273, 2, 4505566, 5238756, 757553970, 191646417, 0⟩, ⟨36, 285, 2, 5238757, 6000000, 0, 0, 0⟩]
private def mask_g12_6_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335920, 49523500, 16574441, 8710736580)
  | 36 => (475776, 76496280, 27091988, 14587789608)
  | 51 => (400995, 62809440, 21021562, 11733401550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_26 : checkProfileCanon false 26 12 6 ivs_g12_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_26) (mask := mask_g12_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_26_36.symm | inr hi => subst hi; exact hst_g12_6_26_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_27_5 : statsWU 257 76 37 = (334400, 49131340, 16497700, 8609559300) := groupStats_257_76_37
private theorem hst_g12_6_27_36 : statsWU 278 88 41 = (473760, 75933816, 26974297, 14430862152) := groupStats_278_88_41
private def ivs_g12_6_27 : List AQInterval := [⟨5, 252, 2, 3515505, 4166795, 46179281360, 45350925899, 0⟩, ⟨5, 258, 2, 4166796, 4796574, 0, 0, 0⟩, ⟨36, 280, 2, 4796575, 5584623, 29223502390, 28460048283, 0⟩, ⟨36, 285, 2, 5584624, 6000000, 0, 0, 0⟩]
private def mask_g12_6_27 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 49131340, 16497700, 8609559300)
  | 36 => (473760, 75933816, 26974297, 14430862152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_27 : checkProfileCanon false 27 12 6 ivs_g12_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_27) (mask := mask_g12_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_27_5.symm | inr hi => subst hi; exact hst_g12_6_27_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_28_5 : statsWU 256 76 37 = (332880, 48740700, 16420959, 8509164820) := groupStats_256_76_37
private theorem hst_g12_6_28_36 : statsWU 277 88 41 = (471744, 75373368, 26856606, 14275057608) := groupStats_277_88_41
private theorem hst_g12_6_28_51 : statsWU 272 81 37 = (397575, 61874070, 20838060, 11477577000) := groupStats_272_81_37
private def ivs_g12_6_28 : List AQInterval := [⟨5, 254, 2, 3646576, 4365217, 33179878028, 32501493879, 0⟩, ⟨51, 271, 2, 4365218, 5036106, 15178342594, 14491817036, 0⟩, ⟨36, 284, 2, 5036107, 5881554, 19536893172, 18751661595, 0⟩, ⟨36, 285, 2, 5881555, 6000000, 0, 0, 0⟩]
private def mask_g12_6_28 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332880, 48740700, 16420959, 8509164820)
  | 36 => (471744, 75373368, 26856606, 14275057608)
  | 51 => (397575, 61874070, 20838060, 11477577000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_28 : checkProfileCanon false 28 12 6 ivs_g12_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_28) (mask := mask_g12_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_28_36.symm | inr hi => subst hi; exact hst_g12_6_28_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_29_5 : statsWU 255 76 37 = (331360, 48351580, 16344218, 8409550100) := groupStats_255_76_37
private theorem hst_g12_6_29_36 : statsWU 276 88 41 = (469728, 74814936, 26738915, 14120371944) := groupStats_276_88_41
private theorem hst_g12_6_29_51 : statsWU 271 81 37 = (395865, 61408950, 20746309, 11351064360) := groupStats_271_81_37
private def ivs_g12_6_29 : List AQInterval := [⟨5, 256, 2, 3777647, 4538813, 22449377830, 21879874161, 0⟩, ⟨51, 274, 2, 4538814, 5225037, 14595805797, 13910737585, 0⟩, ⟨36, 285, 2, 5225038, 6000000, 0, 0, 0⟩]
private def mask_g12_6_29 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331360, 48351580, 16344218, 8409550100)
  | 36 => (469728, 74814936, 26738915, 14120371944)
  | 51 => (395865, 61408950, 20746309, 11351064360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_29 : checkProfileCanon false 29 12 6 ivs_g12_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_29) (mask := mask_g12_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_29_36.symm | inr hi => subst hi; exact hst_g12_6_29_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_30_5 : statsWU 254 76 37 = (329840, 47963980, 16267477, 8310712100) := groupStats_254_76_37
private theorem hst_g12_6_30_36 : statsWU 275 88 41 = (467712, 74258520, 26621224, 13966801128) := groupStats_275_88_41
private theorem hst_g12_6_30_51 : statsWU 270 81 37 = (394155, 60945540, 20654558, 11225480250) := groupStats_270_81_37
private def ivs_g12_6_30 : List AQInterval := [⟨5, 258, 2, 3908718, 4691262, 13467758274, 12910983422, 0⟩, ⟨51, 276, 2, 4691263, 5376130, 5510087181, 4935409049, 0⟩, ⟨36, 285, 2, 5376131, 6000000, 0, 0, 0⟩]
private def mask_g12_6_30 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g12_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329840, 47963980, 16267477, 8310712100)
  | 36 => (467712, 74258520, 26621224, 13966801128)
  | 51 => (394155, 60945540, 20654558, 11225480250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_30 : checkProfileCanon false 30 12 6 ivs_g12_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_30) (mask := mask_g12_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_6_30_36.symm | inr hi => subst hi; exact hst_g12_6_30_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_31_5 : statsWU 253 76 37 = (328320, 47577900, 16190736, 8212647780) := groupStats_253_76_37
private theorem hst_g12_6_31_36 : statsWU 274 88 41 = (465696, 73704120, 26503533, 13814341128) := groupStats_274_88_41
private def ivs_g12_6_31 : List AQInterval := [⟨5, 260, 2, 4039789, 4814540, 6727914328, 6137652623, 0⟩, ⟨36, 280, 2, 4814541, 5548354, 32173903442, 31404673660, 0⟩, ⟨36, 286, 2, 5548355, 6000000, 0, 0, 0⟩]
private def mask_g12_6_31 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328320, 47577900, 16190736, 8212647780)
  | 36 => (465696, 73704120, 26503533, 13814341128)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_31 : checkProfileCanon false 31 12 6 ivs_g12_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_31) (mask := mask_g12_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_31_5.symm | inr hi => subst hi; exact hst_g12_6_31_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_32_5 : statsWU 252 76 37 = (326800, 47193340, 16113995, 8115354100) := groupStats_252_76_37
private theorem hst_g12_6_32_36 : statsWU 273 88 41 = (463680, 73151736, 26385842, 13662987912) := groupStats_273_88_41
private def ivs_g12_6_32 : List AQInterval := [⟨5, 262, 2, 4170860, 4913719, 1272743176, 791706763, 0⟩, ⟨36, 281, 2, 4913720, 5668307, 15898775749, 15234031259, 0⟩, ⟨36, 286, 2, 5668308, 6000000, 0, 0, 0⟩]
private def mask_g12_6_32 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g12_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326800, 47193340, 16113995, 8115354100)
  | 36 => (463680, 73151736, 26385842, 13662987912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_32 : checkProfileCanon false 32 12 6 ivs_g12_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_32) (mask := mask_g12_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_5.symm | inr hi => subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_32_5.symm | inr hi => subst hi; exact hst_g12_6_32_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_33_36 : statsWU 272 88 41 = (461664, 72601368, 26268151, 13512737448) := groupStats_272_88_41
private theorem hst_g12_6_33_51 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) := groupStats_267_81_37
private def ivs_g12_6_33 : List AQInterval := [⟨51, 273, 2, 4301931, 5051425, 30672061314, 29914904254, 0⟩, ⟨36, 283, 2, 5051426, 5839373, 4507833945, 3721062866, 0⟩, ⟨36, 286, 2, 5839374, 6000000, 0, 0, 0⟩]
private def mask_g12_6_33 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (461664, 72601368, 26268151, 13512737448)
  | 51 => (389025, 59565570, 20379305, 10854264900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_33 : checkProfileCanon false 33 12 6 ivs_g12_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_33) (mask := mask_g12_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_33_36.symm | inr hi => subst hi; exact hst_g12_6_33_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_34_36 : statsWU 271 88 41 = (459648, 72053016, 26150460, 13363585704) := groupStats_271_88_41
private theorem hst_g12_6_34_51 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) := groupStats_266_81_37
private def ivs_g12_6_34 : List AQInterval := [⟨51, 275, 2, 4433002, 5209346, 20291923889, 19425271315, 0⟩, ⟨36, 286, 2, 5209347, 6000000, 8385862105, 7712651748, 0⟩]
private def mask_g12_6_34 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g12_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (459648, 72053016, 26150460, 13363585704)
  | 51 => (387315, 59109000, 20287554, 10732360710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_34 : checkProfileCanon false 34 12 6 ivs_g12_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_34) (mask := mask_g12_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_6_36.symm | inr hi => subst hi; exact hpT_g12_6_51.symm)
    (by intro i hi; unfold mask_g12_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_6_34_36.symm | inr hi => subst hi; exact hst_g12_6_34_51.symm)
    (by decide +kernel)

private theorem hst_g12_6_35_36 : statsWU 270 88 41 = (457632, 71506680, 26032769, 13215528648) := groupStats_270_88_41
private def ivs_g12_6_35 : List AQInterval := [⟨36, 277, 2, 4564073, 5059241, 80247988703, 77896059413, 0⟩, ⟨36, 284, 2, 5059242, 5833135, 20166577732, 19371399604, 0⟩, ⟨36, 286, 2, 5833136, 6000000, 0, 0, 0⟩]
private def mask_g12_6_35 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (457632, 71506680, 26032769, 13215528648)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_35 : checkProfileCanon false 35 12 6 ivs_g12_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_35) (mask := mask_g12_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_35_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_36_36 : statsWU 269 88 41 = (455616, 70962360, 25915078, 13068562248) := groupStats_269_88_41
private def ivs_g12_6_36 : List AQInterval := [⟨36, 280, 2, 4695144, 5417519, 52837240899, 51330937110, 0⟩, ⟨36, 286, 2, 5417520, 6000000, 0, 0, 0⟩]
private def mask_g12_6_36 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (455616, 70962360, 25915078, 13068562248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_36 : checkProfileCanon false 36 12 6 ivs_g12_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_36) (mask := mask_g12_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_36_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_37_36 : statsWU 268 88 41 = (453600, 70420056, 25797387, 12922682472) := groupStats_268_88_41
private def ivs_g12_6_37 : List AQInterval := [⟨36, 283, 2, 4826215, 5655095, 41285449025, 39999713159, 0⟩, ⟨36, 286, 2, 5655096, 6000000, 0, 0, 0⟩]
private def mask_g12_6_37 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (453600, 70420056, 25797387, 12922682472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_37 : checkProfileCanon false 37 12 6 ivs_g12_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_37) (mask := mask_g12_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_37_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_38_36 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) := groupStats_267_88_41
private def ivs_g12_6_38 : List AQInterval := [⟨36, 285, 2, 4957286, 5850228, 24482205430, 23720685532, 0⟩, ⟨36, 286, 2, 5850229, 6000000, 0, 0, 0⟩]
private def mask_g12_6_38 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451584, 69879768, 25679696, 12777885288)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_38 : checkProfileCanon false 38 12 6 ivs_g12_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_38) (mask := mask_g12_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_38_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_39_36 : statsWU 266 88 41 = (449568, 69341496, 25562005, 12634166664) := groupStats_266_88_41
private def ivs_g12_6_39 : List AQInterval := [⟨36, 287, 2, 5088357, 6000000, 10797341190, 9990661870, 0⟩]
private def mask_g12_6_39 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449568, 69341496, 25562005, 12634166664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_39 : checkProfileCanon false 39 12 6 ivs_g12_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_39) (mask := mask_g12_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_39_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_40_36 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) := groupStats_265_88_41
private def ivs_g12_6_40 : List AQInterval := [⟨36, 287, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_6_40 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447552, 68805240, 25444314, 12491522568)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_40 : checkProfileCanon false 40 12 6 ivs_g12_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_40) (mask := mask_g12_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_40_36.symm)
    (by decide +kernel)

private theorem hst_g12_6_41_36 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) := groupStats_264_88_41
private def ivs_g12_6_41 : List AQInterval := [⟨36, 287, 2, 5350499, 6000000, 0, 0, 0⟩]
private def mask_g12_6_41 (i : Nat) : Bool := (i == 36)
private def pSt_g12_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445536, 68271000, 25326623, 12349948968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_6_41 : checkProfileCanon false 41 12 6 ivs_g12_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_6) (ySt := yStLit) (pSt := pSt_g12_6_41) (mask := mask_g12_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_6_36.symm)
    (by intro i hi; unfold mask_g12_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_6_41_36.symm)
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
