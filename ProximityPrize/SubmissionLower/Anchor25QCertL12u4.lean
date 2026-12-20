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
private def pTbl_g12_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_4_0, pT_g12_4_0)
  | 2 => (pB_g12_4_2, pT_g12_4_2)
  | 11 => (pB_g12_4_11, pT_g12_4_11)
  | 12 => (pB_g12_4_12, pT_g12_4_12)
  | 14 => (pB_g12_4_14, pT_g12_4_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_4_8_0 : statsWU 297 88 43 = (514096, 87311818, 29385928, 17679093014) := groupStats_297_88_43
private theorem hst_g12_4_8_2 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) := groupStats_292_81_39
private theorem hst_g12_4_8_11 : statsWU 276 76 39 = (363519, 56879823, 17973943, 10676280771) := groupStats_276_76_39
private def ivs_g12_4_8 : List AQInterval := [⟨2, 254, 3, 1025156, 2283675, 37732911711, 36863816074, 0⟩, ⟨0, 268, 3, 2283676, 2978589, 0, 0, 0⟩, ⟨11, 245, 2, 2978590, 4205195, 46127247843, 45669436096, 0⟩, ⟨11, 209, 1, 4205196, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_9 : List AQInterval := [⟨2, 256, 3, 1156227, 2407874, 15102797767, 14339060949, 0⟩, ⟨0, 270, 3, 2407875, 3040930, 0, 0, 0⟩, ⟨11, 245, 2, 3040931, 4206683, 39428689304, 38987636168, 0⟩, ⟨11, 212, 1, 4206684, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_10 : List AQInterval := [⟨2, 259, 3, 1287298, 2508776, 4834390567, 4159676564, 0⟩, ⟨0, 271, 3, 2508777, 3062219, 0, 0, 0⟩, ⟨11, 245, 2, 3062220, 4170405, 41009512503, 40525487518, 0⟩, ⟨11, 215, 1, 4170406, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_11 : List AQInterval := [⟨2, 262, 3, 1418369, 2556574, 0, 0, 0⟩, ⟨0, 272, 3, 2556575, 3077656, 0, 0, 0⟩, ⟨11, 245, 2, 3077657, 4142919, 42195970674, 41667498826, 0⟩, ⟨11, 220, 1, 4142920, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_12 : List AQInterval := [⟨2, 262, 3, 1549440, 2533373, 0, 0, 0⟩, ⟨0, 272, 3, 2533374, 3062737, 0, 0, 0⟩, ⟨11, 245, 2, 3062738, 4078648, 50446624362, 49785703822, 0⟩, ⟨11, 224, 1, 4078649, 6000000, 196154795858, 195933855444, 0⟩]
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
private def ivs_g12_4_13 : List AQInterval := [⟨0, 265, 3, 1680511, 2687518, 47015125438, 46107560243, 0⟩, ⟨0, 274, 3, 2687519, 3086178, 0, 0, 0⟩, ⟨11, 245, 2, 3086179, 4083665, 47444044414, 46764164895, 0⟩, ⟨0, 272, 2, 4083666, 5493482, 68602579854, 68046062680, 0⟩, ⟨0, 275, 2, 5493483, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_14 : List AQInterval := [⟨0, 268, 3, 1811582, 2833957, 26161689219, 25224919103, 0⟩, ⟨11, 240, 2, 2833958, 3504468, 71809176932, 70792044108, 0⟩, ⟨11, 251, 2, 3504469, 4668859, 17538132135, 17038323498, 0⟩, ⟨11, 223, 1, 4668860, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_15 : List AQInterval := [⟨0, 270, 3, 1942653, 2955879, 0, 0, 0⟩, ⟨11, 242, 2, 2955880, 3738187, 59666132258, 58858752107, 0⟩, ⟨11, 254, 2, 3738188, 4933677, 2884584961, 2489665394, 0⟩, ⟨11, 222, 1, 4933678, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_16 : List AQInterval := [⟨0, 273, 3, 2073724, 3003875, 0, 0, 0⟩, ⟨11, 243, 2, 3003876, 3777188, 62930560102, 62028518697, 0⟩, ⟨11, 255, 2, 3777189, 4951790, 9334587372, 8937186692, 0⟩, ⟨11, 226, 1, 4951791, 6000000, 74685398235, 74580210873, 0⟩]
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
private def ivs_g12_4_17 : List AQInterval := [⟨0, 273, 3, 2204795, 2971923, 0, 0, 0⟩, ⟨11, 241, 2, 2971924, 3625781, 57169492334, 56341407607, 0⟩, ⟨11, 252, 2, 3625782, 4734485, 10373483547, 9932359504, 0⟩, ⟨0, 279, 2, 4734486, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_18 : List AQInterval := [⟨0, 272, 3, 2335866, 2930447, 0, 0, 0⟩, ⟨11, 239, 2, 2930448, 3320755, 68364037338, 66836570904, 0⟩, ⟨11, 247, 2, 3320756, 4259886, 29397357785, 28852086334, 0⟩, ⟨2, 271, 2, 4259887, 5456820, 20976634970, 20467418166, 0⟩, ⟨2, 279, 2, 5456821, 6000000, 0, 0, 0⟩]
private def mask_g12_4_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493856, 81391618, 28202108, 15947267534)
  | 2 => (417100, 67010340, 21946880, 12869461400)
  | 11 => (348309, 52750308, 17205773, 9554991966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_18 : checkProfileCanon false 18 12 4 ivs_g12_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_18) (mask := mask_g12_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_4_2.symm | inr hi => subst hi; exact hpT_g12_4_11.symm)
    (by intro i hi; unfold mask_g12_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_4_18_2.symm | inr hi => subst hi; exact hst_g12_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g12_4_19_11 : statsWU 265 76 39 = (346788, 52345722, 17128956, 9447372090) := groupStats_265_76_39
private theorem hst_g12_4_19_12 : statsWU 250 65 34 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_34
private def ivs_g12_4_19 : List AQInterval := [⟨12, 234, 2, 2466937, 3833569, 15792672788, 15427143752, 0⟩, ⟨11, 255, 2, 3833570, 4937124, 4899053603, 4501534644, 0⟩, ⟨12, 218, 1, 4937125, 6000000, 159676125145, 159507547809, 0⟩]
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
private def ivs_g12_4_20 : List AQInterval := [⟨12, 235, 2, 2598008, 3944757, 3862364587, 3576175695, 0⟩, ⟨11, 256, 2, 3944758, 5014943, 0, 0, 0⟩, ⟨12, 221, 1, 5014944, 6000000, 172125806977, 171836371181, 0⟩]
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
private def ivs_g12_4_21 : List AQInterval := [⟨12, 237, 2, 2729079, 4024166, 0, 0, 0⟩, ⟨11, 257, 2, 4024167, 5062879, 0, 0, 0⟩, ⟨0, 280, 2, 5062880, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_22 : List AQInterval := [⟨14, 241, 2, 2860150, 4134367, 22840925719, 22441330636, 0⟩, ⟨2, 269, 2, 4134368, 5175774, 52351082771, 51652175758, 0⟩, ⟨2, 280, 2, 5175775, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_23 : List AQInterval := [⟨14, 242, 2, 2991221, 4255559, 9298375300, 8952206093, 0⟩, ⟨2, 270, 2, 4255560, 5311546, 26346190289, 25838321199, 0⟩, ⟨2, 280, 2, 5311547, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_24 : List AQInterval := [⟨14, 244, 2, 3122292, 4354513, 3907466613, 3604586609, 0⟩, ⟨2, 272, 2, 4354514, 5419306, 32398539359, 31875968788, 0⟩, ⟨2, 280, 2, 5419307, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_25 : List AQInterval := [⟨11, 248, 2, 3253363, 4028890, 53568242204, 52418285570, 0⟩, ⟨11, 257, 2, 4028891, 5005061, 0, 0, 0⟩, ⟨0, 280, 2, 5005062, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_26 : List AQInterval := [⟨11, 251, 2, 3384434, 4295948, 43362130342, 42504233575, 0⟩, ⟨2, 270, 2, 4295949, 5271798, 26072928047, 25561259956, 0⟩, ⟨2, 281, 2, 5271799, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_27 : List AQInterval := [⟨11, 253, 2, 3515505, 4506521, 31380378486, 30702988934, 0⟩, ⟨2, 273, 2, 4506522, 5525237, 6155576291, 5690734608, 0⟩, ⟨2, 281, 2, 5525238, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_28 : List AQInterval := [⟨11, 255, 2, 3646576, 4684592, 21936421206, 21381538403, 0⟩, ⟨2, 276, 2, 4684593, 5722521, 2559604174, 2008701008, 0⟩, ⟨2, 281, 2, 5722522, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_29 : List AQInterval := [⟨11, 257, 2, 3777647, 4838723, 14217755983, 13687395985, 0⟩, ⟨0, 281, 2, 4838724, 5925048, 42841633271, 42118924826, 0⟩, ⟨0, 281, 2, 5925049, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_30 : List AQInterval := [⟨2, 264, 2, 3908718, 4408188, 113730059178, 108967589108, 0⟩, ⟨2, 272, 2, 4408189, 5337621, 32042430626, 31511715589, 0⟩, ⟨2, 282, 2, 5337622, 6000000, 0, 0, 0⟩]
private def mask_g12_4_30 (i : Nat) : Bool := (i == 2)
private def pSt_g12_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396460, 61303380, 20836400, 11291241000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_4_30 : checkProfileCanon false 30 12 4 ivs_g12_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_4) (ySt := yStLit) (pSt := pSt_g12_4_30) (mask := mask_g12_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_4_2.symm)
    (by intro i hi; unfold mask_g12_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_4_30_2.symm)
    (by decide +kernel)

private theorem hst_g12_4_31_2 : statsWU 269 81 39 = (394740, 60838980, 20743860, 11165853000) := groupStats_269_81_39
private def ivs_g12_4_31 : List AQInterval := [⟨2, 268, 2, 4039789, 4844547, 83178835607, 82299745127, 0⟩, ⟨2, 278, 2, 4844548, 5807131, 0, 0, 0⟩, ⟨2, 282, 2, 5807132, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_32 : List AQInterval := [⟨2, 271, 2, 4170860, 5090875, 68438485931, 67706320328, 0⟩, ⟨2, 281, 2, 5090876, 5952592, 0, 0, 0⟩, ⟨2, 282, 2, 5952593, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_33 : List AQInterval := [⟨2, 274, 2, 4301931, 5300365, 58228477305, 57605608290, 0⟩, ⟨2, 283, 2, 5300366, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_34 : List AQInterval := [⟨2, 276, 2, 4433002, 5475738, 41408775684, 40807374609, 0⟩, ⟨2, 283, 2, 5475739, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_35 : List AQInterval := [⟨2, 278, 2, 4564073, 5628559, 27533835944, 26868050834, 0⟩, ⟨2, 284, 2, 5628560, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_36 : List AQInterval := [⟨2, 279, 2, 4695144, 5765148, 5441545899, 4974906107, 0⟩, ⟨2, 284, 2, 5765149, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_37 : List AQInterval := [⟨2, 282, 2, 4826215, 5881294, 5811969056, 5345665056, 0⟩, ⟨2, 285, 2, 5881295, 6000000, 0, 0, 0⟩]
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
private def ivs_g12_4_38 : List AQInterval := [⟨0, 283, 2, 4957286, 6000000, 13672065486, 13130891254, 0⟩]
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
private def ivs_g12_4_41 : List AQInterval := [⟨0, 283, 2, 5350499, 6000000, 0, 0, 0⟩]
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
