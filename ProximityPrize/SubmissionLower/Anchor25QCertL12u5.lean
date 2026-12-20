import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g12_5_0 := baseRank_88_42
private abbrev pT_g12_5_0 := tailRank_88_42
private theorem hpT_g12_5_0 : buildWUTables 88 42 = (pB_g12_5_0, pT_g12_5_0) := rank_eq_88_42
private abbrev pB_g12_5_2 := baseRank_81_38
private abbrev pT_g12_5_2 := tailRank_81_38
private theorem hpT_g12_5_2 : buildWUTables 81 38 = (pB_g12_5_2, pT_g12_5_2) := rank_eq_81_38
private abbrev pB_g12_5_4 := baseRank_43_20
private abbrev pT_g12_5_4 := tailRank_43_20
private theorem hpT_g12_5_4 : buildWUTables 43 20 = (pB_g12_5_4, pT_g12_5_4) := rank_eq_43_20
private abbrev pB_g12_5_11 := baseRank_76_38
private abbrev pT_g12_5_11 := tailRank_76_38
private theorem hpT_g12_5_11 : buildWUTables 76 38 = (pB_g12_5_11, pT_g12_5_11) := rank_eq_76_38
private abbrev pB_g12_5_12 := baseRank_65_33
private abbrev pT_g12_5_12 := tailRank_65_33
private theorem hpT_g12_5_12 : buildWUTables 65 33 = (pB_g12_5_12, pT_g12_5_12) := rank_eq_65_33
private abbrev pB_g12_5_14 := baseRank_67_31
private abbrev pT_g12_5_14 := tailRank_67_31
private theorem hpT_g12_5_14 : buildWUTables 67 31 = (pB_g12_5_14, pT_g12_5_14) := rank_eq_67_31
private def pTbl_g12_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g12_5_0, pT_g12_5_0)
  | 2 => (pB_g12_5_2, pT_g12_5_2)
  | 4 => (pB_g12_5_4, pT_g12_5_4)
  | 11 => (pB_g12_5_11, pT_g12_5_11)
  | 12 => (pB_g12_5_12, pT_g12_5_12)
  | 14 => (pB_g12_5_14, pT_g12_5_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g12_5_7_0 : statsWU 298 88 42 = (515355, 87784156, 29437757, 17832317752) := groupStats_298_88_42
private theorem hst_g12_5_7_2 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) := groupStats_293_81_38
private theorem hst_g12_5_7_11 : statsWU 277 76 38 = (365040, 57301140, 18050760, 10792985580) := groupStats_277_76_38
private def ivs_g12_5_7 : List AQInterval := [⟨2, 252, 3, 894085, 2164057, 46652339667, 45820916718, 0⟩, ⟨0, 266, 3, 2164058, 2889944, 0, 0, 0⟩, ⟨11, 244, 2, 2889945, 4161362, 47521497591, 47117061138, 0⟩, ⟨11, 265, 2, 4161363, 6000000, 0, 0, 0⟩]
private def mask_g12_5_7 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515355, 87784156, 29437757, 17832317752)
  | 2 => (435006, 72290218, 22884212, 14405326364)
  | 11 => (365040, 57301140, 18050760, 10792985580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_7 : checkProfileCanon false 7 12 5 ivs_g12_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_7) (mask := mask_g12_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_7_2.symm | inr hi => subst hi; exact hst_g12_5_7_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_8_0 : statsWU 297 88 42 = (513334, 87181898, 29319636, 17652844868) := groupStats_297_88_42
private theorem hst_g12_5_8_2 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) := groupStats_292_81_38
private theorem hst_g12_5_8_11 : statsWU 276 76 38 = (363519, 56879823, 17973943, 10676280771) := groupStats_276_76_38
private def ivs_g12_5_8 : List AQInterval := [⟨2, 254, 3, 1025156, 2292336, 23357818506, 22605771129, 0⟩, ⟨0, 268, 3, 2292337, 2956198, 0, 0, 0⟩, ⟨11, 245, 2, 2956199, 4165218, 52609133903, 52153116168, 0⟩, ⟨11, 209, 1, 4165219, 6000000, 0, 0, 0⟩]
private def mask_g12_5_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513334, 87181898, 29319636, 17652844868)
  | 2 => (433290, 71787430, 22791990, 14258009480)
  | 11 => (363519, 56879823, 17973943, 10676280771)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_8 : checkProfileCanon false 8 12 5 ivs_g12_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_8) (mask := mask_g12_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_8_2.symm | inr hi => subst hi; exact hst_g12_5_8_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_9_0 : statsWU 296 88 42 = (511313, 86581661, 29201515, 17474574479) := groupStats_296_88_42
private theorem hst_g12_5_9_2 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) := groupStats_291_81_38
private theorem hst_g12_5_9_11 : statsWU 275 76 38 = (361998, 56460027, 17897126, 10560417075) := groupStats_275_76_38
private def ivs_g12_5_9 : List AQInterval := [⟨2, 256, 3, 1156227, 2410205, 1900642543, 1216868521, 0⟩, ⟨0, 270, 3, 2410206, 3014154, 0, 0, 0⟩, ⟨11, 245, 2, 3014155, 4173286, 45749514161, 45230928390, 0⟩, ⟨11, 212, 1, 4173287, 6000000, 0, 0, 0⟩]
private def mask_g12_5_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511313, 86581661, 29201515, 17474574479)
  | 2 => (431574, 71286358, 22699768, 14111696456)
  | 11 => (361998, 56460027, 17897126, 10560417075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_9 : checkProfileCanon false 9 12 5 ivs_g12_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_9) (mask := mask_g12_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_9_2.symm | inr hi => subst hi; exact hst_g12_5_9_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_10_0 : statsWU 295 88 42 = (509292, 85983445, 29083394, 17297502543) := groupStats_295_88_42
private theorem hst_g12_5_10_2 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) := groupStats_290_81_38
private theorem hst_g12_5_10_11 : statsWU 274 76 38 = (360477, 56041752, 17820309, 10445391450) := groupStats_274_76_38
private def ivs_g12_5_10 : List AQInterval := [⟨2, 260, 3, 1287298, 2478577, 3160503867, 2490322715, 0⟩, ⟨0, 271, 3, 2478578, 3032313, 0, 0, 0⟩, ⟨11, 245, 2, 3032314, 4124998, 48821738059, 48239323368, 0⟩, ⟨11, 216, 1, 4124999, 6000000, 0, 0, 0⟩]
private def mask_g12_5_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509292, 85983445, 29083394, 17297502543)
  | 2 => (429858, 70787002, 22607546, 13966383860)
  | 11 => (360477, 56041752, 17820309, 10445391450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_10 : checkProfileCanon false 10 12 5 ivs_g12_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_10) (mask := mask_g12_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_10_2.symm | inr hi => subst hi; exact hst_g12_5_10_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_11_0 : statsWU 294 88 42 = (507271, 85387250, 28965273, 17121625018) := groupStats_294_88_42
private theorem hst_g12_5_11_2 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) := groupStats_289_81_38
private theorem hst_g12_5_11_11 : statsWU 273 76 38 = (358956, 55624998, 17743492, 10331200854) := groupStats_273_76_38
private def ivs_g12_5_11 : List AQInterval := [⟨2, 261, 3, 1418369, 2475717, 0, 0, 0⟩, ⟨0, 271, 3, 2475718, 3017820, 0, 0, 0⟩, ⟨11, 244, 2, 3017821, 4042028, 46496285720, 45869250389, 0⟩, ⟨11, 222, 1, 4042029, 6000000, 108928757017, 108770633464, 0⟩]
private def mask_g12_5_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507271, 85387250, 28965273, 17121625018)
  | 2 => (428142, 70289362, 22515324, 13822068260)
  | 11 => (358956, 55624998, 17743492, 10331200854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_11 : checkProfileCanon false 11 12 5 ivs_g12_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_11) (mask := mask_g12_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_11_2.symm | inr hi => subst hi; exact hst_g12_5_11_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_12_0 : statsWU 293 88 42 = (505250, 84793076, 28847152, 16946937862) := groupStats_293_88_42
private theorem hst_g12_5_12_11 : statsWU 272 76 38 = (357435, 55209765, 17666675, 10217842245) := groupStats_272_76_38
private def ivs_g12_5_12 : List AQInterval := [⟨0, 263, 3, 1549440, 2544908, 67578697896, 66551039148, 0⟩, ⟨0, 272, 3, 2544909, 3028441, 0, 0, 0⟩, ⟨11, 244, 2, 3028442, 4021268, 47547316604, 46913522932, 0⟩, ⟨11, 225, 1, 4021269, 6000000, 205728723375, 205497648662, 0⟩]
private def mask_g12_5_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505250, 84793076, 28847152, 16946937862)
  | 11 => (357435, 55209765, 17666675, 10217842245)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_12 : checkProfileCanon false 12 12 5 ivs_g12_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_12) (mask := mask_g12_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_12_0.symm | inr hi => subst hi; exact hst_g12_5_12_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_13_0 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) := groupStats_292_88_42
private theorem hst_g12_5_13_2 : statsWU 287 81 38 = (424710, 69299230, 22330880, 13536414320) := groupStats_287_81_38
private theorem hst_g12_5_13_11 : statsWU 271 76 38 = (355914, 54796053, 17589858, 10105312581) := groupStats_271_76_38
private def ivs_g12_5_13 : List AQInterval := [⟨0, 266, 3, 1680511, 2700088, 44819992685, 43914916754, 0⟩, ⟨0, 273, 3, 2700089, 3030160, 0, 0, 0⟩, ⟨11, 244, 2, 3030161, 3985325, 51120324557, 50484727712, 0⟩, ⟨2, 268, 2, 3985326, 5292738, 27762681008, 27293669959, 0⟩, ⟨2, 277, 2, 5292739, 6000000, 0, 0, 0⟩]
private def mask_g12_5_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g12_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503229, 84200923, 28729031, 16773437033)
  | 2 => (424710, 69299230, 22330880, 13536414320)
  | 11 => (355914, 54796053, 17589858, 10105312581)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_13 : checkProfileCanon false 13 12 5 ivs_g12_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_13) (mask := mask_g12_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_13_2.symm | inr hi => subst hi; exact hst_g12_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_14_0 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) := groupStats_291_88_42
private theorem hst_g12_5_14_11 : statsWU 270 76 38 = (354393, 54383862, 17513041, 9993608820) := groupStats_270_76_38
private def ivs_g12_5_14 : List AQInterval := [⟨0, 268, 3, 1811582, 2838125, 15957361199, 15152307493, 0⟩, ⟨11, 240, 2, 2838126, 3513556, 70454732857, 69425407483, 0⟩, ⟨11, 251, 2, 3513557, 4678129, 15595696432, 15164280707, 0⟩, ⟨11, 223, 1, 4678130, 6000000, 0, 0, 0⟩]
private def mask_g12_5_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501208, 83610791, 28610910, 16601118489)
  | 11 => (354393, 54383862, 17513041, 9993608820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_14 : checkProfileCanon false 14 12 5 ivs_g12_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_14) (mask := mask_g12_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_14_0.symm | inr hi => subst hi; exact hst_g12_5_14_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_15_0 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) := groupStats_290_88_42
private theorem hst_g12_5_15_11 : statsWU 269 76 38 = (352872, 53973192, 17436224, 9882727920) := groupStats_269_76_38
private def ivs_g12_5_15 : List AQInterval := [⟨0, 271, 3, 1942653, 2948071, 170157217, 0, 0⟩, ⟨11, 242, 2, 2948072, 3723894, 61910537388, 61114302312, 0⟩, ⟨11, 254, 2, 3723895, 4917415, 6042166562, 5646795812, 0⟩, ⟨11, 223, 1, 4917416, 6000000, 0, 0, 0⟩]
private def mask_g12_5_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499187, 83022680, 28492789, 16429978188)
  | 11 => (352872, 53973192, 17436224, 9882727920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_15 : checkProfileCanon false 15 12 5 ivs_g12_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_15) (mask := mask_g12_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_15_0.symm | inr hi => subst hi; exact hst_g12_5_15_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_16_0 : statsWU 289 88 42 = (497166, 82436590, 28374668, 16260012088) := groupStats_289_88_42
private theorem hst_g12_5_16_11 : statsWU 268 76 38 = (351351, 53564043, 17359407, 9772666839) := groupStats_268_76_38
private def ivs_g12_5_16 : List AQInterval := [⟨0, 273, 3, 2073724, 2941878, 0, 0, 0⟩, ⟨11, 241, 2, 2941879, 3633560, 59576466350, 58793785018, 0⟩, ⟨11, 253, 2, 3633561, 4771678, 18161570186, 17717072902, 0⟩, ⟨11, 227, 1, 4771679, 6000000, 179516295074, 179305053122, 0⟩]
private def mask_g12_5_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497166, 82436590, 28374668, 16260012088)
  | 11 => (351351, 53564043, 17359407, 9772666839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_16 : checkProfileCanon false 16 12 5 ivs_g12_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_16) (mask := mask_g12_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_16_0.symm | inr hi => subst hi; exact hst_g12_5_16_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_17_0 : statsWU 288 88 42 = (495145, 81852521, 28256547, 16091216147) := groupStats_288_88_42
private theorem hst_g12_5_17_11 : statsWU 267 76 38 = (349830, 53156415, 17282590, 9663422535) := groupStats_267_76_38
private def ivs_g12_5_17 : List AQInterval := [⟨0, 272, 3, 2204795, 2906351, 0, 0, 0⟩, ⟨11, 240, 2, 2906352, 3432378, 71728049797, 70387238079, 0⟩, ⟨11, 249, 2, 3432379, 4466014, 21212391780, 20730200754, 0⟩, ⟨0, 277, 2, 4466015, 5739782, 54939366119, 54338793784, 0⟩, ⟨0, 279, 2, 5739783, 6000000, 0, 0, 0⟩]
private def mask_g12_5_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495145, 81852521, 28256547, 16091216147)
  | 11 => (349830, 53156415, 17282590, 9663422535)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_17 : checkProfileCanon false 17 12 5 ivs_g12_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_17) (mask := mask_g12_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_17_0.symm | inr hi => subst hi; exact hst_g12_5_17_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_18_4 : statsWU 173 43 20 = (76860, 7453320, 2143610, 874962900) := groupStats_173_43_20
private theorem hst_g12_5_18_12 : statsWU 251 65 33 = (246279, 34805188, 10421323, 5930583076) := groupStats_251_65_33
private def ivs_g12_5_18 : List AQInterval := [⟨12, 232, 2, 2335866, 3714256, 22387857244, 22038347830, 0⟩, ⟨4, 161, 1, 3714257, 5320951, 14914344832, 14847004904, 0⟩, ⟨4, 164, 1, 5320952, 6000000, 0, 0, 0⟩]
private def mask_g12_5_18 (i : Nat) : Bool := (i == 4) || ((i == 12))
private def pSt_g12_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (76860, 7453320, 2143610, 874962900)
  | 12 => (246279, 34805188, 10421323, 5930583076)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_18 : checkProfileCanon false 18 12 5 ivs_g12_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_18) (mask := mask_g12_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_4.symm | inr hi => subst hi; exact hpT_g12_5_12.symm)
    (by intro i hi; unfold mask_g12_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_18_4.symm | inr hi => subst hi; exact hst_g12_5_18_12.symm)
    (by decide +kernel)

private theorem hst_g12_5_19_11 : statsWU 265 76 38 = (346788, 52345722, 17128956, 9447372090) := groupStats_265_76_38
private theorem hst_g12_5_19_12 : statsWU 250 65 33 = (245157, 34523566, 10372890, 5859895954) := groupStats_250_65_33
private def ivs_g12_5_19 : List AQInterval := [⟨12, 234, 2, 2466937, 3833569, 15792672788, 15427143752, 0⟩, ⟨11, 255, 2, 3833570, 4937124, 4899053603, 4501534644, 0⟩, ⟨12, 218, 1, 4937125, 6000000, 159676125145, 159507547809, 0⟩]
private def mask_g12_5_19 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (346788, 52345722, 17128956, 9447372090)
  | 12 => (245157, 34523566, 10372890, 5859895954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_19 : checkProfileCanon false 19 12 5 ivs_g12_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_19) (mask := mask_g12_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_11.symm | inr hi => subst hi; exact hpT_g12_5_12.symm)
    (by intro i hi; unfold mask_g12_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_19_11.symm | inr hi => subst hi; exact hst_g12_5_19_12.symm)
    (by decide +kernel)

private theorem hst_g12_5_20_11 : statsWU 264 76 38 = (345267, 51942657, 17052139, 9340559865) := groupStats_264_76_38
private theorem hst_g12_5_20_12 : statsWU 249 65 33 = (244035, 34243066, 10324457, 5789770954) := groupStats_249_65_33
private def ivs_g12_5_20 : List AQInterval := [⟨12, 235, 2, 2598008, 3944757, 3862364587, 3576175695, 0⟩, ⟨11, 256, 2, 3944758, 5014943, 0, 0, 0⟩, ⟨12, 221, 1, 5014944, 6000000, 172125806977, 171836371181, 0⟩]
private def mask_g12_5_20 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g12_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345267, 51942657, 17052139, 9340559865)
  | 12 => (244035, 34243066, 10324457, 5789770954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_20 : checkProfileCanon false 20 12 5 ivs_g12_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_20) (mask := mask_g12_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_11.symm | inr hi => subst hi; exact hpT_g12_5_12.symm)
    (by intro i hi; unfold mask_g12_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_20_11.symm | inr hi => subst hi; exact hst_g12_5_20_12.symm)
    (by decide +kernel)

private theorem hst_g12_5_21_0 : statsWU 284 88 42 = (487061, 79536455, 27784063, 15427653133) := groupStats_284_88_42
private theorem hst_g12_5_21_11 : statsWU 263 76 38 = (343746, 51541113, 16975322, 9234552249) := groupStats_263_76_38
private theorem hst_g12_5_21_14 : statsWU 253 67 31 = (261072, 37280608, 11353568, 6407319600) := groupStats_253_67_31
private def ivs_g12_5_21 : List AQInterval := [⟨14, 240, 2, 2729079, 4032616, 26299110765, 25933532316, 0⟩, ⟨11, 258, 2, 4032617, 5079440, 6571724051, 6084260645, 0⟩, ⟨0, 280, 2, 5079441, 6000000, 0, 0, 0⟩]
private def mask_g12_5_21 (i : Nat) : Bool := (i == 0) || ((i == 11) || ((i == 14)))
private def pSt_g12_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (487061, 79536455, 27784063, 15427653133)
  | 11 => (343746, 51541113, 16975322, 9234552249)
  | 14 => (261072, 37280608, 11353568, 6407319600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_21 : checkProfileCanon false 21 12 5 ivs_g12_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_21) (mask := mask_g12_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g12_5_11.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g12_5_21_11.symm | inr hi => subst hi; exact hst_g12_5_21_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_22_2 : statsWU 278 81 38 = (409266, 64928578, 21500882, 12299416844) := groupStats_278_81_38
private theorem hst_g12_5_22_14 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) := groupStats_252_67_31
private def ivs_g12_5_22 : List AQInterval := [⟨14, 241, 2, 2860150, 4154777, 12772967609, 12435254638, 0⟩, ⟨2, 269, 2, 4154778, 5215835, 32309781517, 31741654193, 0⟩, ⟨2, 280, 2, 5215836, 6000000, 0, 0, 0⟩]
private def mask_g12_5_22 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (409266, 64928578, 21500882, 12299416844)
  | 14 => (259888, 36981056, 11301008, 6331532944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_22 : checkProfileCanon false 22 12 5 ivs_g12_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_22) (mask := mask_g12_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_22_2.symm | inr hi => subst hi; exact hst_g12_5_22_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_23_2 : statsWU 277 81 38 = (407550, 64451530, 21408660, 12166797500) := groupStats_277_81_38
private theorem hst_g12_5_23_14 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) := groupStats_251_67_31
private def ivs_g12_5_23 : List AQInterval := [⟨14, 242, 2, 2991221, 4261302, 519006379, 214310896, 0⟩, ⟨2, 271, 2, 4261303, 5329815, 35755504282, 35153324884, 0⟩, ⟨2, 281, 2, 5329816, 6000000, 0, 0, 0⟩]
private def mask_g12_5_23 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (407550, 64451530, 21408660, 12166797500)
  | 14 => (258704, 36682688, 11248448, 6256344208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_23 : checkProfileCanon false 23 12 5 ivs_g12_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_23) (mask := mask_g12_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_23_2.symm | inr hi => subst hi; exact hst_g12_5_23_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_24_2 : statsWU 276 81 38 = (405834, 63976198, 21316438, 12035130536) := groupStats_276_81_38
private theorem hst_g12_5_24_14 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) := groupStats_250_67_31
private def ivs_g12_5_24 : List AQInterval := [⟨14, 245, 2, 3122292, 4328777, 2911581165, 2610521591, 0⟩, ⟨2, 271, 2, 4328778, 5386786, 12286141139, 11770767167, 0⟩, ⟨2, 281, 2, 5386787, 6000000, 0, 0, 0⟩]
private def mask_g12_5_24 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g12_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (405834, 63976198, 21316438, 12035130536)
  | 14 => (257520, 36385504, 11195888, 6181751024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_24 : checkProfileCanon false 24 12 5 ivs_g12_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_24) (mask := mask_g12_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_14.symm)
    (by intro i hi; unfold mask_g12_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_24_2.symm | inr hi => subst hi; exact hst_g12_5_24_14.symm)
    (by decide +kernel)

private theorem hst_g12_5_25_0 : statsWU 280 88 42 = (478977, 77252725, 27311579, 14782489303) := groupStats_280_88_42
private theorem hst_g12_5_25_11 : statsWU 259 76 38 = (337662, 49950147, 16668054, 8818507035) := groupStats_259_76_38
private def ivs_g12_5_25 : List AQInterval := [⟨11, 248, 2, 3253363, 4028890, 53568242204, 52418285570, 0⟩, ⟨11, 257, 2, 4028891, 5005061, 0, 0, 0⟩, ⟨0, 281, 2, 5005062, 6000000, 0, 0, 0⟩]
private def mask_g12_5_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (478977, 77252725, 27311579, 14782489303)
  | 11 => (337662, 49950147, 16668054, 8818507035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_25 : checkProfileCanon false 25 12 5 ivs_g12_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_25) (mask := mask_g12_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_25_0.symm | inr hi => subst hi; exact hst_g12_5_25_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_26_2 : statsWU 274 81 38 = (402402, 63030682, 21131994, 11774640020) := groupStats_274_81_38
private theorem hst_g12_5_26_11 : statsWU 258 76 38 = (336141, 49556208, 16591237, 8716476834) := groupStats_258_76_38
private def ivs_g12_5_26 : List AQInterval := [⟨11, 251, 2, 3384434, 4295948, 43362130342, 42504233575, 0⟩, ⟨2, 271, 2, 4295949, 5285286, 37177499658, 36561245600, 0⟩, ⟨2, 281, 2, 5285287, 6000000, 0, 0, 0⟩]
private def mask_g12_5_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (402402, 63030682, 21131994, 11774640020)
  | 11 => (336141, 49556208, 16591237, 8716476834)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_26 : checkProfileCanon false 26 12 5 ivs_g12_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_26) (mask := mask_g12_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_26_2.symm | inr hi => subst hi; exact hst_g12_5_26_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_27_2 : statsWU 273 81 38 = (400686, 62560498, 21039772, 11645809604) := groupStats_273_81_38
private theorem hst_g12_5_27_11 : statsWU 257 76 38 = (334620, 49163790, 16514420, 8615232990) := groupStats_257_76_38
private def ivs_g12_5_27 : List AQInterval := [⟨11, 253, 2, 3515505, 4506521, 31380378486, 30702988934, 0⟩, ⟨2, 274, 2, 4506522, 5524778, 19597563196, 19044252623, 0⟩, ⟨2, 282, 2, 5524779, 6000000, 0, 0, 0⟩]
private def mask_g12_5_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g12_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (400686, 62560498, 21039772, 11645809604)
  | 11 => (334620, 49163790, 16514420, 8615232990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_27 : checkProfileCanon false 27 12 5 ivs_g12_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_27) (mask := mask_g12_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_2.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_27_2.symm | inr hi => subst hi; exact hst_g12_5_27_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_28_0 : statsWU 277 88 42 = (472914, 75561148, 26957216, 14310535278) := groupStats_277_88_42
private theorem hst_g12_5_28_11 : statsWU 256 76 38 = (333099, 48772893, 16437603, 8514772461) := groupStats_256_76_38
private def ivs_g12_5_28 : List AQInterval := [⟨11, 255, 2, 3646576, 4684592, 21936421206, 21381538403, 0⟩, ⟨0, 279, 2, 4684593, 5733203, 60235221735, 59495921013, 0⟩, ⟨0, 281, 2, 5733204, 6000000, 0, 0, 0⟩]
private def mask_g12_5_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (472914, 75561148, 26957216, 14310535278)
  | 11 => (333099, 48772893, 16437603, 8514772461)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_28 : checkProfileCanon false 28 12 5 ivs_g12_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_28) (mask := mask_g12_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_28_0.symm | inr hi => subst hi; exact hst_g12_5_28_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_29_0 : statsWU 276 88 42 = (470893, 75001331, 26839095, 14155465969) := groupStats_276_88_42
private theorem hst_g12_5_29_11 : statsWU 255 76 38 = (331578, 48383517, 16360786, 8415092205) := groupStats_255_76_38
private def ivs_g12_5_29 : List AQInterval := [⟨11, 257, 2, 3777647, 4838723, 14217755983, 13687395985, 0⟩, ⟨0, 281, 2, 4838724, 5934486, 34350157518, 33628502775, 0⟩, ⟨0, 281, 2, 5934487, 6000000, 0, 0, 0⟩]
private def mask_g12_5_29 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g12_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (470893, 75001331, 26839095, 14155465969)
  | 11 => (331578, 48383517, 16360786, 8415092205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_29 : checkProfileCanon false 29 12 5 ivs_g12_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_29) (mask := mask_g12_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g12_5_0.symm | inr hi => subst hi; exact hpT_g12_5_11.symm)
    (by intro i hi; unfold mask_g12_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g12_5_29_0.symm | inr hi => subst hi; exact hst_g12_5_29_11.symm)
    (by decide +kernel)

private theorem hst_g12_5_30_2 : statsWU 270 81 38 = (395538, 61160242, 20763106, 11264936540) := groupStats_270_81_38
private def ivs_g12_5_30 : List AQInterval := [⟨2, 266, 2, 3908718, 4644064, 94694167291, 93718585545, 0⟩, ⟨2, 276, 2, 4644065, 5619803, 15908967092, 15436324551, 0⟩, ⟨2, 283, 2, 5619804, 6000000, 0, 0, 0⟩]
private def mask_g12_5_30 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395538, 61160242, 20763106, 11264936540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_30 : checkProfileCanon false 30 12 5 ivs_g12_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_30) (mask := mask_g12_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_30_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_31_2 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) := groupStats_269_81_38
private def ivs_g12_5_31 : List AQInterval := [⟨2, 270, 2, 4039789, 4930851, 85707098576, 84825084769, 0⟩, ⟨2, 279, 2, 4930852, 5832401, 0, 0, 0⟩, ⟨2, 283, 2, 5832402, 6000000, 0, 0, 0⟩]
private def mask_g12_5_31 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393822, 60696922, 20670884, 11139840140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_31 : checkProfileCanon false 31 12 5 ivs_g12_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_31) (mask := mask_g12_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_31_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_32_2 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) := groupStats_268_81_38
private def ivs_g12_5_32 : List AQInterval := [⟨2, 272, 2, 4170860, 5139785, 64288847729, 63556955482, 0⟩, ⟨2, 282, 2, 5139786, 5959154, 0, 0, 0⟩, ⟨2, 283, 2, 5959155, 6000000, 0, 0, 0⟩]
private def mask_g12_5_32 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392106, 60235318, 20578662, 11015668664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_32 : checkProfileCanon false 32 12 5 ivs_g12_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_32) (mask := mask_g12_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_32_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_33_2 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) := groupStats_267_81_38
private def ivs_g12_5_33 : List AQInterval := [⟨2, 274, 2, 4301931, 5323255, 46498260269, 45876846822, 0⟩, ⟨2, 284, 2, 5323256, 6000000, 0, 0, 0⟩]
private def mask_g12_5_33 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390390, 59775430, 20486440, 10892418680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_33 : checkProfileCanon false 33 12 5 ivs_g12_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_33) (mask := mask_g12_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_33_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_34_2 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) := groupStats_266_81_38
private def ivs_g12_5_34 : List AQInterval := [⟨2, 276, 2, 4433002, 5489277, 31038246772, 30501877050, 0⟩, ⟨2, 285, 2, 5489278, 6000000, 0, 0, 0⟩]
private def mask_g12_5_34 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388674, 59317258, 20394218, 10770086756)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_34 : checkProfileCanon false 34 12 5 ivs_g12_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_34) (mask := mask_g12_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_34_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_35_2 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) := groupStats_265_81_38
private def ivs_g12_5_35 : List AQInterval := [⟨2, 278, 2, 4564073, 5642315, 17178508836, 16709887614, 0⟩, ⟨2, 285, 2, 5642316, 6000000, 0, 0, 0⟩]
private def mask_g12_5_35 (i : Nat) : Bool := (i == 2)
private def pSt_g12_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386958, 58860802, 20301996, 10648669460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_35 : checkProfileCanon false 35 12 5 ivs_g12_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_35) (mask := mask_g12_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_2.symm)
    (by intro i hi; unfold mask_g12_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_35_2.symm)
    (by decide +kernel)

private theorem hst_g12_5_36_0 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) := groupStats_269_88_42
private def ivs_g12_5_36 : List AQInterval := [⟨0, 282, 2, 4695144, 5743300, 78240469965, 77396855376, 0⟩, ⟨0, 283, 2, 5743301, 6000000, 0, 0, 0⟩]
private def mask_g12_5_36 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (456746, 71139200, 26012248, 13101047618)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_36 : checkProfileCanon false 36 12 5 ivs_g12_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_36) (mask := mask_g12_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_36_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_37_0 : statsWU 268 88 42 = (454725, 70595551, 25894127, 12954806037) := groupStats_268_88_42
private def ivs_g12_5_37 : List AQInterval := [⟨0, 285, 2, 4826215, 5952902, 65722995152, 65001566345, 0⟩, ⟨0, 283, 2, 5952903, 6000000, 0, 0, 0⟩]
private def mask_g12_5_37 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (454725, 70595551, 25894127, 12954806037)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_37 : checkProfileCanon false 37 12 5 ivs_g12_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_37) (mask := mask_g12_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_37_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_38_0 : statsWU 267 88 42 = (452704, 70053923, 25776006, 12809649733) := groupStats_267_88_42
private def ivs_g12_5_38 : List AQInterval := [⟨0, 283, 2, 4957286, 6000000, 7292292777, 6751910161, 0⟩]
private def mask_g12_5_38 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (452704, 70053923, 25776006, 12809649733)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_38 : checkProfileCanon false 38 12 5 ivs_g12_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_38) (mask := mask_g12_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_38_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_39_0 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) := groupStats_266_88_42
private def ivs_g12_5_39 : List AQInterval := [⟨0, 283, 2, 5088357, 6000000, 0, 0, 0⟩]
private def mask_g12_5_39 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450683, 69514316, 25657885, 12665574664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_39 : checkProfileCanon false 39 12 5 ivs_g12_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_39) (mask := mask_g12_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_39_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_40_0 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) := groupStats_265_88_42
private def ivs_g12_5_40 : List AQInterval := [⟨0, 283, 2, 5219428, 6000000, 0, 0, 0⟩]
private def mask_g12_5_40 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448662, 68976730, 25539764, 12522576788)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_40 : checkProfileCanon false 40 12 5 ivs_g12_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_40) (mask := mask_g12_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_40_0.symm)
    (by decide +kernel)

private theorem hst_g12_5_41_0 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) := groupStats_264_88_42
private def ivs_g12_5_41 : List AQInterval := [⟨0, 284, 2, 5350499, 6000000, 0, 0, 0⟩]
private def mask_g12_5_41 (i : Nat) : Bool := (i == 0)
private def pSt_g12_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446641, 68441165, 25421643, 12380652063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g12_5_41 : checkProfileCanon false 41 12 5 ivs_g12_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g12_5) (ySt := yStLit) (pSt := pSt_g12_5_41) (mask := mask_g12_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g12_5_0.symm)
    (by intro i hi; unfold mask_g12_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g12_5_41_0.symm)
    (by decide +kernel)

theorem groupLo_12_5_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 12 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g12_5_7, hpr_g12_5_7⟩
  | 8 => exact ⟨ivs_g12_5_8, hpr_g12_5_8⟩
  | 9 => exact ⟨ivs_g12_5_9, hpr_g12_5_9⟩
  | 10 => exact ⟨ivs_g12_5_10, hpr_g12_5_10⟩
  | 11 => exact ⟨ivs_g12_5_11, hpr_g12_5_11⟩
  | 12 => exact ⟨ivs_g12_5_12, hpr_g12_5_12⟩
  | 13 => exact ⟨ivs_g12_5_13, hpr_g12_5_13⟩
  | 14 => exact ⟨ivs_g12_5_14, hpr_g12_5_14⟩
  | 15 => exact ⟨ivs_g12_5_15, hpr_g12_5_15⟩
  | 16 => exact ⟨ivs_g12_5_16, hpr_g12_5_16⟩
  | 17 => exact ⟨ivs_g12_5_17, hpr_g12_5_17⟩
  | 18 => exact ⟨ivs_g12_5_18, hpr_g12_5_18⟩
  | 19 => exact ⟨ivs_g12_5_19, hpr_g12_5_19⟩
  | 20 => exact ⟨ivs_g12_5_20, hpr_g12_5_20⟩
  | 21 => exact ⟨ivs_g12_5_21, hpr_g12_5_21⟩
  | 22 => exact ⟨ivs_g12_5_22, hpr_g12_5_22⟩
  | 23 => exact ⟨ivs_g12_5_23, hpr_g12_5_23⟩
  | 24 => exact ⟨ivs_g12_5_24, hpr_g12_5_24⟩
  | 25 => exact ⟨ivs_g12_5_25, hpr_g12_5_25⟩
  | 26 => exact ⟨ivs_g12_5_26, hpr_g12_5_26⟩
  | 27 => exact ⟨ivs_g12_5_27, hpr_g12_5_27⟩
  | 28 => exact ⟨ivs_g12_5_28, hpr_g12_5_28⟩
  | 29 => exact ⟨ivs_g12_5_29, hpr_g12_5_29⟩
  | 30 => exact ⟨ivs_g12_5_30, hpr_g12_5_30⟩
  | 31 => exact ⟨ivs_g12_5_31, hpr_g12_5_31⟩
  | 32 => exact ⟨ivs_g12_5_32, hpr_g12_5_32⟩
  | 33 => exact ⟨ivs_g12_5_33, hpr_g12_5_33⟩
  | 34 => exact ⟨ivs_g12_5_34, hpr_g12_5_34⟩
  | 35 => exact ⟨ivs_g12_5_35, hpr_g12_5_35⟩
  | 36 => exact ⟨ivs_g12_5_36, hpr_g12_5_36⟩
  | 37 => exact ⟨ivs_g12_5_37, hpr_g12_5_37⟩
  | 38 => exact ⟨ivs_g12_5_38, hpr_g12_5_38⟩
  | 39 => exact ⟨ivs_g12_5_39, hpr_g12_5_39⟩
  | 40 => exact ⟨ivs_g12_5_40, hpr_g12_5_40⟩
  | 41 => exact ⟨ivs_g12_5_41, hpr_g12_5_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
