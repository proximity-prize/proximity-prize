import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank2
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank3
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g7_1_10 : List AQInterval := [⟨8, 249, 5, 1295715, 1600982, 0, 0, 0⟩, ⟨8, 241, 4, 1600983, 1615193, 82646676740, 82104936892, 0⟩, ⟨8, 242, 4, 1615194, 2636991, 58333526390, 57547345806, 0⟩, ⟨8, 243, 4, 2636992, 2668796, 0, 0, 0⟩, ⟨8, 186, 0, 2668797, 4486000, 452886000000, 452796102129, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 452886000000, 452796102129, 0⟩]
private def mask_g7_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_10 : checkProfileCanon true 10 7 1 ivs_g7_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_10) (ySt := yStLit)
    (pSt := pSt_g7_1_10) (mask := mask_g7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_10 : List AQInterval := [⟨8, 249, 4, 1291967, 2667048, 30709909022, 29929211726, 0⟩, ⟨8, 249, 4, 2667049, 2681478, 0, 0, 0⟩, ⟨8, 202, 1, 2681479, 4486000, 314741708544, 314563524225, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 314741708544, 314563524225, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_10 : checkProfileCanon true 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_10) (ySt := yStLit)
    (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_11 : List AQInterval := [⟨13, 272, 5, 1426786, 2524322, 6840893744, 5706584972, 0⟩, ⟨13, 272, 5, 2524323, 2535710, 0, 0, 0⟩, ⟨13, 272, 4, 2535711, 2536686, 2379861335, 1216497652, 0⟩, ⟨13, 234, 2, 2536687, 4454908, 574146343289, 573635907339, 0⟩, ⟨13, 234, 2, 4454909, 4486000, 0, 0, 0⟩, ⟨13, 234, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_1_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (477945, 79026690, 26692852, 15573589500)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_11 : checkProfileCanon true 11 7 1 ivs_g7_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_11) (ySt := yStLit)
    (pSt := pSt_g7_1_11) (mask := mask_g7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_11 : List AQInterval := [⟨8, 252, 4, 1423038, 2812503, 12575921262, 11798823562, 0⟩, ⟨8, 252, 4, 2812504, 2825178, 0, 0, 0⟩, ⟨8, 203, 1, 2825179, 4486000, 308017708544, 307840858939, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 308017708544, 307840858939, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_11 : checkProfileCanon true 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_11) (ySt := yStLit)
    (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_12 : List AQInterval := [⟨13, 278, 5, 1557857, 1774890, 14977934271, 14156353093, 0⟩, ⟨13, 277, 5, 1774891, 2548689, 0, 0, 0⟩, ⟨13, 278, 4, 2548690, 2557733, 0, 0, 0⟩, ⟨13, 256, 3, 2557734, 4051333, 267486836615, 266780110658, 0⟩, ⟨13, 256, 3, 4051334, 4060611, 0, 0, 0⟩, ⟨13, 186, 0, 4060612, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_1_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (476010, 78467475, 26582256, 15411976365)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_12 : checkProfileCanon true 12 7 1 ivs_g7_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_12) (ySt := yStLit)
    (pSt := pSt_g7_1_12) (mask := mask_g7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_12 : List AQInterval := [⟨8, 256, 4, 1554109, 2920000, 2788081941, 2012927127, 0⟩, ⟨8, 256, 4, 2920001, 2936743, 496434852, 0, 0⟩, ⟨8, 256, 3, 2936744, 2941251, 496434852, 0, 0⟩, ⟨8, 205, 1, 2941252, 4486000, 303969706520, 303792856915, 0⟩, ⟨8, 205, 1, 4486001, 4550000, 303969706520, 303792856915, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_12 : checkProfileCanon true 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_12) (ySt := yStLit)
    (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_13 : List AQInterval := [⟨13, 272, 5, 1688928, 2195844, 0, 0, 0⟩, ⟨13, 271, 5, 2195845, 2203475, 0, 0, 0⟩, ⟨13, 270, 4, 2203476, 2658906, 140326438856, 139692737134, 0⟩, ⟨8, 250, 3, 2658907, 4361807, 79648162829, 79051401634, 0⟩, ⟨8, 250, 3, 4361808, 4375670, 0, 0, 0⟩, ⟨8, 174, 0, 4375671, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_13 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g7_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | 13 => (474075, 77910195, 26471660, 15251479725)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_13 : checkProfileCanon true 13 7 1 ivs_g7_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_13) (ySt := yStLit)
    (pSt := pSt_g7_1_13) (mask := mask_g7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_81_42.symm
      · exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_271_81_42.symm
      · exact groupStats_287_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_13 : List AQInterval := [⟨8, 258, 4, 1685180, 2849919, 0, 0, 0⟩, ⟨8, 258, 3, 2849920, 2863704, 65926980720, 65509239852, 0⟩, ⟨8, 222, 2, 2863705, 4486000, 123874689861, 123462800046, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_13 : checkProfileCanon true 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_13) (ySt := yStLit)
    (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_14 : List AQInterval := [⟨8, 255, 4, 1819999, 2947132, 51102289320, 50317544136, 0⟩, ⟨8, 255, 4, 2947133, 2975314, 0, 0, 0⟩, ⟨8, 221, 2, 2975315, 4486000, 142504166548, 142088578782, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_14 : checkProfileCanon true 14 7 1 ivs_g7_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_14) (ySt := yStLit)
    (pSt := pSt_g7_1_14) (mask := mask_g7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_14 : List AQInterval := [⟨8, 253, 4, 1816251, 2408489, 0, 0, 0⟩, ⟨8, 246, 3, 2408490, 2436263, 83911016556, 83503932756, 0⟩, ⟨8, 247, 3, 2436264, 3964849, 64903897200, 64310062742, 0⟩, ⟨8, 247, 3, 3964850, 3978698, 0, 0, 0⟩, ⟨8, 174, 0, 3978699, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_14 : checkProfileCanon true 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_14) (ySt := yStLit)
    (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_15 : List AQInterval := [⟨8, 259, 4, 1951070, 3152299, 30015995801, 29235436247, 0⟩, ⟨8, 259, 4, 3152300, 3173257, 0, 0, 0⟩, ⟨8, 221, 2, 3173258, 4486000, 119329823584, 118918835924, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_15 : checkProfileCanon true 15 7 1 ivs_g7_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_15) (ySt := yStLit)
    (pSt := pSt_g7_1_15) (mask := mask_g7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_15 : List AQInterval := [⟨13, 275, 4, 1947322, 3260612, 36652616018, 35742074395, 0⟩, ⟨13, 275, 4, 3260613, 3285636, 0, 0, 0⟩, ⟨13, 235, 2, 3285637, 4486000, 300714448304, 300231150470, 0⟩, ⟨13, 235, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_1_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_15 : checkProfileCanon true 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_15) (ySt := yStLit)
    (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_16 : List AQInterval := [⟨8, 263, 4, 2082141, 3315122, 14240277136, 13462849062, 0⟩, ⟨8, 263, 4, 3315123, 3333630, 0, 0, 0⟩, ⟨8, 222, 2, 3333631, 4486000, 114424569880, 114014555913, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_16 : checkProfileCanon true 16 7 1 ivs_g7_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_16) (ySt := yStLit)
    (pSt := pSt_g7_1_16) (mask := mask_g7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_16 : List AQInterval := [⟨13, 278, 4, 2078393, 3386860, 827079993, 0, 0⟩, ⟨13, 278, 3, 3386861, 3391488, 154286812618, 153800108880, 0⟩, ⟨13, 236, 2, 3391489, 4486000, 303656735333, 303173145476, 0⟩, ⟨13, 236, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_1_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_16 : checkProfileCanon true 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_16) (ySt := yStLit)
    (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_17 : List AQInterval := [⟨8, 267, 4, 2213212, 3445290, 2072834782, 1297821945, 0⟩, ⟨8, 267, 4, 3445291, 3454273, 158280357, 0, 0⟩, ⟨8, 267, 3, 3454274, 3458875, 158280357, 0, 0⟩, ⟨8, 223, 2, 3458876, 4486000, 113530519321, 113120682823, 0⟩, ⟨8, 223, 2, 4486001, 4550000, 113530519321, 113120682823, 0⟩]
private def mask_g7_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_17 : checkProfileCanon true 17 7 1 ivs_g7_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_17) (ySt := yStLit)
    (pSt := pSt_g7_1_17) (mask := mask_g7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_17 : List AQInterval := [⟨13, 282, 4, 2209464, 3373325, 0, 0, 0⟩, ⟨13, 279, 3, 3373326, 3386219, 157938806039, 157449127977, 0⟩, ⟨13, 239, 2, 3386220, 4486000, 358226097877, 357413842710, 0⟩, ⟨13, 239, 2, 4486001, 4550000, 358226097877, 357413842710, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_1_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456918, 74065178, 25219414, 14298262132)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_17 : checkProfileCanon true 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_17) (ySt := yStLit)
    (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_18 : List AQInterval := [⟨8, 269, 4, 2344283, 3357278, 0, 0, 0⟩, ⟨8, 266, 3, 3357279, 3373741, 66986986656, 66571391970, 0⟩, ⟨8, 225, 2, 3373742, 4486000, 150896895591, 150479641868, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_18 : checkProfileCanon true 18 7 1 ivs_g7_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_18) (ySt := yStLit)
    (pSt := pSt_g7_1_18) (mask := mask_g7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_18 : List AQInterval := [⟨13, 275, 4, 2340535, 3001937, 0, 0, 0⟩, ⟨13, 269, 3, 3001938, 3038645, 203222832453, 202739146312, 0⟩, ⟨13, 265, 3, 3038646, 4486000, 48844775711, 48159749979, 0⟩, ⟨13, 265, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_1_18 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_18 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_18 : checkProfileCanon true 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_18) (ySt := yStLit)
    (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_282_85_42.symm)
    (by decide +kernel)

private def ivs_g7_1_19 : List AQInterval := [⟨13, 283, 4, 2475354, 2866117, 111729715608, 110811722583, 0⟩, ⟨8, 249, 3, 2866118, 4079924, 72407965963, 71812641948, 0⟩, ⟨8, 249, 3, 4079925, 4098020, 0, 0, 0⟩, ⟨8, 186, 0, 4098021, 4486000, 425334000000, 425249571201, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 425334000000, 425249571201, 0⟩]
private def mask_g7_1_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g7_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | 13 => (462465, 74607150, 25808084, 14311729560)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_19 : checkProfileCanon true 19 7 1 ivs_g7_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_19) (ySt := yStLit)
    (pSt := pSt_g7_1_19) (mask := mask_g7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_81_42.symm
      · exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_81_42.symm
      · exact groupStats_281_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_19 : List AQInterval := [⟨12, 291, 4, 2471606, 3730254, 5119668881, 4065439915, 0⟩, ⟨12, 291, 4, 3730255, 3743844, 0, 0, 0⟩, ⟨12, 292, 4, 3743845, 3749614, 0, 0, 0⟩, ⟨12, 243, 2, 3749615, 4486000, 428220367390, 427651006098, 0⟩, ⟨12, 243, 2, 4486001, 4550000, 252587261280, 252268920081, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_1_19 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_46, tailRank_92_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_19 : Nat → Nat × Nat × Nat × Nat
  | 12 => (532369, 87966798, 31752213, 17209638628)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_19 : checkProfileCanon true 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_19) (ySt := yStLit)
    (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_46.symm)
    (by
      intro i hi
      simp only [mask_g8_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_92_46.symm)
    (by decide +kernel)

private def ivs_g7_1_20 : List AQInterval := [⟨13, 286, 4, 2606425, 3799008, 23946441320, 23037160785, 0⟩, ⟨13, 286, 4, 3799009, 3816825, 0, 0, 0⟩, ⟨13, 240, 2, 3816826, 4486000, 377507322312, 377200812507, 0⟩, ⟨13, 240, 2, 4486001, 4550000, 377507322312, 377200812507, 0⟩]
private def mask_g7_1_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_1_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (460530, 74063415, 25697488, 14158940025)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_20 : checkProfileCanon true 20 7 1 ivs_g7_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_20) (ySt := yStLit)
    (pSt := pSt_g7_1_20) (mask := mask_g7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_20 : List AQInterval := [⟨12, 292, 4, 2602677, 3562196, 0, 0, 0⟩, ⟨12, 291, 4, 3562197, 3608143, 0, 0, 0⟩, ⟨12, 287, 3, 3608144, 3626245, 167950633195, 167391342374, 0⟩, ⟨12, 268, 3, 3626246, 4486000, 0, 0, 0⟩, ⟨12, 284, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_1_20 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_46, tailRank_92_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_20 : Nat → Nat × Nat × Nat × Nat
  | 12 => (530160, 87335024, 31617088, 17028951264)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_20 : checkProfileCanon true 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_20) (ySt := yStLit)
    (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_46.symm)
    (by
      intro i hi
      simp only [mask_g8_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_92_46.symm)
    (by decide +kernel)

private def ivs_g7_1_21 : List AQInterval := [⟨13, 291, 4, 2737496, 3873450, 19321588553, 18412767035, 0⟩, ⟨13, 291, 4, 3873451, 3927692, 0, 0, 0⟩, ⟨13, 241, 2, 3927693, 4486000, 382775317824, 382466503434, 0⟩, ⟨13, 241, 2, 4486001, 4550000, 382775317824, 382466503434, 0⟩]
private def mask_g7_1_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_1_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458595, 73521615, 25586892, 14007236025)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_21 : checkProfileCanon true 21 7 1 ivs_g7_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_21) (ySt := yStLit)
    (pSt := pSt_g7_1_21) (mask := mask_g7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_21 : List AQInterval := [⟨9, 277, 4, 2733748, 2831580, 0, 0, 0⟩, ⟨9, 278, 4, 2831581, 3221848, 0, 0, 0⟩, ⟨9, 270, 3, 3221849, 3986497, 282994607140, 282413554367, 0⟩, ⟨8, 227, 2, 3986498, 4486000, 62749323962, 62349567532, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 62749323962, 62349567532, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 8) || (i == 9)
private def pTbl_g8_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | 9 => (baseRank_96_48, tailRank_96_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | 9 => (561834, 91941493, 34905248, 17721351221)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_21 : checkProfileCanon true 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_21) (ySt := yStLit)
    (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_80_42.symm
      · exact rank_eq_96_48.symm)
    (by
      intro i hi
      simp only [mask_g8_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_263_80_42.symm
      · exact groupStats_281_96_48.symm)
    (by decide +kernel)

private def ivs_g7_1_22 : List AQInterval := [⟨13, 293, 4, 2868567, 3852106, 0, 0, 0⟩, ⟨13, 292, 4, 3852107, 3854588, 0, 0, 0⟩, ⟨13, 286, 3, 3854589, 3872957, 152286819214, 151802932588, 0⟩, ⟨13, 264, 3, 3872958, 4486000, 0, 0, 0⟩, ⟨13, 280, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_22 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_1_22 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_22 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456660, 72981750, 25476296, 13856613690)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_22 : checkProfileCanon true 22 7 1 ivs_g7_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_22) (ySt := yStLit)
    (pSt := pSt_g7_1_22) (mask := mask_g7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_22 : List AQInterval := [⟨8, 260, 3, 2864819, 4294223, 47493983441, 46903604851, 0⟩, ⟨8, 260, 3, 4294224, 4329626, 0, 0, 0⟩, ⟨8, 228, 2, 4329627, 4486000, 48815459592, 48591227640, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 48815459592, 48591227640, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_22 : checkProfileCanon true 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_22) (ySt := yStLit)
    (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_23 : List AQInterval := [⟨12, 302, 4, 2999638, 3394557, 54045345792, 52986260952, 0⟩, ⟨13, 267, 3, 3394558, 4486000, 119017842402, 118325851993, 0⟩, ⟨13, 267, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_23 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g7_1_23 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_46, tailRank_93_46)
  | 13 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_23 : Nat → Nat × Nat × Nat × Nat
  | 12 => (533544, 87210568, 32142736, 16841787488)
  | 13 => (454725, 72443820, 25365700, 13707069150)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_23 : checkProfileCanon true 23 7 1 ivs_g7_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_23) (ySt := yStLit)
    (pSt := pSt_g7_1_23) (mask := mask_g7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_93_46.symm
      · exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_282_93_46.symm
      · exact groupStats_277_86_42.symm)
    (by decide +kernel)

private def ivs_g8_1_23 : List AQInterval := [⟨8, 262, 3, 2995890, 4486000, 26530751404, 25944534015, 0⟩, ⟨8, 262, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_23 : checkProfileCanon true 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_23) (ySt := yStLit)
    (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_24 : List AQInterval := [⟨12, 306, 4, 3130709, 4243631, 7736656557, 6682167855, 0⟩, ⟨12, 306, 4, 4243632, 4303389, 0, 0, 0⟩, ⟨12, 307, 4, 4303390, 4308489, 0, 0, 0⟩, ⟨12, 300, 3, 4308490, 4314197, 130342625672, 129784080814, 0⟩, ⟨12, 247, 2, 4314198, 4486000, 372383230176, 372040650936, 0⟩, ⟨12, 247, 2, 4486001, 4550000, 372383230176, 372040650936, 0⟩]
private def mask_g7_1_24 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_1_24 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_46, tailRank_93_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_24 : Nat → Nat × Nat × Nat × Nat
  | 12 => (531288, 86574376, 32003240, 16662381344)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_24 : checkProfileCanon true 24 7 1 ivs_g7_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_24) (ySt := yStLit)
    (pSt := pSt_g7_1_24) (mask := mask_g7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_46.symm)
    (by
      intro i hi
      simp only [mask_g7_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_93_46.symm)
    (by decide +kernel)

private def ivs_g8_1_24 : List AQInterval := [⟨8, 260, 3, 3126961, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_24 : checkProfileCanon true 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_24) (ySt := yStLit)
    (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_25 : List AQInterval := [⟨12, 299, 4, 3261780, 3955205, 0, 0, 0⟩, ⟨12, 298, 4, 3955206, 3958434, 0, 0, 0⟩, ⟨12, 291, 3, 3958435, 3996327, 184782648306, 184227685976, 0⟩, ⟨12, 269, 3, 3996328, 4486000, 0, 0, 0⟩, ⟨12, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_25 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_1_25 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_46, tailRank_93_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_25 : Nat → Nat × Nat × Nat × Nat
  | 12 => (529032, 85940440, 31863744, 16484245328)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_25 : checkProfileCanon true 25 7 1 ivs_g7_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_25) (ySt := yStLit)
    (pSt := pSt_g7_1_25) (mask := mask_g7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_46.symm)
    (by
      intro i hi
      simp only [mask_g7_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_93_46.symm)
    (by decide +kernel)

private def ivs_g8_1_25 : List AQInterval := [⟨8, 262, 3, 3258032, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_25 : checkProfileCanon true 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_25) (ySt := yStLit)
    (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_26 : List AQInterval := [⟨8, 260, 3, 3392851, 4486000, 40065748038, 39476843952, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_26 : checkProfileCanon true 26 7 1 ivs_g7_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_26) (ySt := yStLit)
    (pSt := pSt_g7_1_26) (mask := mask_g7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_26 : List AQInterval := [⟨8, 263, 3, 3389103, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_26 : checkProfileCanon true 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_26) (ySt := yStLit)
    (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_27 : List AQInterval := [⟨8, 260, 3, 3523922, 4486000, 26895015852, 26308726157, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_27 : checkProfileCanon true 27 7 1 ivs_g7_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_27) (ySt := yStLit)
    (pSt := pSt_g7_1_27) (mask := mask_g7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_27 : List AQInterval := [⟨8, 265, 3, 3520174, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_27 : checkProfileCanon true 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_27) (ySt := yStLit)
    (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_28 : List AQInterval := [⟨8, 260, 3, 3654993, 4486000, 13382788872, 12799181354, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_28 : checkProfileCanon true 28 7 1 ivs_g7_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_28) (ySt := yStLit)
    (pSt := pSt_g7_1_28) (mask := mask_g7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_28 : List AQInterval := [⟨8, 269, 3, 3651245, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_28 : checkProfileCanon true 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_28) (ySt := yStLit)
    (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_29 : List AQInterval := [⟨8, 261, 3, 3786064, 4486000, 0, 0, 0⟩, ⟨8, 269, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_29 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_29 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_29 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_29 : checkProfileCanon true 29 7 1 ivs_g7_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_29) (ySt := yStLit)
    (pSt := pSt_g7_1_29) (mask := mask_g7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_255_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_29 : List AQInterval := [⟨2, 193, 2, 3782316, 4486000, 25851698454, 25729418881, 0⟩, ⟨2, 193, 2, 4486001, 4550000, 25851698454, 25729418881, 0⟩]
private def mask_g8_1_29 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_1_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_30, tailRank_63_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (158627, 16761235, 6443908, 2084389873)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_29 : checkProfileCanon true 29 8 1 ivs_g8_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_29) (ySt := yStLit)
    (pSt := pSt_g8_1_29) (mask := mask_g8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_30.symm)
    (by
      intro i hi
      simp only [mask_g8_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_181_63_30.symm)
    (by decide +kernel)

private def ivs_g7_1_30 : List AQInterval := [⟨8, 263, 3, 3917135, 4486000, 0, 0, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_30 : checkProfileCanon true 30 7 1 ivs_g7_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_30) (ySt := yStLit)
    (pSt := pSt_g7_1_30) (mask := mask_g7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_30 : List AQInterval := [⟨2, 192, 2, 3913387, 4486000, 21559348888, 21374385813, 0⟩, ⟨2, 192, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_30 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_1_30 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_30, tailRank_63_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_30 : Nat → Nat × Nat × Nat × Nat
  | 2 => (157573, 16570461, 6399857, 2049859779)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_30 : checkProfileCanon true 30 8 1 ivs_g8_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_30) (ySt := yStLit)
    (pSt := pSt_g8_1_30) (mask := mask_g8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_30.symm)
    (by
      intro i hi
      simp only [mask_g8_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_180_63_30.symm)
    (by decide +kernel)

private def ivs_g7_1_31 : List AQInterval := [⟨8, 265, 3, 4048206, 4486000, 0, 0, 0⟩, ⟨8, 265, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (367647, 53705162, 19297593, 9294206278)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_31 : checkProfileCanon true 31 7 1 ivs_g7_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_31) (ySt := yStLit)
    (pSt := pSt_g7_1_31) (mask := mask_g7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_31 : List AQInterval := [⟨2, 193, 2, 4044458, 4486000, 3098107343, 2970321044, 0⟩, ⟨2, 193, 2, 4486001, 4550000, 3098107343, 2970321044, 0⟩]
private def mask_g8_1_31 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_1_31 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_30, tailRank_63_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_31 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156519, 16380741, 6355806, 2015710179)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_31 : checkProfileCanon true 31 8 1 ivs_g8_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_31) (ySt := yStLit)
    (pSt := pSt_g8_1_31) (mask := mask_g8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_30.symm)
    (by
      intro i hi
      simp only [mask_g8_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_179_63_30.symm)
    (by decide +kernel)

private def ivs_g7_1_32 : List AQInterval := [⟨8, 268, 3, 4179277, 4486000, 0, 0, 0⟩, ⟨8, 268, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (365925, 53269496, 19204892, 9183982780)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_32 : checkProfileCanon true 32 7 1 ivs_g7_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_32) (ySt := yStLit)
    (pSt := pSt_g7_1_32) (mask := mask_g7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_32 : List AQInterval := [⟨2, 194, 2, 4175529, 4486000, 0, 0, 0⟩, ⟨2, 194, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_32 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_1_32 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_30, tailRank_63_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_32 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155465, 16192075, 6311755, 1981938965)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_32 : checkProfileCanon true 32 8 1 ivs_g8_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_32) (ySt := yStLit)
    (pSt := pSt_g8_1_32) (mask := mask_g8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_30.symm)
    (by
      intro i hi
      simp only [mask_g8_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_178_63_30.symm)
    (by decide +kernel)

private def ivs_g7_1_6 : List AQInterval := [⟨8, 243, 5, 771431, 1912118, 36560820242, 35585311195, 0⟩, ⟨8, 243, 5, 1912119, 1930016, 0, 0, 0⟩, ⟨8, 199, 1, 1930017, 4486000, 363583706520, 363395023536, 0⟩, ⟨8, 199, 1, 4486001, 4550000, 363583706520, 363395023536, 0⟩]
private def mask_g7_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_6 : checkProfileCanon true 6 7 1 ivs_g7_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_6) (ySt := yStLit)
    (pSt := pSt_g7_1_6) (mask := mask_g7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_81_42.symm)
    (by decide +kernel)

private def ivs_g7_1_7 : List AQInterval := [⟨8, 247, 5, 902502, 2058829, 15281685961, 14310400822, 0⟩, ⟨8, 247, 5, 2058830, 2074825, 0, 0, 0⟩, ⟨8, 200, 1, 2074826, 4486000, 356695706520, 356508390804, 0⟩, ⟨8, 200, 1, 4486001, 4550000, 356695706520, 356508390804, 0⟩]
private def mask_g7_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_7 : checkProfileCanon true 7 7 1 ivs_g7_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_7) (ySt := yStLit)
    (pSt := pSt_g7_1_7) (mask := mask_g7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_7 : List AQInterval := [⟨8, 233, 5, 898754, 996581, 0, 0, 0⟩, ⟨8, 233, 4, 996582, 2001745, 77274978648, 76485038186, 0⟩, ⟨8, 218, 2, 2001746, 4112474, 210796682585, 210367538754, 0⟩, ⟨8, 218, 2, 4112475, 4126493, 0, 0, 0⟩, ⟨8, 174, 0, 4126494, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_7 : checkProfileCanon true 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_7) (ySt := yStLit)
    (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_8 : List AQInterval := [⟨8, 251, 5, 1033573, 2154201, 0, 0, 0⟩, ⟨8, 251, 4, 2154202, 2157993, 0, 0, 0⟩, ⟨8, 218, 2, 2157994, 4486000, 196911964739, 196485577024, 0⟩, ⟨8, 218, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_8 : checkProfileCanon true 8 7 1 ivs_g7_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_8) (ySt := yStLit)
    (pSt := pSt_g7_1_8) (mask := mask_g7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_8 : List AQInterval := [⟨8, 241, 4, 1029825, 2268313, 69847317675, 69058851603, 0⟩, ⟨8, 241, 4, 2268314, 2315716, 0, 0, 0⟩, ⟨8, 203, 1, 2315717, 4486000, 336217702472, 336032844583, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 336217702472, 336032844583, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_8 : checkProfileCanon true 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_8) (ySt := yStLit)
    (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_9 : List AQInterval := [⟨8, 248, 5, 1164644, 1933968, 0, 0, 0⟩, ⟨8, 247, 5, 1933969, 1937351, 0, 0, 0⟩, ⟨8, 248, 4, 1937352, 1959786, 0, 0, 0⟩, ⟨8, 254, 4, 1959787, 3318404, 11162003295, 10385186258, 0⟩, ⟨8, 254, 4, 3318405, 3325406, 0, 0, 0⟩, ⟨8, 174, 0, 3325407, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_9 : checkProfileCanon true 9 7 1 ivs_g7_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_9) (ySt := yStLit)
    (pSt := pSt_g7_1_9) (mask := mask_g7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_9 : List AQInterval := [⟨8, 245, 4, 1160896, 2500170, 46722511962, 45938636164, 0⟩, ⟨8, 245, 4, 2500171, 2515954, 0, 0, 0⟩, ⟨8, 202, 1, 2515955, 4486000, 311179848554, 311068919032, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 311179848554, 311068919032, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_42, tailRank_80_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_9 : checkProfileCanon true 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_9) (ySt := yStLit)
    (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_42.symm)
    (by
      intro i hi
      simp only [mask_g8_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_80_42.symm)
    (by decide +kernel)

private def ivs_g7_1_33 : List AQInterval := [⟨8, 280, 3, 4310348, 4550000, 0, 0, 0⟩]
private def mask_g7_1_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_1_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_42, tailRank_81_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_1_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364203, 52835552, 19112191, 9074628892)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g7_1_33 : checkProfileCanon true 33 7 1 ivs_g7_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_1_33) (ySt := yStLit)
    (pSt := pSt_g7_1_33) (mask := mask_g7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_42.symm)
    (by
      intro i hi
      simp only [mask_g7_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_81_42.symm)
    (by decide +kernel)

private def ivs_g8_1_33 : List AQInterval := [⟨2, 202, 2, 4306600, 4550000, 0, 0, 0⟩]
private def mask_g8_1_33 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_1_33 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_30, tailRank_63_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_1_33 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154411, 16004463, 6267704, 1948544029)
  | _ => (0, 0, 0, 0)
theorem standard_H3_g8_1_33 : checkProfileCanon true 33 8 1 ivs_g8_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1_33) (ySt := yStLit)
    (pSt := pSt_g8_1_33) (mask := mask_g8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_30.symm)
    (by
      intro i hi
      simp only [mask_g8_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_177_63_30.symm)
    (by decide +kernel)

theorem groupHi_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g7_1_6, standard_H3_g7_1_6⟩
  | 7 => exact ⟨ivs_g7_1_7, standard_H3_g7_1_7⟩
  | 8 => exact ⟨ivs_g7_1_8, standard_H3_g7_1_8⟩
  | 9 => exact ⟨ivs_g7_1_9, standard_H3_g7_1_9⟩
  | 10 => exact ⟨ivs_g7_1_10, standard_H3_g7_1_10⟩
  | 11 => exact ⟨ivs_g7_1_11, standard_H3_g7_1_11⟩
  | 12 => exact ⟨ivs_g7_1_12, standard_H3_g7_1_12⟩
  | 13 => exact ⟨ivs_g7_1_13, standard_H3_g7_1_13⟩
  | 14 => exact ⟨ivs_g7_1_14, standard_H3_g7_1_14⟩
  | 15 => exact ⟨ivs_g7_1_15, standard_H3_g7_1_15⟩
  | 16 => exact ⟨ivs_g7_1_16, standard_H3_g7_1_16⟩
  | 17 => exact ⟨ivs_g7_1_17, standard_H3_g7_1_17⟩
  | 18 => exact ⟨ivs_g7_1_18, standard_H3_g7_1_18⟩
  | 19 => exact ⟨ivs_g7_1_19, standard_H3_g7_1_19⟩
  | 20 => exact ⟨ivs_g7_1_20, standard_H3_g7_1_20⟩
  | 21 => exact ⟨ivs_g7_1_21, standard_H3_g7_1_21⟩
  | 22 => exact ⟨ivs_g7_1_22, standard_H3_g7_1_22⟩
  | 23 => exact ⟨ivs_g7_1_23, standard_H3_g7_1_23⟩
  | 24 => exact ⟨ivs_g7_1_24, standard_H3_g7_1_24⟩
  | 25 => exact ⟨ivs_g7_1_25, standard_H3_g7_1_25⟩
  | 26 => exact ⟨ivs_g7_1_26, standard_H3_g7_1_26⟩
  | 27 => exact ⟨ivs_g7_1_27, standard_H3_g7_1_27⟩
  | 28 => exact ⟨ivs_g7_1_28, standard_H3_g7_1_28⟩
  | 29 => exact ⟨ivs_g7_1_29, standard_H3_g7_1_29⟩
  | 30 => exact ⟨ivs_g7_1_30, standard_H3_g7_1_30⟩
  | 31 => exact ⟨ivs_g7_1_31, standard_H3_g7_1_31⟩
  | 32 => exact ⟨ivs_g7_1_32, standard_H3_g7_1_32⟩
  | 33 => exact ⟨ivs_g7_1_33, standard_H3_g7_1_33⟩
  | _ + 34 => omega

theorem groupHi_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, standard_H3_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, standard_H3_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, standard_H3_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, standard_H3_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, standard_H3_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, standard_H3_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, standard_H3_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, standard_H3_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, standard_H3_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, standard_H3_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, standard_H3_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, standard_H3_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, standard_H3_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, standard_H3_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, standard_H3_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, standard_H3_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, standard_H3_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, standard_H3_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, standard_H3_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, standard_H3_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, standard_H3_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, standard_H3_g8_1_28⟩
  | 29 => exact ⟨ivs_g8_1_29, standard_H3_g8_1_29⟩
  | 30 => exact ⟨ivs_g8_1_30, standard_H3_g8_1_30⟩
  | 31 => exact ⟨ivs_g8_1_31, standard_H3_g8_1_31⟩
  | 32 => exact ⟨ivs_g8_1_32, standard_H3_g8_1_32⟩
  | 33 => exact ⟨ivs_g8_1_33, standard_H3_g8_1_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
