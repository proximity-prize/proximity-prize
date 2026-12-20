import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank1
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank3
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g7_3_10 : List AQInterval := [⟨8, 249, 5, 1295715, 1600982, 0, 0, 0⟩, ⟨8, 241, 4, 1600983, 1615193, 82646676740, 82104936892, 0⟩, ⟨8, 242, 4, 1615194, 2636991, 58333526390, 57547345806, 0⟩, ⟨8, 243, 4, 2636992, 2668796, 0, 0, 0⟩, ⟨8, 186, 0, 2668797, 4486000, 452886000000, 452796102129, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 452886000000, 452796102129, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_10 : checkProfileCanon true 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_10) (ySt := yStLit)
    (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_10 : List AQInterval := [⟨8, 249, 4, 1291967, 2667048, 30709909022, 29929211726, 0⟩, ⟨8, 249, 4, 2667049, 2681478, 0, 0, 0⟩, ⟨8, 202, 1, 2681479, 4486000, 314741708544, 314563524225, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 314741708544, 314563524225, 0⟩]
private def mask_g8_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_10 : checkProfileCanon true 10 8 3 ivs_g8_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_10) (ySt := yStLit)
    (pSt := pSt_g8_3_10) (mask := mask_g8_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_11 : List AQInterval := [⟨13, 274, 5, 1426786, 2420843, 0, 0, 0⟩, ⟨13, 274, 4, 2420844, 2432595, 0, 0, 0⟩, ⟨13, 254, 3, 2432596, 3947482, 261512856298, 260806723259, 0⟩, ⟨13, 254, 3, 3947483, 3955312, 0, 0, 0⟩, ⟨13, 186, 0, 3955313, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_3_11 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_11 : Nat → Nat × Nat × Nat × Nat
  | 13 => (475969, 78698680, 26526139, 15509093370)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_11 : checkProfileCanon true 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_11) (ySt := yStLit)
    (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_289_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_11 : List AQInterval := [⟨8, 252, 4, 1423038, 2812503, 12575921262, 11798823562, 0⟩, ⟨8, 252, 4, 2812504, 2825178, 0, 0, 0⟩, ⟨8, 203, 1, 2825179, 4486000, 308017708544, 307840858939, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 308017708544, 307840858939, 0⟩]
private def mask_g8_3_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_11 : checkProfileCanon true 11 8 3 ivs_g8_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_11) (ySt := yStLit)
    (pSt := pSt_g8_3_11) (mask := mask_g8_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_12 : List AQInterval := [⟨13, 267, 5, 1557857, 2060822, 0, 0, 0⟩, ⟨13, 267, 4, 2060823, 2085940, 155458430030, 154819722535, 0⟩, ⟨13, 267, 4, 2085941, 3263179, 93121682656, 92205536478, 0⟩, ⟨13, 267, 4, 3263180, 3272371, 0, 0, 0⟩, ⟨13, 191, 0, 3272372, 4486000, 1002040000000, 1001940547530, 0⟩, ⟨13, 191, 0, 4486001, 4550000, 1002040000000, 1001940547530, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_3_12 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_12 : Nat → Nat × Nat × Nat × Nat
  | 13 => (474042, 78141777, 26416218, 15348148403)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_12 : checkProfileCanon true 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_12) (ySt := yStLit)
    (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_288_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_12 : List AQInterval := [⟨8, 256, 4, 1554109, 2920000, 2788081941, 2012927127, 0⟩, ⟨8, 256, 4, 2920001, 2936743, 496434852, 0, 0⟩, ⟨8, 256, 3, 2936744, 2941251, 496434852, 0, 0⟩, ⟨8, 205, 1, 2941252, 4486000, 303969706520, 303792856915, 0⟩, ⟨8, 205, 1, 4486001, 4550000, 303969706520, 303792856915, 0⟩]
private def mask_g8_3_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_12 : checkProfileCanon true 12 8 3 ivs_g8_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_12) (ySt := yStLit)
    (pSt := pSt_g8_3_12) (mask := mask_g8_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_13 : List AQInterval := [⟨3, 239, 4, 1688928, 2206314, 0, 0, 0⟩, ⟨3, 240, 4, 2206315, 2240705, 0, 0, 0⟩, ⟨3, 241, 4, 2240706, 2273039, 0, 0, 0⟩, ⟨3, 242, 4, 2273040, 2303281, 0, 0, 0⟩, ⟨3, 236, 3, 2303282, 2658906, 67563254218, 65457393794, 0⟩, ⟨8, 250, 3, 2658907, 4361807, 79648162829, 79051401634, 0⟩, ⟨8, 250, 3, 4361808, 4375670, 0, 0, 0⟩, ⟨8, 174, 0, 4375671, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 3) || (i == 8)
private def pTbl_g7_3_13 : Nat → BTree Nat × BTree Nat
  | 3 => (baseRank_71_39, tailRank_71_39)
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_13 : Nat → Nat × Nat × Nat × Nat
  | 3 => (301698, 44578932, 13934496, 7910182122)
  | 8 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_13 : checkProfileCanon true 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_13) (ySt := yStLit)
    (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_71_39.symm
      · exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_261_71_39.symm
      · exact groupStats_271_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_13 : List AQInterval := [⟨8, 258, 4, 1685180, 2849919, 0, 0, 0⟩, ⟨8, 258, 3, 2849920, 2863704, 65926980720, 65509239852, 0⟩, ⟨8, 222, 2, 2863705, 4486000, 123874689861, 123462800046, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_13 : checkProfileCanon true 13 8 3 ivs_g8_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_13) (ySt := yStLit)
    (pSt := pSt_g8_3_13) (mask := mask_g8_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_14 : List AQInterval := [⟨8, 255, 4, 1819999, 2947132, 51102289320, 50317544136, 0⟩, ⟨8, 255, 4, 2947133, 2975314, 0, 0, 0⟩, ⟨8, 221, 2, 2975315, 4486000, 142504166548, 142088578782, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_14 : checkProfileCanon true 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_14) (ySt := yStLit)
    (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_14 : List AQInterval := [⟨8, 253, 4, 1816251, 2408489, 0, 0, 0⟩, ⟨8, 246, 3, 2408490, 2436263, 83911016556, 83503932756, 0⟩, ⟨8, 247, 3, 2436264, 3964849, 64903897200, 64310062742, 0⟩, ⟨8, 247, 3, 3964850, 3978698, 0, 0, 0⟩, ⟨8, 174, 0, 3978699, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_14 : checkProfileCanon true 14 8 3 ivs_g8_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_14) (ySt := yStLit)
    (pSt := pSt_g8_3_14) (mask := mask_g8_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_15 : List AQInterval := [⟨8, 259, 4, 1951070, 3152299, 30015995801, 29235436247, 0⟩, ⟨8, 259, 4, 3152300, 3173257, 0, 0, 0⟩, ⟨8, 221, 2, 3173258, 4486000, 119329823584, 118918835924, 0⟩, ⟨8, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_15 : checkProfileCanon true 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_15) (ySt := yStLit)
    (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_15 : List AQInterval := [⟨13, 276, 4, 1947322, 3263062, 16757923059, 15849355984, 0⟩, ⟨13, 276, 4, 3263063, 3291181, 0, 0, 0⟩, ⟨13, 235, 2, 3291182, 4486000, 283904289179, 283422659752, 0⟩, ⟨13, 235, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_15 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_3_15 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_15 : Nat → Nat × Nat × Nat × Nat
  | 13 => (459241, 74902490, 25310735, 14558147160)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_15 : checkProfileCanon true 15 8 3 ivs_g8_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_15) (ySt := yStLit)
    (pSt := pSt_g8_3_15) (mask := mask_g8_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_16 : List AQInterval := [⟨8, 263, 4, 2082141, 3315122, 14240277136, 13462849062, 0⟩, ⟨8, 263, 4, 3315123, 3333630, 0, 0, 0⟩, ⟨8, 222, 2, 3333631, 4486000, 114424569880, 114014555913, 0⟩, ⟨8, 222, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_16 : checkProfileCanon true 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_16) (ySt := yStLit)
    (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_16 : List AQInterval := [⟨13, 280, 4, 2078393, 3306915, 2242434221, 1335307808, 0⟩, ⟨13, 280, 4, 3306916, 3315762, 0, 0, 0⟩, ⟨13, 281, 4, 3315763, 3322748, 0, 0, 0⟩, ⟨13, 279, 3, 3322749, 3324078, 142462806039, 141974663970, 0⟩, ⟨13, 237, 2, 3324079, 4486000, 335699400002, 335212629912, 0⟩, ⟨13, 237, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_3_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457355, 74364980, 25204340, 14404956810)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_16 : checkProfileCanon true 16 8 3 ivs_g8_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_16) (ySt := yStLit)
    (pSt := pSt_g8_3_16) (mask := mask_g8_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_17 : List AQInterval := [⟨8, 267, 4, 2213212, 3445290, 2072834782, 1297821945, 0⟩, ⟨8, 267, 4, 3445291, 3454273, 158280357, 0, 0⟩, ⟨8, 267, 3, 3454274, 3458875, 158280357, 0, 0⟩, ⟨8, 223, 2, 3458876, 4486000, 113530519321, 113120682823, 0⟩, ⟨8, 223, 2, 4486001, 4550000, 113530519321, 113120682823, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_17 : checkProfileCanon true 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_17) (ySt := yStLit)
    (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_17 : List AQInterval := [⟨13, 275, 4, 2209464, 3064838, 0, 0, 0⟩, ⟨13, 272, 3, 3064839, 3084450, 157818832453, 157339652659, 0⟩, ⟨13, 264, 3, 3084451, 4486000, 0, 0, 0⟩, ⟨13, 282, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g8_3_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455469, 73829356, 25097945, 14252839594)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_17 : checkProfileCanon true 17 8 3 ivs_g8_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_17) (ySt := yStLit)
    (pSt := pSt_g8_3_17) (mask := mask_g8_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_18 : List AQInterval := [⟨8, 269, 4, 2344283, 3357278, 0, 0, 0⟩, ⟨8, 266, 3, 3357279, 3373741, 66986986656, 66571391970, 0⟩, ⟨8, 225, 2, 3373742, 4486000, 150896895591, 150479641868, 0⟩, ⟨8, 225, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_18 : checkProfileCanon true 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_18) (ySt := yStLit)
    (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_18 : List AQInterval := [⟨12, 289, 4, 2340535, 2734718, 55365345792, 54306129942, 0⟩, ⟨13, 257, 3, 2734719, 3739916, 176601080848, 175903375303, 0⟩, ⟨13, 258, 3, 3739917, 3798150, 0, 0, 0⟩, ⟨13, 238, 2, 3798151, 4486000, 244921082263, 244443321920, 0⟩, ⟨13, 238, 2, 4486001, 4550000, 244921082263, 244443321920, 0⟩]
private def mask_g8_3_18 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g8_3_18 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_44, tailRank_92_44)
  | 13 => (baseRank_85_40, tailRank_85_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_18 : Nat → Nat × Nat × Nat × Nat
  | 12 => (533610, 88439610, 31799010, 17360032620)
  | 13 => (453583, 73295618, 24991550, 14101791740)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_18 : checkProfileCanon true 18 8 3 ivs_g8_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_18) (ySt := yStLit)
    (pSt := pSt_g8_3_18) (mask := mask_g8_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_92_44.symm
      · exact rank_eq_85_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_287_92_44.symm
      · exact groupStats_282_85_40.symm)
    (by decide +kernel)

private def ivs_g7_3_19 : List AQInterval := [⟨13, 285, 4, 2475354, 2866117, 73489715608, 72575517903, 0⟩, ⟨8, 249, 3, 2866118, 4079924, 72407965963, 71812641948, 0⟩, ⟨8, 249, 3, 4079925, 4098020, 0, 0, 0⟩, ⟨8, 186, 0, 4098021, 4486000, 425334000000, 425249571201, 0⟩, ⟨8, 186, 0, 4486001, 4550000, 425334000000, 425249571201, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g7_3_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388311, 59067470, 20410005, 10685971450)
  | 13 => (460553, 74297412, 25646771, 14252450422)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_19 : checkProfileCanon true 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_19) (ySt := yStLit)
    (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_81_40.symm
      · exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_81_40.symm
      · exact groupStats_281_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_19 : List AQInterval := [⟨12, 292, 4, 2471606, 3665116, 4967113050, 3912899224, 0⟩, ⟨12, 292, 4, 3665117, 3688187, 0, 0, 0⟩, ⟨12, 293, 4, 3688188, 3697028, 0, 0, 0⟩, ⟨12, 243, 2, 3697029, 4486000, 433513446777, 432943560148, 0⟩, ⟨12, 243, 2, 4486001, 4550000, 246779261280, 246461496525, 0⟩]
private def mask_g8_3_19 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_3_19 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_44, tailRank_92_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_19 : Nat → Nat × Nat × Nat × Nat
  | 12 => (531405, 87806775, 31664250, 17178408975)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_19 : checkProfileCanon true 19 8 3 ivs_g8_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_19) (ySt := yStLit)
    (pSt := pSt_g8_3_19) (mask := mask_g8_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_44.symm)
    (by
      intro i hi
      simp only [mask_g8_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_92_44.symm)
    (by decide +kernel)

private def ivs_g7_3_20 : List AQInterval := [⟨13, 288, 4, 2606425, 3788342, 10094091587, 9186185897, 0⟩, ⟨13, 288, 4, 3788343, 3812128, 0, 0, 0⟩, ⟨13, 240, 2, 3812129, 4486000, 364739322312, 364434079731, 0⟩, ⟨13, 240, 2, 4486001, 4550000, 364739322312, 364434079731, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_3_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_20 : checkProfileCanon true 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_20) (ySt := yStLit)
    (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_20 : List AQInterval := [⟨12, 286, 4, 2602677, 3365350, 0, 0, 0⟩, ⟨12, 285, 4, 3365351, 3365687, 0, 0, 0⟩, ⟨12, 281, 3, 3365688, 3403116, 227178633195, 226613463995, 0⟩, ⟨12, 268, 3, 3403117, 4486000, 0, 0, 0⟩, ⟨12, 284, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_20 (i : Nat) : Bool := (i == 12)
private def pTbl_g8_3_20 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_92_44, tailRank_92_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_20 : Nat → Nat × Nat × Nat × Nat
  | 12 => (529200, 87176145, 31529490, 16998048795)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_20 : checkProfileCanon true 20 8 3 ivs_g8_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_20) (ySt := yStLit)
    (pSt := pSt_g8_3_20) (mask := mask_g8_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_92_44.symm)
    (by
      intro i hi
      simp only [mask_g8_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_285_92_44.symm)
    (by decide +kernel)

private def ivs_g7_3_21 : List AQInterval := [⟨13, 290, 4, 2737496, 3729513, 0, 0, 0⟩, ⟨13, 284, 3, 3729514, 3747762, 167138812618, 166650833319, 0⟩, ⟨13, 264, 3, 3747763, 4486000, 0, 0, 0⟩, ⟨13, 280, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g7_3_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (456699, 73216365, 25426929, 13949215775)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_21 : checkProfileCanon true 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_21) (ySt := yStLit)
    (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_21 : List AQInterval := [⟨9, 278, 4, 2733748, 2877570, 0, 0, 0⟩, ⟨9, 279, 4, 2877571, 3007145, 0, 0, 0⟩, ⟨9, 280, 4, 3007146, 3122121, 0, 0, 0⟩, ⟨9, 263, 3, 3122122, 3986497, 238866664855, 238312904641, 0⟩, ⟨8, 227, 2, 3986498, 4486000, 62749323962, 62349567532, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 62749323962, 62349567532, 0⟩]
private def mask_g8_3_21 (i : Nat) : Bool := (i == 8) || (i == 9)
private def pTbl_g8_3_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | 9 => (baseRank_96_46, tailRank_96_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376544, 56811076, 19550440, 10198364764)
  | 9 => (560898, 91787522, 34816096, 17691752032)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_21 : checkProfileCanon true 21 8 3 ivs_g8_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_21) (ySt := yStLit)
    (pSt := pSt_g8_3_21) (mask := mask_g8_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_80_40.symm
      · exact rank_eq_96_46.symm)
    (by
      intro i hi
      simp only [mask_g8_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_263_80_40.symm
      · exact groupStats_281_96_46.symm)
    (by decide +kernel)

private def ivs_g7_3_22 : List AQInterval := [⟨12, 299, 4, 2868567, 3303307, 60742103182, 59983037594, 0⟩, ⟨13, 266, 3, 3303308, 4486000, 90855451790, 90166256499, 0⟩, ⟨13, 266, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 12) || (i == 13)
private def pTbl_g7_3_22 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_44, tailRank_93_44)
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_22 : Nat → Nat × Nat × Nat × Nat
  | 12 => (534375, 87614250, 32151375, 16977092250)
  | 13 => (454772, 72678732, 25317008, 13799216168)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_22 : checkProfileCanon true 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_22) (ySt := yStLit)
    (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_93_44.symm
      · exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_283_93_44.symm
      · exact groupStats_278_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_22 : List AQInterval := [⟨8, 260, 3, 2864819, 4294223, 47493983441, 46903604851, 0⟩, ⟨8, 260, 3, 4294224, 4329626, 0, 0, 0⟩, ⟨8, 228, 2, 4329627, 4486000, 48815459592, 48591227640, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 48815459592, 48591227640, 0⟩]
private def mask_g8_3_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_22 : checkProfileCanon true 22 8 3 ivs_g8_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_22) (ySt := yStLit)
    (pSt := pSt_g8_3_22) (mask := mask_g8_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_23 : List AQInterval := [⟨12, 302, 4, 2999638, 4225494, 0, 0, 0⟩, ⟨12, 303, 4, 4225495, 4232086, 0, 0, 0⟩, ⟨12, 246, 2, 4232087, 4486000, 396467224992, 396120197367, 0⟩, ⟨12, 246, 2, 4486001, 4550000, 396467224992, 396120197367, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_3_23 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_44, tailRank_93_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_23 : Nat → Nat × Nat × Nat × Nat
  | 12 => (532125, 86977500, 32012430, 16796892000)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_23 : checkProfileCanon true 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_23) (ySt := yStLit)
    (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_44.symm)
    (by
      intro i hi
      simp only [mask_g7_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_282_93_44.symm)
    (by decide +kernel)

private def ivs_g8_3_23 : List AQInterval := [⟨8, 262, 3, 2995890, 4486000, 26530751404, 25944534015, 0⟩, ⟨8, 262, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_23 : checkProfileCanon true 23 8 3 ivs_g8_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_23) (ySt := yStLit)
    (pSt := pSt_g8_3_23) (mask := mask_g8_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_24 : List AQInterval := [⟨12, 301, 4, 3130709, 4055892, 0, 0, 0⟩, ⟨12, 295, 3, 4055893, 4075169, 191046618172, 190479070942, 0⟩, ⟨12, 269, 3, 4075170, 4486000, 0, 0, 0⟩, ⟨12, 283, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 12)
private def pTbl_g7_3_24 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_93_44, tailRank_93_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_24 : Nat → Nat × Nat × Nat × Nat
  | 12 => (529875, 86343000, 31873485, 16617963000)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_24 : checkProfileCanon true 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_24) (ySt := yStLit)
    (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_93_44.symm)
    (by
      intro i hi
      simp only [mask_g7_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_93_44.symm)
    (by decide +kernel)

private def ivs_g8_3_24 : List AQInterval := [⟨8, 260, 3, 3126961, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_24 : checkProfileCanon true 24 8 3 ivs_g8_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_24) (ySt := yStLit)
    (pSt := pSt_g8_3_24) (mask := mask_g8_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_25 : List AQInterval := [⟨0, 169, 2, 3261780, 4083874, 44239679, 0, 0⟩, ⟨0, 170, 2, 4083875, 4141944, 0, 0, 0⟩, ⟨0, 171, 2, 4141945, 4150990, 137174730, 29155199, 0⟩, ⟨13, 266, 3, 4150991, 4318729, 83998573951, 83209886711, 0⟩, ⟨0, 144, 1, 4318730, 4486000, 64623919556, 64585569356, 0⟩, ⟨0, 144, 1, 4486001, 4550000, 64623919556, 64585569356, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 0) || (i == 13)
private def pTbl_g7_3_25 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_51_22, tailRank_51_22)
  | 13 => (baseRank_86_40, tailRank_86_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_25 : Nat → Nat × Nat × Nat × Nat
  | 0 => (90045, 8085535, 2940458, 859154075)
  | 13 => (448991, 71077395, 24987245, 13355641965)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_25 : checkProfileCanon true 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_25) (ySt := yStLit)
    (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_51_22.symm
      · exact rank_eq_86_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_155_51_22.symm
      · exact groupStats_275_86_40.symm)
    (by decide +kernel)

private def ivs_g8_3_25 : List AQInterval := [⟨8, 262, 3, 3258032, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_25 : checkProfileCanon true 25 8 3 ivs_g8_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_25) (ySt := yStLit)
    (pSt := pSt_g8_3_25) (mask := mask_g8_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_26 : List AQInterval := [⟨8, 260, 3, 3392851, 4486000, 40065748038, 39476843952, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_26 : checkProfileCanon true 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_26) (ySt := yStLit)
    (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_26 : List AQInterval := [⟨8, 263, 3, 3389103, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_26 : checkProfileCanon true 26 8 3 ivs_g8_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_26) (ySt := yStLit)
    (pSt := pSt_g8_3_26) (mask := mask_g8_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_27 : List AQInterval := [⟨8, 260, 3, 3523922, 4486000, 26895015852, 26308726157, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_27 : checkProfileCanon true 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_27) (ySt := yStLit)
    (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_27 : List AQInterval := [⟨8, 265, 3, 3520174, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_27 : checkProfileCanon true 27 8 3 ivs_g8_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_27) (ySt := yStLit)
    (pSt := pSt_g8_3_27) (mask := mask_g8_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_28 : List AQInterval := [⟨8, 260, 3, 3654993, 4486000, 13382788872, 12799181354, 0⟩, ⟨8, 260, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_28 : checkProfileCanon true 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_28) (ySt := yStLit)
    (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_28 : List AQInterval := [⟨8, 269, 3, 3651245, 4486000, 0, 0, 0⟩, ⟨8, 270, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364777, 53751656, 18924780, 9402868496)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_28 : checkProfileCanon true 28 8 3 ivs_g8_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_28) (ySt := yStLit)
    (pSt := pSt_g8_3_28) (mask := mask_g8_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_29 : List AQInterval := [⟨8, 261, 3, 3786064, 4486000, 0, 0, 0⟩, ⟨8, 269, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_29 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_29 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_29 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_29 : checkProfileCanon true 29 7 3 ivs_g7_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_29) (ySt := yStLit)
    (pSt := pSt_g7_3_29) (mask := mask_g7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_255_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_29 : List AQInterval := [⟨2, 192, 2, 3782316, 4486000, 12191701030, 12071799884, 0⟩, ⟨2, 192, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_29 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_3_29 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_28, tailRank_63_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_29 : Nat → Nat × Nat × Nat × Nat
  | 2 => (157122, 16601340, 6352276, 2064559938)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_29 : checkProfileCanon true 29 8 3 ivs_g8_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_29) (ySt := yStLit)
    (pSt := pSt_g8_3_29) (mask := mask_g8_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_28.symm)
    (by
      intro i hi
      simp only [mask_g8_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_181_63_28.symm)
    (by decide +kernel)

private def ivs_g7_3_30 : List AQInterval := [⟨8, 263, 3, 3917135, 4486000, 0, 0, 0⟩, ⟨8, 263, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369369, 54142550, 19390294, 9405302830)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_30 : checkProfileCanon true 30 7 3 ivs_g7_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_30) (ySt := yStLit)
    (pSt := pSt_g7_3_30) (mask := mask_g7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_30 : List AQInterval := [⟨2, 192, 2, 3913387, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_30 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_3_30 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_28, tailRank_63_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_30 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156078, 16412376, 6308834, 2030357454)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_30 : checkProfileCanon true 30 8 3 ivs_g8_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_30) (ySt := yStLit)
    (pSt := pSt_g8_3_30) (mask := mask_g8_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_28.symm)
    (by
      intro i hi
      simp only [mask_g8_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_180_63_28.symm)
    (by decide +kernel)

private def ivs_g7_3_31 : List AQInterval := [⟨8, 265, 3, 4048206, 4486000, 0, 0, 0⟩, ⟨8, 265, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (367647, 53705162, 19297593, 9294206278)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_31 : checkProfileCanon true 31 7 3 ivs_g7_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_31) (ySt := yStLit)
    (pSt := pSt_g7_3_31) (mask := mask_g7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_31 : List AQInterval := [⟨2, 193, 2, 4044458, 4486000, 0, 0, 0⟩, ⟨2, 198, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_31 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_3_31 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_28, tailRank_63_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_31 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155034, 16224456, 6265392, 1996531854)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_31 : checkProfileCanon true 31 8 3 ivs_g8_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_31) (ySt := yStLit)
    (pSt := pSt_g8_3_31) (mask := mask_g8_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_28.symm)
    (by
      intro i hi
      simp only [mask_g8_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_179_63_28.symm)
    (by decide +kernel)

private def ivs_g7_3_32 : List AQInterval := [⟨8, 268, 3, 4179277, 4486000, 0, 0, 0⟩, ⟨8, 268, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (365925, 53269496, 19204892, 9183982780)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_32 : checkProfileCanon true 32 7 3 ivs_g7_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_32) (ySt := yStLit)
    (pSt := pSt_g7_3_32) (mask := mask_g7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_32 : List AQInterval := [⟨2, 194, 2, 4175529, 4486000, 0, 0, 0⟩, ⟨2, 201, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_32 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_3_32 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_28, tailRank_63_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_32 : Nat → Nat × Nat × Nat × Nat
  | 2 => (153990, 16037580, 6221950, 1963081050)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_32 : checkProfileCanon true 32 8 3 ivs_g8_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_32) (ySt := yStLit)
    (pSt := pSt_g8_3_32) (mask := mask_g8_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_28.symm)
    (by
      intro i hi
      simp only [mask_g8_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_178_63_28.symm)
    (by decide +kernel)

private def ivs_g7_3_4 : List AQInterval := [⟨8, 231, 5, 509289, 1467571, 82010353798, 81025823019, 0⟩, ⟨8, 231, 5, 1467572, 1524630, 0, 0, 0⟩, ⟨8, 214, 2, 1524631, 3969904, 275058875636, 274616975759, 0⟩, ⟨8, 214, 2, 3969905, 3984080, 0, 0, 0⟩, ⟨8, 174, 0, 3984081, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414141, 66119060, 21800520, 12611537680)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_4 : checkProfileCanon true 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_4) (ySt := yStLit)
    (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_81_40.symm)
    (by decide +kernel)

private def ivs_g7_3_5 : List AQInterval := [⟨8, 238, 5, 640360, 1736212, 57373457051, 56393816696, 0⟩, ⟨8, 238, 5, 1736213, 1757434, 0, 0, 0⟩, ⟨8, 199, 1, 1757435, 4486000, 373311704496, 373120286976, 0⟩, ⟨8, 199, 1, 4486001, 4550000, 373311704496, 373120286976, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_5 : checkProfileCanon true 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_5) (ySt := yStLit)
    (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_5 : List AQInterval := [⟨8, 232, 5, 636612, 1133020, 0, 0, 0⟩, ⟨8, 232, 4, 1133021, 1144835, 59070684740, 58536800728, 0⟩, ⟨8, 237, 4, 1144836, 2405837, 49579768158, 48795325195, 0⟩, ⟨8, 237, 4, 2405838, 2425028, 0, 0, 0⟩, ⟨8, 174, 0, 2425029, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403440, 64113340, 20980520, 12181500980)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_5 : checkProfileCanon true 5 8 3 ivs_g8_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_5) (ySt := yStLit)
    (pSt := pSt_g8_3_5) (mask := mask_g8_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_6 : List AQInterval := [⟨8, 243, 5, 771431, 1912118, 36560820242, 35585311195, 0⟩, ⟨8, 243, 5, 1912119, 1930016, 0, 0, 0⟩, ⟨8, 199, 1, 1930017, 4486000, 363583706520, 363395023536, 0⟩, ⟨8, 199, 1, 4486001, 4550000, 363583706520, 363395023536, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_6 : checkProfileCanon true 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_6) (ySt := yStLit)
    (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_6 : List AQInterval := [⟨8, 236, 5, 767683, 1048882, 0, 0, 0⟩, ⟨8, 235, 4, 1048883, 1056818, 81596629138, 81036199721, 0⟩, ⟨8, 235, 4, 1056819, 2238174, 60626915049, 59840279227, 0⟩, ⟨8, 235, 4, 2238175, 2250821, 0, 0, 0⟩, ⟨8, 184, 0, 2250822, 4486000, 443784000000, 443695908876, 0⟩, ⟨8, 184, 0, 4486001, 4550000, 443784000000, 443695908876, 0⟩]
private def mask_g8_3_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401759, 63644341, 20891140, 12050650259)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_6 : checkProfileCanon true 6 8 3 ivs_g8_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_6) (ySt := yStLit)
    (pSt := pSt_g8_3_6) (mask := mask_g8_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_7 : List AQInterval := [⟨8, 247, 5, 902502, 2058829, 15281685961, 14310400822, 0⟩, ⟨8, 247, 5, 2058830, 2074825, 0, 0, 0⟩, ⟨8, 200, 1, 2074826, 4486000, 356695706520, 356508390804, 0⟩, ⟨8, 200, 1, 4486001, 4550000, 356695706520, 356508390804, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_7 : checkProfileCanon true 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_7) (ySt := yStLit)
    (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_7 : List AQInterval := [⟨8, 233, 5, 898754, 996581, 0, 0, 0⟩, ⟨8, 233, 4, 996582, 2001745, 77274978648, 76485038186, 0⟩, ⟨8, 218, 2, 2001746, 4112474, 210796682585, 210367538754, 0⟩, ⟨8, 218, 2, 4112475, 4126493, 0, 0, 0⟩, ⟨8, 174, 0, 4126494, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g8_3_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_7 : checkProfileCanon true 7 8 3 ivs_g8_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_7) (ySt := yStLit)
    (pSt := pSt_g8_3_7) (mask := mask_g8_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_8 : List AQInterval := [⟨8, 251, 5, 1033573, 2154201, 0, 0, 0⟩, ⟨8, 251, 4, 2154202, 2157993, 0, 0, 0⟩, ⟨8, 218, 2, 2157994, 4486000, 196911964739, 196485577024, 0⟩, ⟨8, 218, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_8 : checkProfileCanon true 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_8) (ySt := yStLit)
    (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_8 : List AQInterval := [⟨8, 241, 4, 1029825, 2268313, 69847317675, 69058851603, 0⟩, ⟨8, 241, 4, 2268314, 2315716, 0, 0, 0⟩, ⟨8, 203, 1, 2315717, 4486000, 336217702472, 336032844583, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 336217702472, 336032844583, 0⟩]
private def mask_g8_3_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_8 : checkProfileCanon true 8 8 3 ivs_g8_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_8) (ySt := yStLit)
    (pSt := pSt_g8_3_8) (mask := mask_g8_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_9 : List AQInterval := [⟨8, 248, 5, 1164644, 1933968, 0, 0, 0⟩, ⟨8, 247, 5, 1933969, 1937351, 0, 0, 0⟩, ⟨8, 248, 4, 1937352, 1959786, 0, 0, 0⟩, ⟨8, 254, 4, 1959787, 3318404, 11162003295, 10385186258, 0⟩, ⟨8, 254, 4, 3318405, 3325406, 0, 0, 0⟩, ⟨8, 174, 0, 3325407, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_9 : checkProfileCanon true 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_9) (ySt := yStLit)
    (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_9 : List AQInterval := [⟨8, 245, 4, 1160896, 2500170, 46722511962, 45938636164, 0⟩, ⟨8, 245, 4, 2500171, 2515954, 0, 0, 0⟩, ⟨8, 202, 1, 2515955, 4486000, 311179848554, 311068919032, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 311179848554, 311068919032, 0⟩]
private def mask_g8_3_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g8_3_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_80_40, tailRank_80_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_9 : checkProfileCanon true 9 8 3 ivs_g8_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_9) (ySt := yStLit)
    (pSt := pSt_g8_3_9) (mask := mask_g8_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_80_40.symm)
    (by
      intro i hi
      simp only [mask_g8_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_80_40.symm)
    (by decide +kernel)

private def ivs_g7_3_33 : List AQInterval := [⟨8, 280, 3, 4310348, 4550000, 0, 0, 0⟩]
private def mask_g7_3_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g7_3_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_81_40, tailRank_81_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g7_3_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364203, 52835552, 19112191, 9074628892)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g7_3_33 : checkProfileCanon true 33 7 3 ivs_g7_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3_33) (ySt := yStLit)
    (pSt := pSt_g7_3_33) (mask := mask_g7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g7_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_81_40.symm)
    (by
      intro i hi
      simp only [mask_g7_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_81_40.symm)
    (by decide +kernel)

private def ivs_g8_3_33 : List AQInterval := [⟨2, 202, 2, 4306600, 4550000, 0, 0, 0⟩]
private def mask_g8_3_33 (i : Nat) : Bool := (i == 2)
private def pTbl_g8_3_33 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_63_28, tailRank_63_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g8_3_33 : Nat → Nat × Nat × Nat × Nat
  | 2 => (152946, 15851748, 6178508, 1930002954)
  | _ => (0, 0, 0, 0)
theorem standard_H8_g8_3_33 : checkProfileCanon true 33 8 3 ivs_g8_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_3_33) (ySt := yStLit)
    (pSt := pSt_g8_3_33) (mask := mask_g8_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g8_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_63_28.symm)
    (by
      intro i hi
      simp only [mask_g8_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_177_63_28.symm)
    (by decide +kernel)

theorem groupHi_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, standard_H8_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, standard_H8_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, standard_H8_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, standard_H8_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, standard_H8_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, standard_H8_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, standard_H8_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, standard_H8_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, standard_H8_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, standard_H8_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, standard_H8_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, standard_H8_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, standard_H8_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, standard_H8_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, standard_H8_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, standard_H8_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, standard_H8_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, standard_H8_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, standard_H8_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, standard_H8_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, standard_H8_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, standard_H8_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, standard_H8_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, standard_H8_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, standard_H8_g7_3_28⟩
  | 29 => exact ⟨ivs_g7_3_29, standard_H8_g7_3_29⟩
  | 30 => exact ⟨ivs_g7_3_30, standard_H8_g7_3_30⟩
  | 31 => exact ⟨ivs_g7_3_31, standard_H8_g7_3_31⟩
  | 32 => exact ⟨ivs_g7_3_32, standard_H8_g7_3_32⟩
  | 33 => exact ⟨ivs_g7_3_33, standard_H8_g7_3_33⟩
  | _ + 34 => omega

theorem groupHi_8_3_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g8_3_5, standard_H8_g8_3_5⟩
  | 6 => exact ⟨ivs_g8_3_6, standard_H8_g8_3_6⟩
  | 7 => exact ⟨ivs_g8_3_7, standard_H8_g8_3_7⟩
  | 8 => exact ⟨ivs_g8_3_8, standard_H8_g8_3_8⟩
  | 9 => exact ⟨ivs_g8_3_9, standard_H8_g8_3_9⟩
  | 10 => exact ⟨ivs_g8_3_10, standard_H8_g8_3_10⟩
  | 11 => exact ⟨ivs_g8_3_11, standard_H8_g8_3_11⟩
  | 12 => exact ⟨ivs_g8_3_12, standard_H8_g8_3_12⟩
  | 13 => exact ⟨ivs_g8_3_13, standard_H8_g8_3_13⟩
  | 14 => exact ⟨ivs_g8_3_14, standard_H8_g8_3_14⟩
  | 15 => exact ⟨ivs_g8_3_15, standard_H8_g8_3_15⟩
  | 16 => exact ⟨ivs_g8_3_16, standard_H8_g8_3_16⟩
  | 17 => exact ⟨ivs_g8_3_17, standard_H8_g8_3_17⟩
  | 18 => exact ⟨ivs_g8_3_18, standard_H8_g8_3_18⟩
  | 19 => exact ⟨ivs_g8_3_19, standard_H8_g8_3_19⟩
  | 20 => exact ⟨ivs_g8_3_20, standard_H8_g8_3_20⟩
  | 21 => exact ⟨ivs_g8_3_21, standard_H8_g8_3_21⟩
  | 22 => exact ⟨ivs_g8_3_22, standard_H8_g8_3_22⟩
  | 23 => exact ⟨ivs_g8_3_23, standard_H8_g8_3_23⟩
  | 24 => exact ⟨ivs_g8_3_24, standard_H8_g8_3_24⟩
  | 25 => exact ⟨ivs_g8_3_25, standard_H8_g8_3_25⟩
  | 26 => exact ⟨ivs_g8_3_26, standard_H8_g8_3_26⟩
  | 27 => exact ⟨ivs_g8_3_27, standard_H8_g8_3_27⟩
  | 28 => exact ⟨ivs_g8_3_28, standard_H8_g8_3_28⟩
  | 29 => exact ⟨ivs_g8_3_29, standard_H8_g8_3_29⟩
  | 30 => exact ⟨ivs_g8_3_30, standard_H8_g8_3_30⟩
  | 31 => exact ⟨ivs_g8_3_31, standard_H8_g8_3_31⟩
  | 32 => exact ⟨ivs_g8_3_32, standard_H8_g8_3_32⟩
  | 33 => exact ⟨ivs_g8_3_33, standard_H8_g8_3_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
