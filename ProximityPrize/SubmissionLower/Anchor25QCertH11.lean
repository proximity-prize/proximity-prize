import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank10
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g10_1_10 : List AQInterval := [⟨8, 237, 3, 1284471, 2869152, 72932990065, 72337561832, 0⟩, ⟨8, 237, 3, 2869153, 2912745, 0, 0, 0⟩, ⟨8, 203, 1, 2912746, 4486000, 262735710568, 262568652968, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 262735710568, 262568652968, 0⟩]
private def mask_g10_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_10 : checkProfileCanon true 10 10 1 ivs_g10_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_10) (ySt := yStLit)
    (pSt := pSt_g10_1_10) (mask := mask_g10_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_10 : List AQInterval := [⟨8, 237, 3, 1284471, 2869152, 72932990065, 72337561832, 0⟩, ⟨8, 237, 3, 2869153, 2912745, 0, 0, 0⟩, ⟨8, 203, 1, 2912746, 4486000, 262735710568, 262568652968, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 262735710568, 262568652968, 0⟩]
private def mask_g10_2_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_10 : checkProfileCanon true 10 10 2 ivs_g10_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_10) (ySt := yStLit)
    (pSt := pSt_g10_2_10) (mask := mask_g10_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_11 : List AQInterval := [⟨8, 241, 3, 1415542, 3130817, 56788347028, 56196123507, 0⟩, ⟨8, 241, 3, 3130818, 3159032, 0, 0, 0⟩, ⟨8, 202, 1, 3159033, 4486000, 251631714616, 251468468216, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 251631714616, 251468468216, 0⟩]
private def mask_g10_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_11 : checkProfileCanon true 11 10 1 ivs_g10_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_11) (ySt := yStLit)
    (pSt := pSt_g10_1_11) (mask := mask_g10_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_11 : List AQInterval := [⟨8, 241, 3, 1415542, 3130817, 56788347028, 56196123507, 0⟩, ⟨8, 241, 3, 3130818, 3159032, 0, 0, 0⟩, ⟨8, 202, 1, 3159033, 4486000, 251631714616, 251468468216, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 251631714616, 251468468216, 0⟩]
private def mask_g10_2_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_11 : checkProfileCanon true 11 10 2 ivs_g10_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_11) (ySt := yStLit)
    (pSt := pSt_g10_2_11) (mask := mask_g10_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_12 : List AQInterval := [⟨8, 244, 3, 1546613, 3331299, 41468390872, 40879208362, 0⟩, ⟨8, 244, 3, 3331300, 3347705, 0, 0, 0⟩, ⟨8, 191, 0, 3347706, 4486000, 422811581930, 423200656911, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422811581930, 423200656911, 0⟩]
private def mask_g10_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_12 : checkProfileCanon true 12 10 1 ivs_g10_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_12) (ySt := yStLit)
    (pSt := pSt_g10_1_12) (mask := mask_g10_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_12 : List AQInterval := [⟨8, 244, 3, 1546613, 3331299, 41468390872, 40879208362, 0⟩, ⟨8, 244, 3, 3331300, 3347705, 0, 0, 0⟩, ⟨8, 191, 0, 3347706, 4486000, 422811581930, 423200656911, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422811581930, 423200656911, 0⟩]
private def mask_g10_2_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_12 : checkProfileCanon true 12 10 2 ivs_g10_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_12) (ySt := yStLit)
    (pSt := pSt_g10_2_12) (mask := mask_g10_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_13 : List AQInterval := [⟨8, 247, 3, 1677684, 3500455, 29019457880, 28432746483, 0⟩, ⟨8, 247, 3, 3500456, 3515789, 0, 0, 0⟩, ⟨8, 190, 0, 3515790, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 190, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_13 : checkProfileCanon true 13 10 1 ivs_g10_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_13) (ySt := yStLit)
    (pSt := pSt_g10_1_13) (mask := mask_g10_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_13 : List AQInterval := [⟨8, 247, 3, 1677684, 3500455, 29019457880, 28432746483, 0⟩, ⟨8, 247, 3, 3500456, 3515789, 0, 0, 0⟩, ⟨8, 190, 0, 3515790, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 190, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_2_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_13 : checkProfileCanon true 13 10 2 ivs_g10_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_13) (ySt := yStLit)
    (pSt := pSt_g10_2_13) (mask := mask_g10_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_14 : List AQInterval := [⟨8, 250, 3, 1808755, 3641822, 19022557282, 18437830270, 0⟩, ⟨8, 250, 3, 3641823, 3663609, 0, 0, 0⟩, ⟨8, 191, 0, 3663610, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_14 : checkProfileCanon true 14 10 1 ivs_g10_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_14) (ySt := yStLit)
    (pSt := pSt_g10_1_14) (mask := mask_g10_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_14 : List AQInterval := [⟨8, 250, 3, 1808755, 3641822, 19022557282, 18437830270, 0⟩, ⟨8, 250, 3, 3641823, 3663609, 0, 0, 0⟩, ⟨8, 191, 0, 3663610, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_2_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_14 : checkProfileCanon true 14 10 2 ivs_g10_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_14) (ySt := yStLit)
    (pSt := pSt_g10_2_14) (mask := mask_g10_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_15 : List AQInterval := [⟨8, 252, 3, 1939826, 3773360, 5310581728, 4728576543, 0⟩, ⟨8, 252, 3, 3773361, 3792506, 0, 0, 0⟩, ⟨8, 204, 1, 3792507, 4486000, 221327718664, 221172094664, 0⟩, ⟨8, 204, 1, 4486001, 4550000, 221327718664, 221172094664, 0⟩]
private def mask_g10_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_15 : checkProfileCanon true 15 10 1 ivs_g10_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_15) (ySt := yStLit)
    (pSt := pSt_g10_1_15) (mask := mask_g10_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_15 : List AQInterval := [⟨8, 252, 3, 1939826, 3773360, 5310581728, 4728576543, 0⟩, ⟨8, 252, 3, 3773361, 3792506, 0, 0, 0⟩, ⟨8, 204, 1, 3792507, 4486000, 221327718664, 221172094664, 0⟩, ⟨8, 204, 1, 4486001, 4550000, 221327718664, 221172094664, 0⟩]
private def mask_g10_2_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_15 : checkProfileCanon true 15 10 2 ivs_g10_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_15) (ySt := yStLit)
    (pSt := pSt_g10_2_15) (mask := mask_g10_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_16 : List AQInterval := [⟨8, 256, 3, 2070897, 3864326, 2961534115, 2379995216, 0⟩, ⟨8, 256, 3, 3864327, 3886447, 0, 0, 0⟩, ⟨8, 206, 1, 3886448, 4486000, 226031714616, 225873549816, 0⟩, ⟨8, 206, 1, 4486001, 4550000, 226031714616, 225873549816, 0⟩]
private def mask_g10_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_16 : checkProfileCanon true 16 10 1 ivs_g10_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_16) (ySt := yStLit)
    (pSt := pSt_g10_1_16) (mask := mask_g10_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_16 : List AQInterval := [⟨8, 256, 3, 2070897, 3864326, 2961534115, 2379995216, 0⟩, ⟨8, 256, 3, 3864327, 3886447, 0, 0, 0⟩, ⟨8, 206, 1, 3886448, 4486000, 226031714616, 225873549816, 0⟩, ⟨8, 206, 1, 4486001, 4550000, 226031714616, 225873549816, 0⟩]
private def mask_g10_2_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_16 : checkProfileCanon true 16 10 2 ivs_g10_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_16) (ySt := yStLit)
    (pSt := pSt_g10_2_16) (mask := mask_g10_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_17 : List AQInterval := [⟨8, 259, 3, 2201968, 3862805, 0, 0, 0⟩, ⟨8, 260, 3, 3862806, 3871766, 0, 0, 0⟩, ⟨8, 254, 2, 3871767, 3872771, 94507322455, 94219577252, 0⟩, ⟨8, 209, 1, 3872772, 4486000, 233087708544, 232925732544, 0⟩, ⟨8, 209, 1, 4486001, 4550000, 233087708544, 232925732544, 0⟩]
private def mask_g10_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_17 : checkProfileCanon true 17 10 1 ivs_g10_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_17) (ySt := yStLit)
    (pSt := pSt_g10_1_17) (mask := mask_g10_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_17 : List AQInterval := [⟨8, 259, 3, 2201968, 3862805, 0, 0, 0⟩, ⟨8, 260, 3, 3862806, 3871766, 0, 0, 0⟩, ⟨8, 254, 2, 3871767, 3872771, 94507322455, 94219577252, 0⟩, ⟨8, 209, 1, 3872772, 4486000, 233087708544, 232925732544, 0⟩, ⟨8, 209, 1, 4486001, 4550000, 233087708544, 232925732544, 0⟩]
private def mask_g10_2_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_17 : checkProfileCanon true 17 10 2 ivs_g10_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_17) (ySt := yStLit)
    (pSt := pSt_g10_2_17) (mask := mask_g10_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_18 : List AQInterval := [⟨8, 256, 3, 2333039, 3639257, 0, 0, 0⟩, ⟨8, 248, 2, 3639258, 3656210, 97531338366, 97249309566, 0⟩, ⟨8, 226, 2, 3656211, 4486000, 0, 0, 0⟩, ⟨8, 243, 2, 4486001, 4550000, 26543398872, 26299482072, 0⟩]
private def mask_g10_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_18 : checkProfileCanon true 18 10 1 ivs_g10_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_18) (ySt := yStLit)
    (pSt := pSt_g10_1_18) (mask := mask_g10_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_78_42.symm)
    (by decide +kernel)

private def ivs_g10_2_18 : List AQInterval := [⟨8, 256, 3, 2333039, 3639257, 0, 0, 0⟩, ⟨8, 248, 2, 3639258, 3656210, 97531338366, 97249309566, 0⟩, ⟨8, 226, 2, 3656211, 4486000, 0, 0, 0⟩, ⟨8, 243, 2, 4486001, 4550000, 26543398872, 26299482072, 0⟩]
private def mask_g10_2_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_2_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_18 : checkProfileCanon true 18 10 2 ivs_g10_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_18) (ySt := yStLit)
    (pSt := pSt_g10_2_18) (mask := mask_g10_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_78_41.symm)
    (by decide +kernel)

private def ivs_g10_1_19 : List AQInterval := [⟨13, 275, 3, 2464110, 3244953, 96310286706, 95620550022, 0⟩, ⟨8, 228, 2, 3244954, 4486000, 68107276136, 67706456152, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 3983459592, 3768126792, 0⟩]
private def mask_g10_1_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g10_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_42, tailRank_78_42)
  | 13 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | 13 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_19 : checkProfileCanon true 19 10 1 ivs_g10_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_19) (ySt := yStLit)
    (pSt := pSt_g10_1_19) (mask := mask_g10_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_78_42.symm
      · exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_78_42.symm
      · exact groupStats_281_83_42.symm)
    (by decide +kernel)

private def ivs_g10_2_19 : List AQInterval := [⟨13, 275, 3, 2464110, 3244953, 96310286706, 95620550022, 0⟩, ⟨8, 228, 2, 3244954, 4486000, 68107276136, 67706456152, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 3983459592, 3768126792, 0⟩]
private def mask_g10_2_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g10_2_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_41, tailRank_78_41)
  | 13 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | 13 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_19 : checkProfileCanon true 19 10 2 ivs_g10_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_19) (ySt := yStLit)
    (pSt := pSt_g10_2_19) (mask := mask_g10_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_78_41.symm
      · exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_78_41.symm
      · exact groupStats_281_83_41.symm)
    (by decide +kernel)

private def ivs_g10_1_20 : List AQInterval := [⟨13, 275, 3, 2595181, 4340842, 18964306376, 18282246281, 0⟩, ⟨13, 275, 3, 4340843, 4360421, 0, 0, 0⟩, ⟨13, 225, 1, 4360422, 4486000, 563687653302, 563494068162, 0⟩, ⟨13, 225, 1, 4486001, 4550000, 563687653302, 563494068162, 0⟩]
private def mask_g10_1_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_1_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_20 : checkProfileCanon true 20 10 1 ivs_g10_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_20) (ySt := yStLit)
    (pSt := pSt_g10_1_20) (mask := mask_g10_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_83_42.symm)
    (by decide +kernel)

private def ivs_g10_2_20 : List AQInterval := [⟨13, 275, 3, 2595181, 4340842, 18964306376, 18282246281, 0⟩, ⟨13, 275, 3, 4340843, 4360421, 0, 0, 0⟩, ⟨13, 225, 1, 4360422, 4486000, 563687653302, 563494068162, 0⟩, ⟨13, 225, 1, 4486001, 4550000, 563687653302, 563494068162, 0⟩]
private def mask_g10_2_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_2_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_20 : checkProfileCanon true 20 10 2 ivs_g10_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_20) (ySt := yStLit)
    (pSt := pSt_g10_2_20) (mask := mask_g10_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_83_41.symm)
    (by decide +kernel)

private def ivs_g10_1_21 : List AQInterval := [⟨13, 278, 3, 2726252, 4448787, 1726118173, 1045768967, 0⟩, ⟨13, 278, 3, 4448788, 4453659, 0, 0, 0⟩, ⟨13, 279, 3, 4453660, 4459850, 0, 0, 0⟩, ⟨13, 228, 1, 4459851, 4486000, 580103646570, 579905759538, 0⟩, ⟨13, 228, 1, 4486001, 4550000, 580103646570, 579905759538, 0⟩]
private def mask_g10_1_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_1_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_21 : checkProfileCanon true 21 10 1 ivs_g10_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_21) (ySt := yStLit)
    (pSt := pSt_g10_1_21) (mask := mask_g10_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_83_42.symm)
    (by decide +kernel)

private def ivs_g10_2_21 : List AQInterval := [⟨13, 278, 3, 2726252, 4448787, 1726118173, 1045768967, 0⟩, ⟨13, 278, 3, 4448788, 4453659, 0, 0, 0⟩, ⟨13, 279, 3, 4453660, 4459850, 0, 0, 0⟩, ⟨13, 228, 1, 4459851, 4486000, 580103646570, 579905759538, 0⟩, ⟨13, 228, 1, 4486001, 4550000, 580103646570, 579905759538, 0⟩]
private def mask_g10_2_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_2_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_21 : checkProfileCanon true 21 10 2 ivs_g10_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_21) (ySt := yStLit)
    (pSt := pSt_g10_2_21) (mask := mask_g10_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_83_41.symm)
    (by decide +kernel)

private def ivs_g10_1_22 : List AQInterval := [⟨13, 282, 3, 2857323, 4406745, 4967996825, 4287325863, 0⟩, ⟨13, 282, 3, 4406746, 4450633, 0, 0, 0⟩, ⟨13, 271, 2, 4450634, 4463677, 234055210607, 233718591528, 0⟩, ⟨13, 242, 2, 4463678, 4486000, 95123349240, 94855556463, 0⟩, ⟨13, 242, 2, 4486001, 4550000, 95123349240, 94855556463, 0⟩]
private def mask_g10_1_22 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_1_22 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_22 : Nat → Nat × Nat × Nat × Nat
  | 13 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_22 : checkProfileCanon true 22 10 1 ivs_g10_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_22) (ySt := yStLit)
    (pSt := pSt_g10_1_22) (mask := mask_g10_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_83_42.symm)
    (by decide +kernel)

private def ivs_g10_2_22 : List AQInterval := [⟨13, 282, 3, 2857323, 4406745, 4967996825, 4287325863, 0⟩, ⟨13, 282, 3, 4406746, 4450633, 0, 0, 0⟩, ⟨13, 271, 2, 4450634, 4463677, 234055210607, 233718591528, 0⟩, ⟨13, 242, 2, 4463678, 4486000, 95123349240, 94855556463, 0⟩, ⟨13, 242, 2, 4486001, 4550000, 95123349240, 94855556463, 0⟩]
private def mask_g10_2_22 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_2_22 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_22 : Nat → Nat × Nat × Nat × Nat
  | 13 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_22 : checkProfileCanon true 22 10 2 ivs_g10_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_22) (ySt := yStLit)
    (pSt := pSt_g10_2_22) (mask := mask_g10_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_83_41.symm)
    (by decide +kernel)

private def ivs_g10_1_23 : List AQInterval := [⟨13, 275, 3, 2988394, 3823082, 15311551707, 14609029605, 0⟩, ⟨2, 194, 2, 3823083, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_23 (i : Nat) : Bool := (i == 2) || (i == 13)
private def pTbl_g10_1_23 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_30, tailRank_61_30)
  | 13 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_23 : Nat → Nat × Nat × Nat × Nat
  | 2 => (156240, 16909136, 6163792, 2165828640)
  | 13 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_23 : checkProfileCanon true 23 10 1 ivs_g10_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_23) (ySt := yStLit)
    (pSt := pSt_g10_1_23) (mask := mask_g10_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_61_30.symm
      · exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_187_61_30.symm
      · exact groupStats_277_83_42.symm)
    (by decide +kernel)

private def ivs_g10_2_23 : List AQInterval := [⟨13, 275, 3, 2988394, 3983957, 15311551707, 14609029605, 0⟩, ⟨2, 195, 2, 3983958, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_23 (i : Nat) : Bool := (i == 2) || (i == 13)
private def pTbl_g10_2_23 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_29, tailRank_61_29)
  | 13 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_23 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155925, 16874880, 6144735, 2161452150)
  | 13 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_23 : checkProfileCanon true 23 10 2 ivs_g10_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_23) (ySt := yStLit)
    (pSt := pSt_g10_2_23) (mask := mask_g10_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_61_29.symm
      · exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_187_61_29.symm
      · exact groupStats_277_83_41.symm)
    (by decide +kernel)

private def ivs_g10_1_24 : List AQInterval := [⟨2, 193, 2, 3119465, 4144958, 15991166758, 15806756325, 0⟩, ⟨2, 193, 2, 4144959, 4248291, 0, 0, 0⟩, ⟨2, 196, 2, 4248292, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_24 (i : Nat) : Bool := (i == 2)
private def pTbl_g10_1_24 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_30, tailRank_61_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_24 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155248, 16723632, 6123616, 2131139392)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_24 : checkProfileCanon true 24 10 1 ivs_g10_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_24) (ySt := yStLit)
    (pSt := pSt_g10_1_24) (mask := mask_g10_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_61_30.symm)
    (by
      intro i hi
      simp only [mask_g10_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_186_61_30.symm)
    (by decide +kernel)

private def ivs_g10_2_24 : List AQInterval := [⟨2, 193, 2, 3119465, 4184664, 10271236727, 10087393997, 0⟩, ⟨2, 193, 2, 4184665, 4248484, 0, 0, 0⟩, ⟨2, 197, 2, 4248485, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_24 (i : Nat) : Bool := (i == 2)
private def pTbl_g10_2_24 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_29, tailRank_61_29)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_24 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154935, 16689750, 6104680, 2126832840)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_24 : checkProfileCanon true 24 10 2 ivs_g10_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_24) (ySt := yStLit)
    (pSt := pSt_g10_2_24) (mask := mask_g10_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_61_29.symm)
    (by
      intro i hi
      simp only [mask_g10_2_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_186_61_29.symm)
    (by decide +kernel)

private def ivs_g10_1_25 : List AQInterval := [⟨2, 195, 2, 3250536, 4368460, 1220267108, 1037322687, 0⟩, ⟨2, 195, 2, 4368461, 4384467, 0, 0, 0⟩, ⟨2, 196, 2, 4384468, 4395310, 0, 0, 0⟩, ⟨2, 198, 2, 4395311, 4486000, 0, 0, 0⟩, ⟨2, 199, 2, 4486001, 4550000, 0, 0, 3604⟩]
private def mask_g10_1_25 (i : Nat) : Bool := (i == 2)
private def pTbl_g10_1_25 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_30, tailRank_61_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_25 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154256, 16539120, 6083440, 2096820160)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_25 : checkProfileCanon true 25 10 1 ivs_g10_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_25) (ySt := yStLit)
    (pSt := pSt_g10_1_25) (mask := mask_g10_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_61_30.symm)
    (by
      intro i hi
      simp only [mask_g10_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_185_61_30.symm)
    (by decide +kernel)

private def ivs_g10_2_25 : List AQInterval := [⟨12, 281, 3, 3250536, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_25 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_2_25 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_45, tailRank_90_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_25 : Nat → Nat × Nat × Nat × Nat
  | 12 => (499376, 80775655, 29135250, 15471184255)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_25 : checkProfileCanon true 25 10 2 ivs_g10_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_25) (ySt := yStLit)
    (pSt := pSt_g10_2_25) (mask := mask_g10_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_45.symm)
    (by
      intro i hi
      simp only [mask_g10_2_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_90_45.symm)
    (by decide +kernel)

private def ivs_g10_1_26 : List AQInterval := [⟨12, 283, 3, 3381607, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_26 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_1_26 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_46, tailRank_90_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_26 : Nat → Nat × Nat × Nat × Nat
  | 12 => (497260, 80183175, 29008635, 15305289855)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_26 : checkProfileCanon true 26 10 1 ivs_g10_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_26) (ySt := yStLit)
    (pSt := pSt_g10_1_26) (mask := mask_g10_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_46.symm)
    (by
      intro i hi
      simp only [mask_g10_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_90_46.symm)
    (by decide +kernel)

private def ivs_g10_2_26 : List AQInterval := [⟨12, 283, 3, 3381607, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_26 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_2_26 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_45, tailRank_90_45)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_26 : Nat → Nat × Nat × Nat × Nat
  | 12 => (497260, 80183175, 29008635, 15305289855)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_26 : checkProfileCanon true 26 10 2 ivs_g10_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_26) (ySt := yStLit)
    (pSt := pSt_g10_2_26) (mask := mask_g10_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_45.symm)
    (by
      intro i hi
      simp only [mask_g10_2_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_90_45.symm)
    (by decide +kernel)

private def ivs_g10_1_27 : List AQInterval := [⟨9, 282, 3, 3512678, 4486000, 0, 0, 0⟩, ⟨9, 282, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_27 (i : Nat) : Bool := (i == 9)
private def pTbl_g10_1_27 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_48, tailRank_94_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_27 : Nat → Nat × Nat × Nat × Nat
  | 9 => (527616, 84504000, 32093480, 15940893888)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_27 : checkProfileCanon true 27 10 1 ivs_g10_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_27) (ySt := yStLit)
    (pSt := pSt_g10_1_27) (mask := mask_g10_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_48.symm)
    (by
      intro i hi
      simp only [mask_g10_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_94_48.symm)
    (by decide +kernel)

private def ivs_g10_2_27 : List AQInterval := [⟨9, 282, 3, 3512678, 4486000, 0, 0, 0⟩, ⟨9, 282, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_27 (i : Nat) : Bool := (i == 9)
private def pTbl_g10_2_27 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_47, tailRank_94_47)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_27 : Nat → Nat × Nat × Nat × Nat
  | 9 => (527616, 84504000, 32093480, 15940893888)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_27 : checkProfileCanon true 27 10 2 ivs_g10_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_27) (ySt := yStLit)
    (pSt := pSt_g10_2_27) (mask := mask_g10_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_47.symm)
    (by
      intro i hi
      simp only [mask_g10_2_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_94_47.symm)
    (by decide +kernel)

private def ivs_g10_1_28 : List AQInterval := [⟨9, 282, 3, 3643749, 4486000, 0, 0, 0⟩, ⟨9, 287, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_28 (i : Nat) : Bool := (i == 9)
private def pTbl_g10_1_28 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_48, tailRank_94_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_28 : Nat → Nat × Nat × Nat × Nat
  | 9 => (525312, 83870400, 31949472, 15766653888)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_28 : checkProfileCanon true 28 10 1 ivs_g10_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_28) (ySt := yStLit)
    (pSt := pSt_g10_1_28) (mask := mask_g10_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_48.symm)
    (by
      intro i hi
      simp only [mask_g10_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_94_48.symm)
    (by decide +kernel)

private def ivs_g10_2_28 : List AQInterval := [⟨9, 282, 3, 3643749, 4486000, 0, 0, 0⟩, ⟨9, 287, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_28 (i : Nat) : Bool := (i == 9)
private def pTbl_g10_2_28 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_47, tailRank_94_47)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_28 : Nat → Nat × Nat × Nat × Nat
  | 9 => (525312, 83870400, 31949472, 15766653888)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_28 : checkProfileCanon true 28 10 2 ivs_g10_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_28) (ySt := yStLit)
    (pSt := pSt_g10_2_28) (mask := mask_g10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_47.symm)
    (by
      intro i hi
      simp only [mask_g10_2_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_94_47.symm)
    (by decide +kernel)

private def ivs_g10_1_29 : List AQInterval := [⟨16, 315, 3, 3774820, 4362681, 0, 0, 0⟩, ⟨9, 253, 2, 4362682, 4486000, 261359146045, 260994185930, 0⟩, ⟨9, 253, 2, 4486001, 4550000, 261359146045, 260994185930, 0⟩]
private def mask_g10_1_29 (i : Nat) : Bool := (i == 9) || (i == 16)
private def pTbl_g10_1_29 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_48, tailRank_94_48)
  | 16 => (baseRank_98_52, tailRank_98_52)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_29 : Nat → Nat × Nat × Nat × Nat
  | 9 => (523008, 83239104, 31805464, 15593678784)
  | 16 => (682500, 125741875, 43437275, 27546841875)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_29 : checkProfileCanon true 29 10 1 ivs_g10_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_29) (ySt := yStLit)
    (pSt := pSt_g10_1_29) (mask := mask_g10_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_94_48.symm
      · exact rank_eq_98_52.symm)
    (by
      intro i hi
      simp only [mask_g10_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_273_94_48.symm
      · exact groupStats_321_98_52.symm)
    (by decide +kernel)

private def ivs_g10_2_29 : List AQInterval := [⟨16, 315, 3, 3774820, 4362681, 0, 0, 0⟩, ⟨9, 253, 2, 4362682, 4486000, 261359146045, 260994185930, 0⟩, ⟨9, 253, 2, 4486001, 4550000, 261359146045, 260994185930, 0⟩]
private def mask_g10_2_29 (i : Nat) : Bool := (i == 9) || (i == 16)
private def pTbl_g10_2_29 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_47, tailRank_94_47)
  | 16 => (baseRank_98_51, tailRank_98_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_29 : Nat → Nat × Nat × Nat × Nat
  | 9 => (523008, 83239104, 31805464, 15593678784)
  | 16 => (682500, 125741875, 43437275, 27546841875)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_29 : checkProfileCanon true 29 10 2 ivs_g10_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_29) (ySt := yStLit)
    (pSt := pSt_g10_2_29) (mask := mask_g10_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_94_47.symm
      · exact rank_eq_98_51.symm)
    (by
      intro i hi
      simp only [mask_g10_2_29, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_273_94_47.symm
      · exact groupStats_321_98_51.symm)
    (by decide +kernel)

private def ivs_g10_1_30 : List AQInterval := [⟨16, 315, 3, 3905891, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_30 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_1_30 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_52, tailRank_98_52)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_30 : Nat → Nat × Nat × Nat × Nat
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_30 : checkProfileCanon true 30 10 1 ivs_g10_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_30) (ySt := yStLit)
    (pSt := pSt_g10_1_30) (mask := mask_g10_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_52.symm)
    (by
      intro i hi
      simp only [mask_g10_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_320_98_52.symm)
    (by decide +kernel)

private def ivs_g10_2_30 : List AQInterval := [⟨16, 315, 3, 3905891, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_30 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_2_30 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_51, tailRank_98_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_30 : Nat → Nat × Nat × Nat × Nat
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_30 : checkProfileCanon true 30 10 2 ivs_g10_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_30) (ySt := yStLit)
    (pSt := pSt_g10_2_30) (mask := mask_g10_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_51.symm)
    (by
      intro i hi
      simp only [mask_g10_2_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_320_98_51.symm)
    (by decide +kernel)

private def ivs_g10_1_31 : List AQInterval := [⟨16, 316, 3, 4036962, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_31 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_1_31 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_52, tailRank_98_52)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_31 : Nat → Nat × Nat × Nat × Nat
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_31 : checkProfileCanon true 31 10 1 ivs_g10_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_31) (ySt := yStLit)
    (pSt := pSt_g10_1_31) (mask := mask_g10_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_52.symm)
    (by
      intro i hi
      simp only [mask_g10_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_319_98_52.symm)
    (by decide +kernel)

private def ivs_g10_2_31 : List AQInterval := [⟨16, 316, 3, 4036962, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_31 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_2_31 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_51, tailRank_98_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_31 : Nat → Nat × Nat × Nat × Nat
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_31 : checkProfileCanon true 31 10 2 ivs_g10_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_31) (ySt := yStLit)
    (pSt := pSt_g10_2_31) (mask := mask_g10_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_51.symm)
    (by
      intro i hi
      simp only [mask_g10_2_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_319_98_51.symm)
    (by decide +kernel)

private def ivs_g10_1_32 : List AQInterval := [⟨16, 317, 3, 4168033, 4486000, 0, 0, 0⟩, ⟨16, 326, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_1_32 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_1_32 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_52, tailRank_98_52)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_32 : Nat → Nat × Nat × Nat × Nat
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_32 : checkProfileCanon true 32 10 1 ivs_g10_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_32) (ySt := yStLit)
    (pSt := pSt_g10_1_32) (mask := mask_g10_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_52.symm)
    (by
      intro i hi
      simp only [mask_g10_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_318_98_52.symm)
    (by decide +kernel)

private def ivs_g10_2_32 : List AQInterval := [⟨16, 317, 3, 4168033, 4486000, 0, 0, 0⟩, ⟨16, 326, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_32 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_2_32 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_51, tailRank_98_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_32 : Nat → Nat × Nat × Nat × Nat
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_32 : checkProfileCanon true 32 10 2 ivs_g10_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_32) (ySt := yStLit)
    (pSt := pSt_g10_2_32) (mask := mask_g10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_51.symm)
    (by
      intro i hi
      simp only [mask_g10_2_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_318_98_51.symm)
    (by decide +kernel)

private def ivs_g10_2_8 : List AQInterval := [⟨13, 253, 4, 1022329, 2008938, 0, 0, 0⟩, ⟨13, 252, 4, 2008939, 2018716, 0, 0, 0⟩, ⟨13, 253, 3, 2018717, 2031654, 153110839094, 152634763046, 0⟩, ⟨13, 256, 3, 2031655, 3821173, 85219315778, 84530679873, 0⟩, ⟨13, 256, 3, 3821174, 3829447, 0, 0, 0⟩, ⟨13, 186, 0, 3829448, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_2_8 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_2_8 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_8 : Nat → Nat × Nat × Nat × Nat
  | 13 => (454209, 75467623, 24513741, 15001362313)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_8 : checkProfileCanon true 8 10 2 ivs_g10_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_8) (ySt := yStLit)
    (pSt := pSt_g10_2_8) (mask := mask_g10_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_292_83_41.symm)
    (by decide +kernel)

private def ivs_g10_1_9 : List AQInterval := [⟨13, 252, 4, 1153400, 1770123, 0, 0, 0⟩, ⟨13, 250, 3, 1770124, 1784635, 217918819214, 217428418612, 0⟩, ⟨13, 250, 3, 1784636, 3287217, 168057571560, 167360713958, 0⟩, ⟨13, 250, 3, 3287218, 3308201, 0, 0, 0⟩, ⟨13, 191, 0, 3308202, 4486000, 949956000000, 949861716867, 0⟩, ⟨13, 191, 0, 4486001, 4550000, 949956000000, 949861716867, 0⟩]
private def mask_g10_1_9 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_1_9 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_9 : Nat → Nat × Nat × Nat × Nat
  | 13 => (452403, 74940271, 24414110, 14847375529)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_9 : checkProfileCanon true 9 10 1 ivs_g10_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_9) (ySt := yStLit)
    (pSt := pSt_g10_1_9) (mask := mask_g10_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g10_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_83_42.symm)
    (by decide +kernel)

private def ivs_g10_2_9 : List AQInterval := [⟨13, 252, 4, 1153400, 1770123, 0, 0, 0⟩, ⟨13, 250, 3, 1770124, 1784635, 217918819214, 217428418612, 0⟩, ⟨13, 250, 3, 1784636, 3287217, 168057571560, 167360713958, 0⟩, ⟨13, 250, 3, 3287218, 3308201, 0, 0, 0⟩, ⟨13, 191, 0, 3308202, 4486000, 949956000000, 949861716867, 0⟩, ⟨13, 191, 0, 4486001, 4550000, 949956000000, 949861716867, 0⟩]
private def mask_g10_2_9 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_2_9 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_41, tailRank_83_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_9 : Nat → Nat × Nat × Nat × Nat
  | 13 => (452403, 74940271, 24414110, 14847375529)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_9 : checkProfileCanon true 9 10 2 ivs_g10_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_9) (ySt := yStLit)
    (pSt := pSt_g10_2_9) (mask := mask_g10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_41.symm)
    (by
      intro i hi
      simp only [mask_g10_2_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_83_41.symm)
    (by decide +kernel)

private def ivs_g10_1_33 : List AQInterval := [⟨16, 330, 3, 4299104, 4550000, 0, 0, 0⟩]
private def mask_g10_1_33 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_1_33 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_52, tailRank_98_52)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_1_33 : Nat → Nat × Nat × Nat × Nat
  | 16 => (672500, 122546875, 42785575, 26526026875)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_1_33 : checkProfileCanon true 33 10 1 ivs_g10_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_1_33) (ySt := yStLit)
    (pSt := pSt_g10_1_33) (mask := mask_g10_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_52.symm)
    (by
      intro i hi
      simp only [mask_g10_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_317_98_52.symm)
    (by decide +kernel)

private def ivs_g10_2_33 : List AQInterval := [⟨16, 330, 3, 4299104, 4550000, 0, 0, 0⟩]
private def mask_g10_2_33 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_2_33 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_51, tailRank_98_51)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_2_33 : Nat → Nat × Nat × Nat × Nat
  | 16 => (672500, 122546875, 42785575, 26526026875)
  | _ => (0, 0, 0, 0)
theorem standard_H11_g10_2_33 : checkProfileCanon true 33 10 2 ivs_g10_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2_33) (ySt := yStLit)
    (pSt := pSt_g10_2_33) (mask := mask_g10_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_51.symm)
    (by
      intro i hi
      simp only [mask_g10_2_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_317_98_51.symm)
    (by decide +kernel)

theorem groupHi_10_1_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 1 ivs = true := by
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
  | 9 => exact ⟨ivs_g10_1_9, standard_H11_g10_1_9⟩
  | 10 => exact ⟨ivs_g10_1_10, standard_H11_g10_1_10⟩
  | 11 => exact ⟨ivs_g10_1_11, standard_H11_g10_1_11⟩
  | 12 => exact ⟨ivs_g10_1_12, standard_H11_g10_1_12⟩
  | 13 => exact ⟨ivs_g10_1_13, standard_H11_g10_1_13⟩
  | 14 => exact ⟨ivs_g10_1_14, standard_H11_g10_1_14⟩
  | 15 => exact ⟨ivs_g10_1_15, standard_H11_g10_1_15⟩
  | 16 => exact ⟨ivs_g10_1_16, standard_H11_g10_1_16⟩
  | 17 => exact ⟨ivs_g10_1_17, standard_H11_g10_1_17⟩
  | 18 => exact ⟨ivs_g10_1_18, standard_H11_g10_1_18⟩
  | 19 => exact ⟨ivs_g10_1_19, standard_H11_g10_1_19⟩
  | 20 => exact ⟨ivs_g10_1_20, standard_H11_g10_1_20⟩
  | 21 => exact ⟨ivs_g10_1_21, standard_H11_g10_1_21⟩
  | 22 => exact ⟨ivs_g10_1_22, standard_H11_g10_1_22⟩
  | 23 => exact ⟨ivs_g10_1_23, standard_H11_g10_1_23⟩
  | 24 => exact ⟨ivs_g10_1_24, standard_H11_g10_1_24⟩
  | 25 => exact ⟨ivs_g10_1_25, standard_H11_g10_1_25⟩
  | 26 => exact ⟨ivs_g10_1_26, standard_H11_g10_1_26⟩
  | 27 => exact ⟨ivs_g10_1_27, standard_H11_g10_1_27⟩
  | 28 => exact ⟨ivs_g10_1_28, standard_H11_g10_1_28⟩
  | 29 => exact ⟨ivs_g10_1_29, standard_H11_g10_1_29⟩
  | 30 => exact ⟨ivs_g10_1_30, standard_H11_g10_1_30⟩
  | 31 => exact ⟨ivs_g10_1_31, standard_H11_g10_1_31⟩
  | 32 => exact ⟨ivs_g10_1_32, standard_H11_g10_1_32⟩
  | 33 => exact ⟨ivs_g10_1_33, standard_H11_g10_1_33⟩
  | _ + 34 => omega

theorem groupHi_10_2_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g10_2_8, standard_H11_g10_2_8⟩
  | 9 => exact ⟨ivs_g10_2_9, standard_H11_g10_2_9⟩
  | 10 => exact ⟨ivs_g10_2_10, standard_H11_g10_2_10⟩
  | 11 => exact ⟨ivs_g10_2_11, standard_H11_g10_2_11⟩
  | 12 => exact ⟨ivs_g10_2_12, standard_H11_g10_2_12⟩
  | 13 => exact ⟨ivs_g10_2_13, standard_H11_g10_2_13⟩
  | 14 => exact ⟨ivs_g10_2_14, standard_H11_g10_2_14⟩
  | 15 => exact ⟨ivs_g10_2_15, standard_H11_g10_2_15⟩
  | 16 => exact ⟨ivs_g10_2_16, standard_H11_g10_2_16⟩
  | 17 => exact ⟨ivs_g10_2_17, standard_H11_g10_2_17⟩
  | 18 => exact ⟨ivs_g10_2_18, standard_H11_g10_2_18⟩
  | 19 => exact ⟨ivs_g10_2_19, standard_H11_g10_2_19⟩
  | 20 => exact ⟨ivs_g10_2_20, standard_H11_g10_2_20⟩
  | 21 => exact ⟨ivs_g10_2_21, standard_H11_g10_2_21⟩
  | 22 => exact ⟨ivs_g10_2_22, standard_H11_g10_2_22⟩
  | 23 => exact ⟨ivs_g10_2_23, standard_H11_g10_2_23⟩
  | 24 => exact ⟨ivs_g10_2_24, standard_H11_g10_2_24⟩
  | 25 => exact ⟨ivs_g10_2_25, standard_H11_g10_2_25⟩
  | 26 => exact ⟨ivs_g10_2_26, standard_H11_g10_2_26⟩
  | 27 => exact ⟨ivs_g10_2_27, standard_H11_g10_2_27⟩
  | 28 => exact ⟨ivs_g10_2_28, standard_H11_g10_2_28⟩
  | 29 => exact ⟨ivs_g10_2_29, standard_H11_g10_2_29⟩
  | 30 => exact ⟨ivs_g10_2_30, standard_H11_g10_2_30⟩
  | 31 => exact ⟨ivs_g10_2_31, standard_H11_g10_2_31⟩
  | 32 => exact ⟨ivs_g10_2_32, standard_H11_g10_2_32⟩
  | 33 => exact ⟨ivs_g10_2_33, standard_H11_g10_2_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
