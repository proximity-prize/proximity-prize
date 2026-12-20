import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank1
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank3
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank4
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank8
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g10_3_10 : List AQInterval := [⟨8, 237, 3, 1284471, 2869152, 72932990065, 72337561832, 0⟩, ⟨8, 237, 3, 2869153, 2912745, 0, 0, 0⟩, ⟨8, 203, 1, 2912746, 4486000, 262735710568, 262568652968, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 262735710568, 262568652968, 0⟩]
private def mask_g10_3_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_10 : checkProfileCanon true 10 10 3 ivs_g10_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_10) (ySt := yStLit)
    (pSt := pSt_g10_3_10) (mask := mask_g10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_10 : List AQInterval := [⟨8, 237, 3, 1284471, 2869152, 72932990065, 72337561832, 0⟩, ⟨8, 237, 3, 2869153, 2912745, 0, 0, 0⟩, ⟨8, 203, 1, 2912746, 4486000, 262735710568, 262568652968, 0⟩, ⟨8, 203, 1, 4486001, 4550000, 262735710568, 262568652968, 0⟩]
private def mask_g10_4_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_10 : checkProfileCanon true 10 10 4 ivs_g10_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_10) (ySt := yStLit)
    (pSt := pSt_g10_4_10) (mask := mask_g10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_11 : List AQInterval := [⟨8, 241, 3, 1415542, 3130817, 56788347028, 56196123507, 0⟩, ⟨8, 241, 3, 3130818, 3159032, 0, 0, 0⟩, ⟨8, 202, 1, 3159033, 4486000, 251631714616, 251468468216, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 251631714616, 251468468216, 0⟩]
private def mask_g10_3_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_11 : checkProfileCanon true 11 10 3 ivs_g10_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_11) (ySt := yStLit)
    (pSt := pSt_g10_3_11) (mask := mask_g10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_11 : List AQInterval := [⟨8, 241, 3, 1415542, 3130817, 56788347028, 56196123507, 0⟩, ⟨8, 241, 3, 3130818, 3159032, 0, 0, 0⟩, ⟨8, 202, 1, 3159033, 4486000, 251631714616, 251468468216, 0⟩, ⟨8, 202, 1, 4486001, 4550000, 251631714616, 251468468216, 0⟩]
private def mask_g10_4_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_11 : checkProfileCanon true 11 10 4 ivs_g10_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_11) (ySt := yStLit)
    (pSt := pSt_g10_4_11) (mask := mask_g10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_12 : List AQInterval := [⟨8, 244, 3, 1546613, 3331299, 41468390872, 40879208362, 0⟩, ⟨8, 244, 3, 3331300, 3347705, 0, 0, 0⟩, ⟨8, 191, 0, 3347706, 4486000, 422811581930, 423200656911, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422811581930, 423200656911, 0⟩]
private def mask_g10_3_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_12 : checkProfileCanon true 12 10 3 ivs_g10_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_12) (ySt := yStLit)
    (pSt := pSt_g10_3_12) (mask := mask_g10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_12 : List AQInterval := [⟨8, 244, 3, 1546613, 3331299, 41468390872, 40879208362, 0⟩, ⟨8, 244, 3, 3331300, 3347705, 0, 0, 0⟩, ⟨8, 191, 0, 3347706, 4486000, 422811581930, 423200656911, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422811581930, 423200656911, 0⟩]
private def mask_g10_4_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_12 : checkProfileCanon true 12 10 4 ivs_g10_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_12) (ySt := yStLit)
    (pSt := pSt_g10_4_12) (mask := mask_g10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_13 : List AQInterval := [⟨8, 247, 3, 1677684, 3500455, 29019457880, 28432746483, 0⟩, ⟨8, 247, 3, 3500456, 3515789, 0, 0, 0⟩, ⟨8, 190, 0, 3515790, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 190, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_3_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_13 : checkProfileCanon true 13 10 3 ivs_g10_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_13) (ySt := yStLit)
    (pSt := pSt_g10_3_13) (mask := mask_g10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_13 : List AQInterval := [⟨8, 247, 3, 1677684, 3500455, 29019457880, 28432746483, 0⟩, ⟨8, 247, 3, 3500456, 3515789, 0, 0, 0⟩, ⟨8, 190, 0, 3515790, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 190, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_4_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_13 : checkProfileCanon true 13 10 4 ivs_g10_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_13) (ySt := yStLit)
    (pSt := pSt_g10_4_13) (mask := mask_g10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_14 : List AQInterval := [⟨8, 250, 3, 1808755, 3641822, 19022557282, 18437830270, 0⟩, ⟨8, 250, 3, 3641823, 3663609, 0, 0, 0⟩, ⟨8, 191, 0, 3663610, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_3_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_14 : checkProfileCanon true 14 10 3 ivs_g10_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_14) (ySt := yStLit)
    (pSt := pSt_g10_3_14) (mask := mask_g10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_14 : List AQInterval := [⟨8, 250, 3, 1808755, 3641822, 19022557282, 18437830270, 0⟩, ⟨8, 250, 3, 3641823, 3663609, 0, 0, 0⟩, ⟨8, 191, 0, 3663610, 4486000, 422400000000, 422316153600, 0⟩, ⟨8, 191, 0, 4486001, 4550000, 422400000000, 422316153600, 0⟩]
private def mask_g10_4_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_14 : checkProfileCanon true 14 10 4 ivs_g10_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_14) (ySt := yStLit)
    (pSt := pSt_g10_4_14) (mask := mask_g10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_15 : List AQInterval := [⟨8, 252, 3, 1939826, 3773360, 5310581728, 4728576543, 0⟩, ⟨8, 252, 3, 3773361, 3792506, 0, 0, 0⟩, ⟨8, 204, 1, 3792507, 4486000, 221327718664, 221172094664, 0⟩, ⟨8, 204, 1, 4486001, 4550000, 221327718664, 221172094664, 0⟩]
private def mask_g10_3_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_15 : checkProfileCanon true 15 10 3 ivs_g10_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_15) (ySt := yStLit)
    (pSt := pSt_g10_3_15) (mask := mask_g10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_15 : List AQInterval := [⟨8, 252, 3, 1939826, 3773360, 5310581728, 4728576543, 0⟩, ⟨8, 252, 3, 3773361, 3792506, 0, 0, 0⟩, ⟨8, 204, 1, 3792507, 4486000, 221327718664, 221172094664, 0⟩, ⟨8, 204, 1, 4486001, 4550000, 221327718664, 221172094664, 0⟩]
private def mask_g10_4_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_15 : checkProfileCanon true 15 10 4 ivs_g10_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_15) (ySt := yStLit)
    (pSt := pSt_g10_4_15) (mask := mask_g10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_16 : List AQInterval := [⟨8, 256, 3, 2070897, 3864326, 2961534115, 2379995216, 0⟩, ⟨8, 256, 3, 3864327, 3886447, 0, 0, 0⟩, ⟨8, 206, 1, 3886448, 4486000, 226031714616, 225873549816, 0⟩, ⟨8, 206, 1, 4486001, 4550000, 226031714616, 225873549816, 0⟩]
private def mask_g10_3_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_16 : checkProfileCanon true 16 10 3 ivs_g10_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_16) (ySt := yStLit)
    (pSt := pSt_g10_3_16) (mask := mask_g10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_16 : List AQInterval := [⟨8, 256, 3, 2070897, 3864326, 2961534115, 2379995216, 0⟩, ⟨8, 256, 3, 3864327, 3886447, 0, 0, 0⟩, ⟨8, 206, 1, 3886448, 4486000, 226031714616, 225873549816, 0⟩, ⟨8, 206, 1, 4486001, 4550000, 226031714616, 225873549816, 0⟩]
private def mask_g10_4_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_16 : checkProfileCanon true 16 10 4 ivs_g10_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_16) (ySt := yStLit)
    (pSt := pSt_g10_4_16) (mask := mask_g10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_17 : List AQInterval := [⟨8, 259, 3, 2201968, 3862805, 0, 0, 0⟩, ⟨8, 260, 3, 3862806, 3871766, 0, 0, 0⟩, ⟨8, 254, 2, 3871767, 3872771, 94507322455, 94219577252, 0⟩, ⟨8, 209, 1, 3872772, 4486000, 233087708544, 232925732544, 0⟩, ⟨8, 209, 1, 4486001, 4550000, 233087708544, 232925732544, 0⟩]
private def mask_g10_3_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_17 : checkProfileCanon true 17 10 3 ivs_g10_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_17) (ySt := yStLit)
    (pSt := pSt_g10_3_17) (mask := mask_g10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_17 : List AQInterval := [⟨8, 259, 3, 2201968, 3862805, 0, 0, 0⟩, ⟨8, 260, 3, 3862806, 3871766, 0, 0, 0⟩, ⟨8, 254, 2, 3871767, 3872771, 94507322455, 94219577252, 0⟩, ⟨8, 209, 1, 3872772, 4486000, 233087708544, 232925732544, 0⟩, ⟨8, 209, 1, 4486001, 4550000, 233087708544, 232925732544, 0⟩]
private def mask_g10_4_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_17 : checkProfileCanon true 17 10 4 ivs_g10_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_17) (ySt := yStLit)
    (pSt := pSt_g10_4_17) (mask := mask_g10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_18 : List AQInterval := [⟨8, 256, 3, 2333039, 3639257, 0, 0, 0⟩, ⟨8, 248, 2, 3639258, 3656210, 97531338366, 97249309566, 0⟩, ⟨8, 226, 2, 3656211, 4486000, 0, 0, 0⟩, ⟨8, 243, 2, 4486001, 4550000, 26543398872, 26299482072, 0⟩]
private def mask_g10_3_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_3_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_18 : checkProfileCanon true 18 10 3 ivs_g10_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_18) (ySt := yStLit)
    (pSt := pSt_g10_3_18) (mask := mask_g10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_78_40.symm)
    (by decide +kernel)

private def ivs_g10_4_18 : List AQInterval := [⟨8, 256, 3, 2333039, 3639257, 0, 0, 0⟩, ⟨8, 248, 2, 3639258, 3656210, 97531338366, 97249309566, 0⟩, ⟨8, 226, 2, 3656211, 4486000, 0, 0, 0⟩, ⟨8, 243, 2, 4486001, 4550000, 26543398872, 26299482072, 0⟩]
private def mask_g10_4_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g10_4_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_18 : checkProfileCanon true 18 10 4 ivs_g10_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_18) (ySt := yStLit)
    (pSt := pSt_g10_4_18) (mask := mask_g10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_19 : List AQInterval := [⟨13, 275, 3, 2464110, 3244953, 88614286706, 87925313850, 0⟩, ⟨8, 228, 2, 3244954, 4486000, 68107276136, 67706456152, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 3983459592, 3768126792, 0⟩]
private def mask_g10_3_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g10_3_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_40, tailRank_78_40)
  | 13 => (baseRank_83_40, tailRank_83_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | 13 => (433862, 69688520, 23378118, 13349995978)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_19 : checkProfileCanon true 19 10 3 ivs_g10_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_19) (ySt := yStLit)
    (pSt := pSt_g10_3_19) (mask := mask_g10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_78_40.symm
      · exact rank_eq_83_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_78_40.symm
      · exact groupStats_281_83_40.symm)
    (by decide +kernel)

private def ivs_g10_4_19 : List AQInterval := [⟨13, 275, 3, 2464110, 3244953, 73222286706, 72534841506, 0⟩, ⟨8, 228, 2, 3244954, 4486000, 68107276136, 67706456152, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 3983459592, 3768126792, 0⟩]
private def mask_g10_4_19 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g10_4_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_78_39, tailRank_78_39)
  | 13 => (baseRank_83_39, tailRank_83_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (363200, 54993200, 18400980, 9934537200)
  | 13 => (432900, 69533400, 23299720, 13320345900)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_19 : checkProfileCanon true 19 10 4 ivs_g10_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_19) (ySt := yStLit)
    (pSt := pSt_g10_4_19) (mask := mask_g10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_78_39.symm
      · exact rank_eq_83_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_19, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_265_78_39.symm
      · exact groupStats_281_83_39.symm)
    (by decide +kernel)

private def ivs_g10_3_20 : List AQInterval := [⟨13, 275, 3, 2595181, 4341156, 11295181990, 10613883055, 0⟩, ⟨13, 275, 3, 4341157, 4360778, 0, 0, 0⟩, ⟨13, 225, 1, 4360779, 4486000, 561527653302, 561334282542, 0⟩, ⟨13, 225, 1, 4486001, 4550000, 561527653302, 561334282542, 0⟩]
private def mask_g10_3_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_3_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_40, tailRank_83_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (432058, 69181596, 23278652, 13207550334)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_20 : checkProfileCanon true 20 10 3 ivs_g10_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_20) (ySt := yStLit)
    (pSt := pSt_g10_3_20) (mask := mask_g10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_83_40.symm)
    (by decide +kernel)

private def ivs_g10_4_20 : List AQInterval := [⟨13, 276, 3, 2595181, 4331828, 6997860441, 6316988015, 0⟩, ⟨13, 276, 3, 4331829, 4353645, 0, 0, 0⟩, ⟨13, 225, 1, 4353646, 4486000, 557207653302, 557014711302, 0⟩, ⟨13, 225, 1, 4486001, 4550000, 557207653302, 557014711302, 0⟩]
private def mask_g10_4_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_4_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_39, tailRank_83_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (431100, 69027600, 23200580, 13178216100)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_20 : checkProfileCanon true 20 10 4 ivs_g10_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_20) (ySt := yStLit)
    (pSt := pSt_g10_4_20) (mask := mask_g10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_83_39.symm)
    (by decide +kernel)

private def ivs_g10_3_21 : List AQInterval := [⟨13, 279, 3, 2726252, 4392953, 10258211215, 9577015200, 0⟩, ⟨13, 279, 3, 4392954, 4431213, 0, 0, 0⟩, ⟨13, 241, 2, 4431214, 4486000, 88439353728, 88174006074, 0⟩, ⟨13, 241, 2, 4486001, 4550000, 88439353728, 88174006074, 0⟩]
private def mask_g10_3_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_3_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_40, tailRank_83_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (430254, 68676476, 23179186, 13066116734)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_21 : checkProfileCanon true 21 10 3 ivs_g10_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_21) (ySt := yStLit)
    (pSt := pSt_g10_3_21) (mask := mask_g10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_83_40.symm)
    (by decide +kernel)

private def ivs_g10_4_21 : List AQInterval := [⟨13, 279, 3, 2726252, 4357670, 0, 0, 0⟩, ⟨13, 280, 3, 4357671, 4366721, 0, 0, 0⟩, ⟨13, 241, 2, 4366722, 4486000, 82511353728, 82246594428, 0⟩, ⟨13, 241, 2, 4486001, 4550000, 82511353728, 82246594428, 0⟩]
private def mask_g10_4_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_4_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_39, tailRank_83_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (429300, 68523600, 23101440, 13037096100)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_21 : checkProfileCanon true 21 10 4 ivs_g10_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_21) (ySt := yStLit)
    (pSt := pSt_g10_4_21) (mask := mask_g10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_83_39.symm)
    (by decide +kernel)

private def ivs_g10_3_22 : List AQInterval := [⟨13, 281, 3, 2857323, 4368764, 0, 0, 0⟩, ⟨13, 269, 2, 4368765, 4384354, 222303219423, 221971266682, 0⟩, ⟨13, 242, 2, 4384355, 4486000, 92135349240, 91867853022, 0⟩, ⟨13, 242, 2, 4486001, 4550000, 92135349240, 91867853022, 0⟩]
private def mask_g10_3_22 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_3_22 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_40, tailRank_83_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_22 : Nat → Nat × Nat × Nat × Nat
  | 13 => (428450, 68173160, 23079720, 12925691570)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_22 : checkProfileCanon true 22 10 3 ivs_g10_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_22) (ySt := yStLit)
    (pSt := pSt_g10_3_22) (mask := mask_g10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_83_40.symm)
    (by decide +kernel)

private def ivs_g10_4_22 : List AQInterval := [⟨2, 190, 2, 2857323, 3861183, 17737984769, 17553400964, 0⟩, ⟨2, 190, 2, 3861184, 3930249, 0, 0, 0⟩, ⟨8, 229, 2, 3930250, 4482549, 6953244404, 6564563495, 0⟩, ⟨2, 166, 1, 4482550, 4486000, 112739861585, 112673721385, 0⟩, ⟨2, 166, 1, 4486001, 4550000, 112739861585, 112673721385, 0⟩]
private def mask_g10_4_22 (i : Nat) : Bool := (i == 2) || (i == 8)
private def pTbl_g10_4_22 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_27, tailRank_61_27)
  | 8 => (baseRank_78_39, tailRank_78_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_22 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155330, 16887850, 6091456, 2174207420)
  | 8 => (358400, 53726000, 18152160, 9599993200)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_22 : checkProfileCanon true 22 10 4 ivs_g10_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_22) (ySt := yStLit)
    (pSt := pSt_g10_4_22) (mask := mask_g10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_61_27.symm
      · exact rank_eq_78_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_22, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_188_61_27.symm
      · exact groupStats_262_78_39.symm)
    (by decide +kernel)

private def ivs_g10_3_23 : List AQInterval := [⟨2, 192, 2, 2988394, 3883308, 21294470379, 21109533593, 0⟩, ⟨2, 192, 2, 3883309, 4082708, 0, 0, 0⟩, ⟨2, 197, 2, 4082709, 4486000, 0, 0, 0⟩, ⟨2, 200, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_23 (i : Nat) : Bool := (i == 2)
private def pTbl_g10_3_23 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_28, tailRank_61_28)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_23 : Nat → Nat × Nat × Nat × Nat
  | 2 => (155295, 16806370, 6107255, 2152699290)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_23 : checkProfileCanon true 23 10 3 ivs_g10_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_23) (ySt := yStLit)
    (pSt := pSt_g10_3_23) (mask := mask_g10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_61_28.symm)
    (by
      intro i hi
      simp only [mask_g10_3_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_187_61_28.symm)
    (by decide +kernel)

private def ivs_g10_4_23 : List AQInterval := [⟨2, 190, 2, 2988394, 3890603, 6251791026, 6068347226, 0⟩, ⟨13, 243, 2, 3890604, 4486000, 166136425298, 165666484333, 0⟩, ⟨13, 243, 2, 4486001, 4550000, 166136425298, 165666484333, 0⟩]
private def mask_g10_4_23 (i : Nat) : Bool := (i == 2) || (i == 13)
private def pTbl_g10_4_23 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_61_27, tailRank_61_27)
  | 13 => (baseRank_83_39, tailRank_83_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_23 : Nat → Nat × Nat × Nat × Nat
  | 2 => (154350, 16703610, 6051990, 2139570300)
  | 13 => (425700, 67521000, 22903160, 12757871100)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_23 : checkProfileCanon true 23 10 4 ivs_g10_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_23) (ySt := yStLit)
    (pSt := pSt_g10_4_23) (mask := mask_g10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_61_27.symm
      · exact rank_eq_83_39.symm)
    (by
      intro i hi
      simp only [mask_g10_4_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_187_61_27.symm
      · exact groupStats_277_83_39.symm)
    (by decide +kernel)

private def ivs_g10_3_24 : List AQInterval := [⟨12, 279, 3, 3119465, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_24 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_3_24 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_44, tailRank_90_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_24 : Nat → Nat × Nat × Nat × Nat
  | 12 => (501255, 81331620, 29240535, 15630859560)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_24 : checkProfileCanon true 24 10 3 ivs_g10_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_24) (ySt := yStLit)
    (pSt := pSt_g10_3_24) (mask := mask_g10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_44.symm)
    (by
      intro i hi
      simp only [mask_g10_3_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_90_44.symm)
    (by decide +kernel)

private def ivs_g10_4_24 : List AQInterval := [⟨12, 280, 3, 3119465, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_24 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_4_24 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_43, tailRank_90_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_24 : Nat → Nat × Nat × Nat × Nat
  | 12 => (500544, 81215728, 29177258, 15608641136)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_24 : checkProfileCanon true 24 10 4 ivs_g10_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_24) (ySt := yStLit)
    (pSt := pSt_g10_4_24) (mask := mask_g10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_43.symm)
    (by
      intro i hi
      simp only [mask_g10_4_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_90_43.symm)
    (by decide +kernel)

private def ivs_g10_3_25 : List AQInterval := [⟨12, 281, 3, 3250536, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_25 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_3_25 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_44, tailRank_90_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_25 : Nat → Nat × Nat × Nat × Nat
  | 12 => (499140, 80737305, 29114010, 15463857045)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_25 : checkProfileCanon true 25 10 3 ivs_g10_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_25) (ySt := yStLit)
    (pSt := pSt_g10_3_25) (mask := mask_g10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_44.symm)
    (by
      intro i hi
      simp only [mask_g10_3_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_90_44.symm)
    (by decide +kernel)

private def ivs_g10_4_25 : List AQInterval := [⟨12, 282, 3, 3250536, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_25 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_4_25 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_43, tailRank_90_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_25 : Nat → Nat × Nat × Nat × Nat
  | 12 => (498432, 80622256, 29051000, 15441875504)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_25 : checkProfileCanon true 25 10 4 ivs_g10_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_25) (ySt := yStLit)
    (pSt := pSt_g10_4_25) (mask := mask_g10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_43.symm)
    (by
      intro i hi
      simp only [mask_g10_4_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_90_43.symm)
    (by decide +kernel)

private def ivs_g10_3_26 : List AQInterval := [⟨12, 283, 3, 3381607, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_26 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_3_26 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_44, tailRank_90_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_26 : Nat → Nat × Nat × Nat × Nat
  | 12 => (497025, 80145105, 28987485, 15298041045)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_26 : checkProfileCanon true 26 10 3 ivs_g10_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_26) (ySt := yStLit)
    (pSt := pSt_g10_3_26) (mask := mask_g10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_44.symm)
    (by
      intro i hi
      simp only [mask_g10_3_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_90_44.symm)
    (by decide +kernel)

private def ivs_g10_4_26 : List AQInterval := [⟨12, 284, 3, 3381607, 4486000, 0, 0, 0⟩, ⟨12, 288, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_26 (i : Nat) : Bool := (i == 12)
private def pTbl_g10_4_26 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_90_43, tailRank_90_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_26 : Nat → Nat × Nat × Nat × Nat
  | 12 => (496320, 80030896, 28924742, 15276294704)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_26 : checkProfileCanon true 26 10 4 ivs_g10_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_26) (ySt := yStLit)
    (pSt := pSt_g10_4_26) (mask := mask_g10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_90_43.symm)
    (by
      intro i hi
      simp only [mask_g10_4_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_90_43.symm)
    (by decide +kernel)

private def ivs_g10_3_27 : List AQInterval := [⟨9, 282, 3, 3512678, 4416955, 0, 0, 0⟩, ⟨12, 250, 2, 4416956, 4486000, 208655214624, 208322711244, 0⟩, ⟨12, 250, 2, 4486001, 4550000, 208655214624, 208322711244, 0⟩]
private def mask_g10_3_27 (i : Nat) : Bool := (i == 9) || (i == 12)
private def pTbl_g10_3_27 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_46, tailRank_94_46)
  | 12 => (baseRank_90_44, tailRank_90_44)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_27 : Nat → Nat × Nat × Nat × Nat
  | 9 => (527387, 84467131, 32071954, 15933957249)
  | 12 => (494910, 79555020, 28860960, 15133407330)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_27 : checkProfileCanon true 27 10 3 ivs_g10_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_27) (ySt := yStLit)
    (pSt := pSt_g10_3_27) (mask := mask_g10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_94_46.symm
      · exact rank_eq_90_44.symm)
    (by
      intro i hi
      simp only [mask_g10_3_27, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_275_94_46.symm
      · exact groupStats_278_90_44.symm)
    (by decide +kernel)

private def ivs_g10_4_27 : List AQInterval := [⟨9, 286, 3, 3512678, 4214755, 0, 0, 0⟩, ⟨12, 252, 2, 4214756, 4486000, 247679193888, 247334585184, 0⟩, ⟨12, 252, 2, 4486001, 4550000, 247679193888, 247334585184, 0⟩]
private def mask_g10_4_27 (i : Nat) : Bool := (i == 9) || (i == 12)
private def pTbl_g10_4_27 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_45, tailRank_94_45)
  | 12 => (baseRank_90_43, tailRank_90_43)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_27 : Nat → Nat × Nat × Nat × Nat
  | 9 => (526700, 84356525, 32008065, 15913147425)
  | 12 => (494208, 79441648, 28798484, 15111894512)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_27 : checkProfileCanon true 27 10 4 ivs_g10_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_27) (ySt := yStLit)
    (pSt := pSt_g10_4_27) (mask := mask_g10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_27, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_94_45.symm
      · exact rank_eq_90_43.symm)
    (by
      intro i hi
      simp only [mask_g10_4_27, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_275_94_45.symm
      · exact groupStats_278_90_43.symm)
    (by decide +kernel)

private def ivs_g10_3_28 : List AQInterval := [⟨9, 283, 3, 3643749, 4486000, 0, 0, 0⟩, ⟨9, 287, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_28 (i : Nat) : Bool := (i == 9)
private def pTbl_g10_3_28 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_94_46, tailRank_94_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_28 : Nat → Nat × Nat × Nat × Nat
  | 9 => (525084, 83833806, 31928040, 15759792874)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_28 : checkProfileCanon true 28 10 3 ivs_g10_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_28) (ySt := yStLit)
    (pSt := pSt_g10_3_28) (mask := mask_g10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_94_46.symm)
    (by
      intro i hi
      simp only [mask_g10_3_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_94_46.symm)
    (by decide +kernel)

private def ivs_g10_4_28 : List AQInterval := [⟨16, 315, 3, 3643749, 4486000, 0, 0, 0⟩, ⟨16, 315, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_28 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_4_28 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_49, tailRank_98_49)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_28 : Nat → Nat × Nat × Nat × Nat
  | 16 => (685000, 126546875, 43600200, 27806051875)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_28 : checkProfileCanon true 28 10 4 ivs_g10_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_28) (ySt := yStLit)
    (pSt := pSt_g10_4_28) (mask := mask_g10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_49.symm)
    (by
      intro i hi
      simp only [mask_g10_4_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_322_98_49.symm)
    (by decide +kernel)

private def ivs_g10_3_29 : List AQInterval := [⟨16, 315, 3, 3774820, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_29 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_3_29 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_50, tailRank_98_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_29 : Nat → Nat × Nat × Nat × Nat
  | 16 => (682500, 125741875, 43437275, 27546841875)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_29 : checkProfileCanon true 29 10 3 ivs_g10_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_29) (ySt := yStLit)
    (pSt := pSt_g10_3_29) (mask := mask_g10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_50.symm)
    (by
      intro i hi
      simp only [mask_g10_3_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_321_98_50.symm)
    (by decide +kernel)

private def ivs_g10_4_29 : List AQInterval := [⟨16, 315, 3, 3774820, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_29 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_4_29 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_49, tailRank_98_49)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_29 : Nat → Nat × Nat × Nat × Nat
  | 16 => (682500, 125741875, 43437275, 27546841875)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_29 : checkProfileCanon true 29 10 4 ivs_g10_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_29) (ySt := yStLit)
    (pSt := pSt_g10_4_29) (mask := mask_g10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_49.symm)
    (by
      intro i hi
      simp only [mask_g10_4_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_321_98_49.symm)
    (by decide +kernel)

private def ivs_g10_3_30 : List AQInterval := [⟨16, 315, 3, 3905891, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_30 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_3_30 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_50, tailRank_98_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_30 : Nat → Nat × Nat × Nat × Nat
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_30 : checkProfileCanon true 30 10 3 ivs_g10_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_30) (ySt := yStLit)
    (pSt := pSt_g10_3_30) (mask := mask_g10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_50.symm)
    (by
      intro i hi
      simp only [mask_g10_3_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_320_98_50.symm)
    (by decide +kernel)

private def ivs_g10_4_30 : List AQInterval := [⟨16, 315, 3, 3905891, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_30 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_4_30 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_49, tailRank_98_49)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_30 : Nat → Nat × Nat × Nat × Nat
  | 16 => (680000, 124939375, 43274350, 27289239375)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_30 : checkProfileCanon true 30 10 4 ivs_g10_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_30) (ySt := yStLit)
    (pSt := pSt_g10_4_30) (mask := mask_g10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_49.symm)
    (by
      intro i hi
      simp only [mask_g10_4_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_320_98_49.symm)
    (by decide +kernel)

private def ivs_g10_3_31 : List AQInterval := [⟨16, 316, 3, 4036962, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_31 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_3_31 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_50, tailRank_98_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_31 : Nat → Nat × Nat × Nat × Nat
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_31 : checkProfileCanon true 31 10 3 ivs_g10_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_31) (ySt := yStLit)
    (pSt := pSt_g10_3_31) (mask := mask_g10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_50.symm)
    (by
      intro i hi
      simp only [mask_g10_3_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_319_98_50.symm)
    (by decide +kernel)

private def ivs_g10_4_31 : List AQInterval := [⟨16, 316, 3, 4036962, 4486000, 0, 0, 0⟩, ⟨16, 323, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_4_31 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_49, tailRank_98_49)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_31 : Nat → Nat × Nat × Nat × Nat
  | 16 => (677500, 124139375, 43111425, 27033239375)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_31 : checkProfileCanon true 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_31) (ySt := yStLit)
    (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_49.symm)
    (by
      intro i hi
      simp only [mask_g10_4_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_319_98_49.symm)
    (by decide +kernel)

private def ivs_g10_3_32 : List AQInterval := [⟨16, 317, 3, 4168033, 4486000, 0, 0, 0⟩, ⟨16, 326, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_32 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_3_32 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_50, tailRank_98_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_32 : Nat → Nat × Nat × Nat × Nat
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_32 : checkProfileCanon true 32 10 3 ivs_g10_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_32) (ySt := yStLit)
    (pSt := pSt_g10_3_32) (mask := mask_g10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_50.symm)
    (by
      intro i hi
      simp only [mask_g10_3_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_318_98_50.symm)
    (by decide +kernel)

private def ivs_g10_4_32 : List AQInterval := [⟨16, 317, 3, 4168033, 4486000, 0, 0, 0⟩, ⟨16, 326, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_4_32 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_49, tailRank_98_49)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_32 : Nat → Nat × Nat × Nat × Nat
  | 16 => (675000, 123341875, 42948500, 26778836875)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_32 : checkProfileCanon true 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_32) (ySt := yStLit)
    (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_49.symm)
    (by
      intro i hi
      simp only [mask_g10_4_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_318_98_49.symm)
    (by decide +kernel)

private def ivs_g10_4_6 : List AQInterval := [⟨14, 244, 4, 760187, 1135118, 0, 0, 0⟩, ⟨0, 147, 2, 1135119, 2252171, 19870453615, 19761793254, 0⟩, ⟨0, 147, 2, 2252172, 2411589, 0, 0, 0⟩, ⟨8, 189, 0, 2411590, 4486000, 438400000000, 438312977600, 0⟩, ⟨8, 189, 0, 4486001, 4550000, 438400000000, 438312977600, 0⟩]
private def mask_g10_4_6 (i : Nat) : Bool := (i == 0) || (i == 8) || (i == 14)
private def pTbl_g10_4_6 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_48_21, tailRank_48_21)
  | 8 => (baseRank_78_39, tailRank_78_39)
  | 14 => (baseRank_78_36, tailRank_78_36)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_6 : Nat → Nat × Nat × Nat × Nat
  | 0 => (93016, 9176090, 2876643, 1086852998)
  | 8 => (384000, 60650800, 19479200, 11473695600)
  | 14 => (405705, 67133836, 20547617, 13361571202)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_6 : checkProfileCanon true 6 10 4 ivs_g10_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_6) (ySt := yStLit)
    (pSt := pSt_g10_4_6) (mask := mask_g10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_48_21.symm
      · exact rank_eq_78_39.symm
      · exact rank_eq_78_36.symm)
    (by
      intro i hi
      simp only [mask_g10_4_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_174_48_21.symm
      · exact groupStats_278_78_39.symm
      · exact groupStats_293_78_36.symm)
    (by decide +kernel)

private def ivs_g10_3_7 : List AQInterval := [⟨13, 255, 4, 891258, 2130055, 0, 0, 0⟩, ⟨13, 255, 3, 2130056, 2139949, 0, 0, 0⟩, ⟨13, 233, 2, 2139950, 4123712, 406642078085, 406148266934, 0⟩, ⟨13, 233, 2, 4123713, 4139434, 0, 0, 0⟩, ⟨13, 186, 0, 4139435, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_7 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_3_7 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_40, tailRank_83_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_7 : Nat → Nat × Nat × Nat × Nat
  | 13 => (455510, 75912320, 24571710, 15139596450)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_7 : checkProfileCanon true 7 10 3 ivs_g10_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_7) (ySt := yStLit)
    (pSt := pSt_g10_3_7) (mask := mask_g10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_293_83_40.symm)
    (by decide +kernel)

private def ivs_g10_4_7 : List AQInterval := [⟨0, 146, 2, 891258, 1880424, 31114280110, 31004503799, 0⟩, ⟨0, 147, 2, 1880425, 1935169, 0, 0, 0⟩, ⟨0, 156, 2, 1935170, 2977648, 0, 0, 0⟩, ⟨0, 157, 2, 2977649, 3021080, 0, 0, 0⟩, ⟨0, 158, 2, 3021081, 3025554, 0, 0, 0⟩, ⟨0, 115, 0, 3025555, 4486000, 184800000000, 184781658600, 0⟩, ⟨0, 115, 0, 4486001, 4550000, 184800000000, 184781658600, 0⟩]
private def mask_g10_4_7 (i : Nat) : Bool := (i == 0)
private def pTbl_g10_4_7 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_48_21, tailRank_48_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_7 : Nat → Nat × Nat × Nat × Nat
  | 0 => (92400, 9068906, 2857162, 1068202982)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_7 : checkProfileCanon true 7 10 4 ivs_g10_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_7) (ySt := yStLit)
    (pSt := pSt_g10_4_7) (mask := mask_g10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_48_21.symm)
    (by
      intro i hi
      simp only [mask_g10_4_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_173_48_21.symm)
    (by decide +kernel)

private def ivs_g10_3_8 : List AQInterval := [⟨13, 250, 4, 1022329, 1910165, 0, 0, 0⟩, ⟨13, 250, 3, 1910166, 1927382, 176662839094, 176184425510, 0⟩, ⟨13, 254, 3, 1927383, 3655153, 108961137206, 108270144925, 0⟩, ⟨13, 254, 3, 3655154, 3664812, 0, 0, 0⟩, ⟨13, 186, 0, 3664813, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g10_3_8 (i : Nat) : Bool := (i == 13)
private def pTbl_g10_3_8 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_83_40, tailRank_83_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_8 : Nat → Nat × Nat × Nat × Nat
  | 13 => (453706, 75383748, 24472244, 14984724854)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_8 : checkProfileCanon true 8 10 3 ivs_g10_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_8) (ySt := yStLit)
    (pSt := pSt_g10_3_8) (mask := mask_g10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_40.symm)
    (by
      intro i hi
      simp only [mask_g10_3_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_292_83_40.symm)
    (by decide +kernel)

private def ivs_g10_4_8 : List AQInterval := [⟨0, 149, 2, 1022329, 2171236, 22019306279, 21910432644, 0⟩, ⟨0, 149, 2, 2171237, 2207607, 0, 0, 0⟩, ⟨0, 158, 2, 2207608, 2999034, 0, 0, 0⟩, ⟨0, 159, 2, 2999035, 3030904, 0, 0, 0⟩, ⟨0, 160, 2, 3030905, 3036507, 0, 0, 0⟩, ⟨0, 117, 0, 3036508, 4486000, 189728000000, 189709169496, 0⟩, ⟨0, 117, 0, 4486001, 4550000, 189728000000, 189709169496, 0⟩]
private def mask_g10_4_8 (i : Nat) : Bool := (i == 0)
private def pTbl_g10_4_8 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_48_21, tailRank_48_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_8 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91784, 8962338, 2837681, 1049766718)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_8 : checkProfileCanon true 8 10 4 ivs_g10_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_8) (ySt := yStLit)
    (pSt := pSt_g10_4_8) (mask := mask_g10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_48_21.symm)
    (by
      intro i hi
      simp only [mask_g10_4_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_172_48_21.symm)
    (by decide +kernel)

private def ivs_g10_3_9 : List AQInterval := [⟨0, 149, 2, 1153400, 2199415, 23609649917, 23500618440, 0⟩, ⟨0, 149, 2, 2199416, 2249188, 0, 0, 0⟩, ⟨0, 159, 2, 2249189, 3129998, 0, 0, 0⟩, ⟨0, 160, 2, 3129999, 3134993, 0, 0, 0⟩, ⟨0, 118, 0, 3134994, 4486000, 191268000000, 191249016651, 0⟩, ⟨0, 118, 0, 4486001, 4550000, 191268000000, 191249016651, 0⟩]
private def mask_g10_3_9 (i : Nat) : Bool := (i == 0)
private def pTbl_g10_3_9 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_48_22, tailRank_48_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_9 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91908, 8928531, 2852230, 1039928049)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_9 : checkProfileCanon true 9 10 3 ivs_g10_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_9) (ySt := yStLit)
    (pSt := pSt_g10_3_9) (mask := mask_g10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_48_22.symm)
    (by
      intro i hi
      simp only [mask_g10_3_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_171_48_22.symm)
    (by decide +kernel)

private def ivs_g10_4_9 : List AQInterval := [⟨0, 151, 2, 1153400, 2353740, 14101575954, 13993488154, 0⟩, ⟨0, 151, 2, 2353741, 2384579, 0, 0, 0⟩, ⟨0, 159, 2, 2384580, 2949307, 0, 0, 0⟩, ⟨0, 160, 2, 2949308, 2956312, 0, 0, 0⟩, ⟨0, 124, 0, 2956313, 4486000, 204257341574, 204280468350, 0⟩, ⟨0, 124, 0, 4486001, 4550000, 204257341574, 204280468350, 0⟩]
private def mask_g10_4_9 (i : Nat) : Bool := (i == 0)
private def pTbl_g10_4_9 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_48_21, tailRank_48_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_9 : Nat → Nat × Nat × Nat × Nat
  | 0 => (91168, 8856386, 2818200, 1031542974)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_9 : checkProfileCanon true 9 10 4 ivs_g10_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_9) (ySt := yStLit)
    (pSt := pSt_g10_4_9) (mask := mask_g10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_48_21.symm)
    (by
      intro i hi
      simp only [mask_g10_4_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_171_48_21.symm)
    (by decide +kernel)

private def ivs_g10_3_33 : List AQInterval := [⟨16, 330, 3, 4299104, 4550000, 0, 0, 0⟩]
private def mask_g10_3_33 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_3_33 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_50, tailRank_98_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_3_33 : Nat → Nat × Nat × Nat × Nat
  | 16 => (672500, 122546875, 42785575, 26526026875)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_3_33 : checkProfileCanon true 33 10 3 ivs_g10_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3_33) (ySt := yStLit)
    (pSt := pSt_g10_3_33) (mask := mask_g10_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_50.symm)
    (by
      intro i hi
      simp only [mask_g10_3_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_317_98_50.symm)
    (by decide +kernel)

private def ivs_g10_4_33 : List AQInterval := [⟨16, 330, 3, 4299104, 4550000, 0, 0, 0⟩]
private def mask_g10_4_33 (i : Nat) : Bool := (i == 16)
private def pTbl_g10_4_33 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_98_49, tailRank_98_49)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g10_4_33 : Nat → Nat × Nat × Nat × Nat
  | 16 => (672500, 122546875, 42785575, 26526026875)
  | _ => (0, 0, 0, 0)
theorem standard_H12_g10_4_33 : checkProfileCanon true 33 10 4 ivs_g10_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4_33) (ySt := yStLit)
    (pSt := pSt_g10_4_33) (mask := mask_g10_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g10_4_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_98_49.symm)
    (by
      intro i hi
      simp only [mask_g10_4_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_317_98_49.symm)
    (by decide +kernel)

theorem groupHi_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g10_3_7, standard_H12_g10_3_7⟩
  | 8 => exact ⟨ivs_g10_3_8, standard_H12_g10_3_8⟩
  | 9 => exact ⟨ivs_g10_3_9, standard_H12_g10_3_9⟩
  | 10 => exact ⟨ivs_g10_3_10, standard_H12_g10_3_10⟩
  | 11 => exact ⟨ivs_g10_3_11, standard_H12_g10_3_11⟩
  | 12 => exact ⟨ivs_g10_3_12, standard_H12_g10_3_12⟩
  | 13 => exact ⟨ivs_g10_3_13, standard_H12_g10_3_13⟩
  | 14 => exact ⟨ivs_g10_3_14, standard_H12_g10_3_14⟩
  | 15 => exact ⟨ivs_g10_3_15, standard_H12_g10_3_15⟩
  | 16 => exact ⟨ivs_g10_3_16, standard_H12_g10_3_16⟩
  | 17 => exact ⟨ivs_g10_3_17, standard_H12_g10_3_17⟩
  | 18 => exact ⟨ivs_g10_3_18, standard_H12_g10_3_18⟩
  | 19 => exact ⟨ivs_g10_3_19, standard_H12_g10_3_19⟩
  | 20 => exact ⟨ivs_g10_3_20, standard_H12_g10_3_20⟩
  | 21 => exact ⟨ivs_g10_3_21, standard_H12_g10_3_21⟩
  | 22 => exact ⟨ivs_g10_3_22, standard_H12_g10_3_22⟩
  | 23 => exact ⟨ivs_g10_3_23, standard_H12_g10_3_23⟩
  | 24 => exact ⟨ivs_g10_3_24, standard_H12_g10_3_24⟩
  | 25 => exact ⟨ivs_g10_3_25, standard_H12_g10_3_25⟩
  | 26 => exact ⟨ivs_g10_3_26, standard_H12_g10_3_26⟩
  | 27 => exact ⟨ivs_g10_3_27, standard_H12_g10_3_27⟩
  | 28 => exact ⟨ivs_g10_3_28, standard_H12_g10_3_28⟩
  | 29 => exact ⟨ivs_g10_3_29, standard_H12_g10_3_29⟩
  | 30 => exact ⟨ivs_g10_3_30, standard_H12_g10_3_30⟩
  | 31 => exact ⟨ivs_g10_3_31, standard_H12_g10_3_31⟩
  | 32 => exact ⟨ivs_g10_3_32, standard_H12_g10_3_32⟩
  | 33 => exact ⟨ivs_g10_3_33, standard_H12_g10_3_33⟩
  | _ + 34 => omega

theorem groupHi_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g10_4_6, standard_H12_g10_4_6⟩
  | 7 => exact ⟨ivs_g10_4_7, standard_H12_g10_4_7⟩
  | 8 => exact ⟨ivs_g10_4_8, standard_H12_g10_4_8⟩
  | 9 => exact ⟨ivs_g10_4_9, standard_H12_g10_4_9⟩
  | 10 => exact ⟨ivs_g10_4_10, standard_H12_g10_4_10⟩
  | 11 => exact ⟨ivs_g10_4_11, standard_H12_g10_4_11⟩
  | 12 => exact ⟨ivs_g10_4_12, standard_H12_g10_4_12⟩
  | 13 => exact ⟨ivs_g10_4_13, standard_H12_g10_4_13⟩
  | 14 => exact ⟨ivs_g10_4_14, standard_H12_g10_4_14⟩
  | 15 => exact ⟨ivs_g10_4_15, standard_H12_g10_4_15⟩
  | 16 => exact ⟨ivs_g10_4_16, standard_H12_g10_4_16⟩
  | 17 => exact ⟨ivs_g10_4_17, standard_H12_g10_4_17⟩
  | 18 => exact ⟨ivs_g10_4_18, standard_H12_g10_4_18⟩
  | 19 => exact ⟨ivs_g10_4_19, standard_H12_g10_4_19⟩
  | 20 => exact ⟨ivs_g10_4_20, standard_H12_g10_4_20⟩
  | 21 => exact ⟨ivs_g10_4_21, standard_H12_g10_4_21⟩
  | 22 => exact ⟨ivs_g10_4_22, standard_H12_g10_4_22⟩
  | 23 => exact ⟨ivs_g10_4_23, standard_H12_g10_4_23⟩
  | 24 => exact ⟨ivs_g10_4_24, standard_H12_g10_4_24⟩
  | 25 => exact ⟨ivs_g10_4_25, standard_H12_g10_4_25⟩
  | 26 => exact ⟨ivs_g10_4_26, standard_H12_g10_4_26⟩
  | 27 => exact ⟨ivs_g10_4_27, standard_H12_g10_4_27⟩
  | 28 => exact ⟨ivs_g10_4_28, standard_H12_g10_4_28⟩
  | 29 => exact ⟨ivs_g10_4_29, standard_H12_g10_4_29⟩
  | 30 => exact ⟨ivs_g10_4_30, standard_H12_g10_4_30⟩
  | 31 => exact ⟨ivs_g10_4_31, standard_H12_g10_4_31⟩
  | 32 => exact ⟨ivs_g10_4_32, standard_H12_g10_4_32⟩
  | 33 => exact ⟨ivs_g10_4_33, standard_H12_g10_4_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
