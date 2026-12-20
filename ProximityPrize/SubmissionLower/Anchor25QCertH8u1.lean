import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g8_1_0 := baseRank_92_46
private abbrev pT_g8_1_0 := tailRank_92_46
private theorem hpT_g8_1_0 : buildWUTables 92 46 = (pB_g8_1_0, pT_g8_1_0) := rank_eq_92_46
private abbrev pB_g8_1_1 := baseRank_63_30
private abbrev pT_g8_1_1 := tailRank_63_30
private theorem hpT_g8_1_1 : buildWUTables 63 30 = (pB_g8_1_1, pT_g8_1_1) := rank_eq_63_30
private abbrev pB_g8_1_2 := baseRank_85_42
private abbrev pT_g8_1_2 := tailRank_85_42
private theorem hpT_g8_1_2 : buildWUTables 85 42 = (pB_g8_1_2, pT_g8_1_2) := rank_eq_85_42
private abbrev pB_g8_1_8 := baseRank_72_35
private abbrev pT_g8_1_8 := tailRank_72_35
private theorem hpT_g8_1_8 : buildWUTables 72 35 = (pB_g8_1_8, pT_g8_1_8) := rank_eq_72_35
private abbrev pB_g8_1_11 := baseRank_80_42
private abbrev pT_g8_1_11 := tailRank_80_42
private theorem hpT_g8_1_11 : buildWUTables 80 42 = (pB_g8_1_11, pT_g8_1_11) := rank_eq_80_42
private abbrev pB_g8_1_21 := baseRank_83_41
private abbrev pT_g8_1_21 := tailRank_83_41
private theorem hpT_g8_1_21 : buildWUTables 83 41 = (pB_g8_1_21, pT_g8_1_21) := rank_eq_83_41
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_1_0, pT_g8_1_0)
  | 1 => (pB_g8_1_1, pT_g8_1_1)
  | 2 => (pB_g8_1_2, pT_g8_1_2)
  | 8 => (pB_g8_1_8, pT_g8_1_8)
  | 11 => (pB_g8_1_11, pT_g8_1_11)
  | 21 => (pB_g8_1_21, pT_g8_1_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_2 : statsWU 293 85 42 = (475838, 79523598, 26288394, 15873172392) := groupStats_293_85_42
private def ivs_g8_1_7 : List AQInterval := [⟨2, 261, 5, 900744, 1959804, 0, 0, 0⟩, ⟨2, 247, 3, 1959805, 3451079, 236578285857, 235317657899, 0⟩, ⟨2, 292, 3, 3451080, 6560000, 0, 0, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475838, 79523598, 26288394, 15873172392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_7 : checkProfileCanon true 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_7_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_8_2 : statsWU 292 85 42 = (473946, 78969242, 26181496, 15710746084) := groupStats_292_85_42
private def ivs_g8_1_8 : List AQInterval := [⟨2, 255, 5, 1031815, 1653335, 0, 0, 0⟩, ⟨2, 258, 4, 1653336, 2852963, 66709673773, 65631730706, 0⟩, ⟨2, 237, 2, 2852964, 6560000, 0, 0, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (473946, 78969242, 26181496, 15710746084)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_8 : checkProfileCanon true 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_8_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_9_2 : statsWU 291 85 42 = (472054, 78416778, 26074598, 15549426596) := groupStats_291_85_42
private def ivs_g8_1_9 : List AQInterval := [⟨2, 258, 5, 1162886, 1469365, 0, 0, 0⟩, ⟨2, 249, 4, 1469366, 2318746, 123453342090, 121519289445, 0⟩, ⟨2, 255, 3, 2318747, 3980589, 166762261565, 165880240362, 0⟩, ⟨2, 296, 3, 3980590, 6560000, 0, 0, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (472054, 78416778, 26074598, 15549426596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_9 : checkProfileCanon true 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_9_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_10_0 : statsWU 295 92 46 = (552250, 93752169, 32968338, 18893314129) := groupStats_295_92_46
private def ivs_g8_1_10 : List AQInterval := [⟨0, 266, 5, 1293957, 1954308, 0, 0, 0⟩, ⟨0, 266, 4, 1954309, 3081348, 67846126277, 66187368137, 0⟩, ⟨0, 242, 2, 3081349, 6560000, 0, 0, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552250, 93752169, 32968338, 18893314129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_10 : checkProfileCanon true 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_10_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_11_11 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_42
private def ivs_g8_1_11 : List AQInterval := [⟨11, 250, 4, 1425028, 2723147, 13076734080, 12288323813, 0⟩, ⟨11, 231, 2, 2723148, 5340547, 161394104336, 160962036782, 0⟩, ⟨11, 297, 3, 5340548, 6560000, 0, 0, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_11 : checkProfileCanon true 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_12_11 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private def ivs_g8_1_12 : List AQInterval := [⟨11, 254, 4, 1556099, 2827203, 3686693387, 2907303440, 0⟩, ⟨11, 231, 2, 2827204, 5334539, 151071710687, 150654163175, 0⟩, ⟨11, 300, 3, 5334540, 6560000, 0, 0, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_12 : checkProfileCanon true 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_13_2 : statsWU 287 85 42 = (464486, 76225842, 25647006, 14915141164) := groupStats_287_85_42
private def ivs_g8_1_13 : List AQInterval := [⟨2, 263, 4, 1687170, 2800416, 76377479869, 74852566393, 0⟩, ⟨2, 265, 3, 2800417, 4500123, 111810008015, 110869645503, 0⟩, ⟨2, 303, 3, 4500124, 6560000, 0, 0, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464486, 76225842, 25647006, 14915141164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_13 : checkProfileCanon true 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_14_2 : statsWU 286 85 42 = (462594, 75682838, 25540108, 14759299016) := groupStats_286_85_42
private def ivs_g8_1_14 : List AQInterval := [⟨2, 268, 4, 1818241, 2995488, 51456234653, 49833398179, 0⟩, ⟨2, 269, 3, 2995489, 4781574, 67350908243, 66443556286, 0⟩, ⟨2, 304, 3, 4781575, 6560000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462594, 75682838, 25540108, 14759299016)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_14 : checkProfileCanon true 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_14_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_15_2 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) := groupStats_285_85_42
private def ivs_g8_1_15 : List AQInterval := [⟨2, 272, 4, 1949312, 3145109, 27022631362, 25828889111, 0⟩, ⟨2, 242, 2, 3145110, 5009044, 330121196328, 329361425444, 0⟩, ⟨2, 305, 3, 5009045, 6560000, 0, 0, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_15 : checkProfileCanon true 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_15_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_16_2 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) := groupStats_284_85_42
private def ivs_g8_1_16 : List AQInterval := [⟨2, 276, 4, 2080383, 3268853, 7281121832, 6355311587, 0⟩, ⟨2, 243, 2, 3268854, 5101706, 309979460225, 309283297363, 0⟩, ⟨2, 307, 3, 5101707, 6560000, 0, 0, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_16 : checkProfileCanon true 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_16_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_17_2 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) := groupStats_283_85_42
private def ivs_g8_1_17 : List AQInterval := [⟨2, 280, 4, 2211454, 3268916, 0, 0, 0⟩, ⟨2, 274, 3, 3268917, 5028735, 29725845994, 28973813886, 0⟩, ⟨2, 308, 3, 5028736, 6560000, 0, 0, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456918, 74065178, 25219414, 14298262132)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_17 : checkProfileCanon true 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_17_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_18_0 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) := groupStats_287_92_46
private def ivs_g8_1_18 : List AQInterval := [⟨0, 283, 4, 2342525, 3457898, 24939863244, 23467181258, 0⟩, ⟨0, 282, 3, 3457899, 5280145, 76746463817, 75761426507, 0⟩, ⟨0, 306, 3, 5280146, 6560000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534578, 88600781, 31887338, 17391591749)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_18 : checkProfileCanon true 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_19_0 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) := groupStats_286_92_46
private def ivs_g8_1_19 : List AQInterval := [⟨0, 288, 4, 2473596, 3597994, 6014449401, 4924085498, 0⟩, ⟨0, 284, 3, 3597995, 5446914, 27197024885, 26328132418, 0⟩, ⟨0, 307, 3, 5446915, 6560000, 0, 0, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532369, 87966798, 31752213, 17209638628)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_19 : checkProfileCanon true 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_20_0 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) := groupStats_285_92_46
private def ivs_g8_1_20 : List AQInterval := [⟨0, 287, 4, 2604667, 3430146, 0, 0, 0⟩, ⟨0, 280, 3, 3430147, 5091740, 84362143973, 83300890595, 0⟩, ⟨0, 308, 3, 5091741, 6560000, 0, 0, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530160, 87335024, 31617088, 17028951264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_20 : checkProfileCanon true 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_20_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_21_0 : statsWU 284 92 46 = (527951, 86705459, 31481963, 16849525239) := groupStats_284_92_46
private theorem hst_g8_1_21_11 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_42
private def ivs_g8_1_21 : List AQInterval := [⟨0, 288, 4, 2735738, 2966919, 0, 0, 0⟩, ⟨11, 257, 3, 2966920, 4318758, 29116698458, 28073221979, 0⟩, ⟨11, 242, 2, 4318759, 6560000, 0, 0, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527951, 86705459, 31481963, 16849525239)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_21 : checkProfileCanon true 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_21_0.symm | inr hi => subst hi; exact hst_g8_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_22_0 : statsWU 283 92 46 = (525742, 86078103, 31346838, 16671356135) := groupStats_283_92_46
private theorem hst_g8_1_22_11 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_42
private def ivs_g8_1_22 : List AQInterval := [⟨0, 292, 4, 2866809, 2952042, 0, 0, 0⟩, ⟨11, 256, 3, 2952043, 4091391, 43788167761, 42471609734, 0⟩, ⟨11, 245, 2, 4091392, 6560000, 55971958025, 55531292879, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525742, 86078103, 31346838, 16671356135)
  | 11 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_22 : checkProfileCanon true 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_22_0.symm | inr hi => subst hi; exact hst_g8_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_23_11 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_42
private def ivs_g8_1_23 : List AQInterval := [⟨11, 259, 3, 2997880, 4119864, 46397470622, 44309608979, 0⟩, ⟨11, 247, 2, 4119865, 6516072, 81803341486, 81242878476, 0⟩, ⟨11, 258, 2, 6516073, 6560000, 0, 0, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_23 : checkProfileCanon true 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_24_11 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_42
private def ivs_g8_1_24 : List AQInterval := [⟨11, 263, 3, 3128951, 4463456, 21872262593, 20549315723, 0⟩, ⟨11, 243, 2, 4463457, 6560000, 0, 0, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_24 : checkProfileCanon true 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_25_11 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_42
private def ivs_g8_1_25 : List AQInterval := [⟨11, 266, 3, 3260022, 4632025, 8887449105, 8043021354, 0⟩, ⟨11, 244, 2, 4632026, 6560000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_25 : checkProfileCanon true 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_26_11 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_42
private def ivs_g8_1_26 : List AQInterval := [⟨11, 269, 3, 3391093, 4752877, 0, 0, 0⟩, ⟨11, 244, 2, 4752878, 6560000, 0, 0, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_26 : checkProfileCanon true 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_27_2 : statsWU 273 85 42 = (437998, 68795958, 24150434, 12830628272) := groupStats_273_85_42
private def ivs_g8_1_27 : List AQInterval := [⟨2, 279, 3, 3522164, 4627641, 89148164174, 87072149167, 0⟩, ⟨2, 257, 2, 4627642, 6560000, 66519568811, 66058837719, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437998, 68795958, 24150434, 12830628272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_27 : checkProfileCanon true 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_28_2 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_42
private def ivs_g8_1_28 : List AQInterval := [⟨2, 282, 3, 3653235, 4942037, 36787515995, 35338923045, 0⟩, ⟨2, 257, 2, 4942038, 6560000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436106, 68279442, 24043536, 12689619404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_28 : checkProfileCanon true 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_29_2 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_42
private def ivs_g8_1_29 : List AQInterval := [⟨2, 286, 3, 3784306, 5126040, 21967241001, 20996278480, 0⟩, ⟨2, 257, 2, 5126041, 6560000, 0, 0, 0⟩]
private def mask_g8_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434214, 67764818, 23936638, 12549641676)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_29 : checkProfileCanon true 29 8 1 ivs_g8_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_29) (mask := mask_g8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_30_2 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) := groupStats_270_85_42
private def ivs_g8_1_30 : List AQInterval := [⟨2, 289, 3, 3915377, 5278210, 2017212433, 1305450003, 0⟩, ⟨2, 257, 2, 5278211, 6560000, 0, 0, 0⟩]
private def mask_g8_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432322, 67252086, 23829740, 12410691304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_30 : checkProfileCanon true 30 8 1 ivs_g8_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_30) (mask := mask_g8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_31_2 : statsWU 269 85 42 = (430430, 66741246, 23722842, 12272764504) := groupStats_269_85_42
private def ivs_g8_1_31 : List AQInterval := [⟨2, 293, 3, 4046448, 5376456, 0, 0, 0⟩, ⟨2, 258, 2, 5376457, 6560000, 0, 0, 0⟩]
private def mask_g8_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430430, 66741246, 23722842, 12272764504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_31 : checkProfileCanon true 31 8 1 ivs_g8_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_31) (mask := mask_g8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_32_2 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) := groupStats_268_85_42
private def ivs_g8_1_32 : List AQInterval := [⟨2, 296, 3, 4177519, 5328733, 0, 0, 0⟩, ⟨2, 259, 2, 5328734, 6560000, 0, 0, 0⟩]
private def mask_g8_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_32 : checkProfileCanon true 32 8 1 ivs_g8_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_32) (mask := mask_g8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_33_1 : statsWU 177 63 30 = (154411, 16004463, 6267704, 1948544029) := groupStats_177_63_30
private def ivs_g8_1_33 : List AQInterval := [⟨1, 207, 2, 4308590, 5468517, 274146855, 92681511, 0⟩, ⟨1, 170, 1, 5468518, 6560000, 68376442543, 68258638081, 0⟩]
private def mask_g8_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_g8_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154411, 16004463, 6267704, 1948544029)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_33 : checkProfileCanon true 33 8 1 ivs_g8_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_33) (mask := mask_g8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_1.symm)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_33_1.symm)
    (by decide +kernel)

private theorem hst_g8_1_34_0 : statsWU 271 92 46 = (499234, 78722133, 29725338, 14629758573) := groupStats_271_92_46
private def ivs_g8_1_34 : List AQInterval := [⟨0, 308, 3, 4439661, 5928387, 0, 0, 0⟩, ⟨0, 267, 2, 5928388, 6560000, 0, 0, 0⟩]
private def mask_g8_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499234, 78722133, 29725338, 14629758573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_34 : checkProfileCanon true 34 8 1 ivs_g8_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_34) (mask := mask_g8_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_35_0 : statsWU 270 92 46 = (497025, 78123494, 29590213, 14467527404) := groupStats_270_92_46
private def ivs_g8_1_35 : List AQInterval := [⟨0, 308, 3, 4570732, 5758512, 0, 0, 0⟩, ⟨0, 265, 2, 5758513, 6560000, 0, 0, 0⟩]
private def mask_g8_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497025, 78123494, 29590213, 14467527404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_35 : checkProfileCanon true 35 8 1 ivs_g8_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_35) (mask := mask_g8_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_36_0 : statsWU 269 92 46 = (494816, 77527064, 29455088, 14306491304) := groupStats_269_92_46
private def ivs_g8_1_36 : List AQInterval := [⟨0, 303, 3, 4701803, 5256688, 0, 0, 0⟩, ⟨0, 264, 2, 5256689, 6560000, 57696126078, 57215401200, 0⟩]
private def mask_g8_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494816, 77527064, 29455088, 14306491304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_36 : checkProfileCanon true 36 8 1 ivs_g8_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_36) (mask := mask_g8_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_37_0 : statsWU 268 92 46 = (492607, 76932843, 29319963, 14146645855) := groupStats_268_92_46
private theorem hst_g8_1_37_11 : statsWU 247 80 42 = (349648, 49939148, 18120360, 8442015620) := groupStats_247_80_42
private def ivs_g8_1_37 : List AQInterval := [⟨0, 307, 3, 4832874, 5059074, 0, 0, 0⟩, ⟨11, 253, 2, 5059075, 6560000, 43947911955, 43145476239, 0⟩]
private def mask_g8_1_37 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492607, 76932843, 29319963, 14146645855)
  | 11 => (349648, 49939148, 18120360, 8442015620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_37 : checkProfileCanon true 37 8 1 ivs_g8_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_37) (mask := mask_g8_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_37_0.symm | inr hi => subst hi; exact hst_g8_1_37_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_38_8 : statsWU 179 72 35 = (196992, 21020574, 9108060, 2605793874) := groupStats_179_72_35
private def ivs_g8_1_38 : List AQInterval := [⟨8, 211, 2, 4963945, 6560000, 0, 0, 0⟩]
private def mask_g8_1_38 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196992, 21020574, 9108060, 2605793874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_38 : checkProfileCanon true 38 8 1 ivs_g8_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_38) (mask := mask_g8_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_38_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_39_21 : statsWU 235 83 41 = (351267, 48290935, 18834774, 7798853713) := groupStats_235_83_41
private def ivs_g8_1_39 : List AQInterval := [⟨21, 254, 2, 5095016, 6238120, 70034503101, 68767793654, 0⟩, ⟨21, 253, 2, 6238121, 6560000, 0, 0, 0⟩]
private def mask_g8_1_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (351267, 48290935, 18834774, 7798853713)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_39 : checkProfileCanon true 39 8 1 ivs_g8_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_39) (mask := mask_g8_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_40_21 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) := groupStats_234_83_41
private def ivs_g8_1_40 : List AQInterval := [⟨21, 256, 2, 5226087, 6560000, 41625287397, 41041047454, 0⟩]
private def mask_g8_1_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (349461, 47866525, 18735143, 7699117363)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_40 : checkProfileCanon true 40 8 1 ivs_g8_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_40) (mask := mask_g8_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_41_21 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) := groupStats_233_83_41
private def ivs_g8_1_41 : List AQInterval := [⟨21, 255, 2, 5357158, 6560000, 14724269380, 14343530816, 0⟩]
private def mask_g8_1_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347655, 47443921, 18635512, 7600228027)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_41 : checkProfileCanon true 41 8 1 ivs_g8_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_41) (mask := mask_g8_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_41_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_42_11 : statsWU 242 80 42 = (341243, 47879923, 17673460, 7937488685) := groupStats_242_80_42
private def ivs_g8_1_42 : List AQInterval := [⟨11, 260, 2, 5488229, 6560000, 32643681510, 31702079648, 0⟩]
private def mask_g8_1_42 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (341243, 47879923, 17673460, 7937488685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_42 : checkProfileCanon true 42 8 1 ivs_g8_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_42) (mask := mask_g8_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_42_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_43_11 : statsWU 241 80 42 = (339562, 47473121, 17584080, 7839042601) := groupStats_241_80_42
private def ivs_g8_1_43 : List AQInterval := [⟨11, 259, 2, 5619300, 6560000, 19115938171, 18667533209, 0⟩]
private def mask_g8_1_43 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339562, 47473121, 17584080, 7839042601)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_43 : checkProfileCanon true 43 8 1 ivs_g8_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_43) (mask := mask_g8_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_43_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_44_0 : statsWU 261 92 46 = (477144, 72835148, 28374088, 13060694828) := groupStats_261_92_46
private def ivs_g8_1_44 : List AQInterval := [⟨0, 273, 2, 5750371, 6560000, 124379696430, 123375895785, 0⟩]
private def mask_g8_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (477144, 72835148, 28374088, 13060694828)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_44 : checkProfileCanon true 44 8 1 ivs_g8_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_44) (mask := mask_g8_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_45_2 : statsWU 255 85 42 = (403942, 59788146, 22226270, 10447145324) := groupStats_255_85_42
private def ivs_g8_1_45 : List AQInterval := [⟨2, 275, 2, 5881442, 6560000, 86266574544, 82653088587, 0⟩]
private def mask_g8_1_45 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403942, 59788146, 22226270, 10447145324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_45 : checkProfileCanon true 45 8 1 ivs_g8_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_45) (mask := mask_g8_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_45_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_46_2 : statsWU 254 85 42 = (402050, 59305686, 22119372, 10324118024) := groupStats_254_85_42
private def ivs_g8_1_46 : List AQInterval := [⟨2, 273, 2, 6012513, 6560000, 46098285602, 45653732289, 0⟩]
private def mask_g8_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (402050, 59305686, 22119372, 10324118024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_46 : checkProfileCanon true 46 8 1 ivs_g8_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_46) (mask := mask_g8_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, hpr_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, hpr_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, hpr_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, hpr_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, hpr_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, hpr_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, hpr_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, hpr_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, hpr_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, hpr_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, hpr_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, hpr_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, hpr_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, hpr_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, hpr_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, hpr_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, hpr_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, hpr_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, hpr_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, hpr_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, hpr_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, hpr_g8_1_28⟩
  | 29 => exact ⟨ivs_g8_1_29, hpr_g8_1_29⟩
  | 30 => exact ⟨ivs_g8_1_30, hpr_g8_1_30⟩
  | 31 => exact ⟨ivs_g8_1_31, hpr_g8_1_31⟩
  | 32 => exact ⟨ivs_g8_1_32, hpr_g8_1_32⟩
  | 33 => exact ⟨ivs_g8_1_33, hpr_g8_1_33⟩
  | 34 => exact ⟨ivs_g8_1_34, hpr_g8_1_34⟩
  | 35 => exact ⟨ivs_g8_1_35, hpr_g8_1_35⟩
  | 36 => exact ⟨ivs_g8_1_36, hpr_g8_1_36⟩
  | 37 => exact ⟨ivs_g8_1_37, hpr_g8_1_37⟩
  | 38 => exact ⟨ivs_g8_1_38, hpr_g8_1_38⟩
  | 39 => exact ⟨ivs_g8_1_39, hpr_g8_1_39⟩
  | 40 => exact ⟨ivs_g8_1_40, hpr_g8_1_40⟩
  | 41 => exact ⟨ivs_g8_1_41, hpr_g8_1_41⟩
  | 42 => exact ⟨ivs_g8_1_42, hpr_g8_1_42⟩
  | 43 => exact ⟨ivs_g8_1_43, hpr_g8_1_43⟩
  | 44 => exact ⟨ivs_g8_1_44, hpr_g8_1_44⟩
  | 45 => exact ⟨ivs_g8_1_45, hpr_g8_1_45⟩
  | 46 => exact ⟨ivs_g8_1_46, hpr_g8_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
