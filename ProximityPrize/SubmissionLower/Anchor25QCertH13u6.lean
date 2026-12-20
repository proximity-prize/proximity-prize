import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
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

private abbrev pB_g13_6_0 := baseRank_87_41
private abbrev pT_g13_6_0 := tailRank_87_41
private theorem hpT_g13_6_0 : buildWUTables 87 41 = (pB_g13_6_0, pT_g13_6_0) := rank_eq_87_41
private abbrev pB_g13_6_1 := baseRank_58_25
private abbrev pT_g13_6_1 := tailRank_58_25
private theorem hpT_g13_6_1 : buildWUTables 58 25 = (pB_g13_6_1, pT_g13_6_1) := rank_eq_58_25
private abbrev pB_g13_6_2 := baseRank_80_37
private abbrev pT_g13_6_2 := tailRank_80_37
private theorem hpT_g13_6_2 : buildWUTables 80 37 = (pB_g13_6_2, pT_g13_6_2) := rank_eq_80_37
private abbrev pB_g13_6_11 := baseRank_75_37
private abbrev pT_g13_6_11 := tailRank_75_37
private theorem hpT_g13_6_11 : buildWUTables 75 37 = (pB_g13_6_11, pT_g13_6_11) := rank_eq_75_37
private abbrev pB_g13_6_14 := baseRank_66_30
private abbrev pT_g13_6_14 := tailRank_66_30
private theorem hpT_g13_6_14 : buildWUTables 66 30 = (pB_g13_6_14, pT_g13_6_14) := rank_eq_66_30
private abbrev pB_g13_6_15 := baseRank_53_24
private abbrev pT_g13_6_15 := tailRank_53_24
private theorem hpT_g13_6_15 : buildWUTables 53 24 = (pB_g13_6_15, pT_g13_6_15) := rank_eq_53_24
private def pTbl_g13_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_6_0, pT_g13_6_0)
  | 1 => (pB_g13_6_1, pT_g13_6_1)
  | 2 => (pB_g13_6_2, pT_g13_6_2)
  | 11 => (pB_g13_6_11, pT_g13_6_11)
  | 14 => (pB_g13_6_14, pT_g13_6_14)
  | 15 => (pB_g13_6_15, pT_g13_6_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_6_7_2 : statsWU 293 80 37 = (424688, 70475218, 22052274, 14037944382) := groupStats_293_80_37
private def ivs_g13_6_7 : List AQInterval := [⟨2, 245, 3, 883994, 2167008, 0, 0, 0⟩, ⟨2, 241, 2, 2167009, 4468844, 145774283964, 145079940571, 0⟩, ⟨2, 261, 2, 4468845, 6560000, 0, 0, 0⟩]
private def mask_g13_6_7 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (424688, 70475218, 22052274, 14037944382)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_7 : checkProfileCanon true 7 13 6 ivs_g13_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_7) (mask := mask_g13_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_7_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_8_0 : statsWU 297 87 41 = (502383, 85204091, 28358498, 17245094629) := groupStats_297_87_41
private def ivs_g13_6_8 : List AQInterval := [⟨0, 256, 3, 1015065, 2909711, 23510049676, 22705788152, 0⟩, ⟨0, 225, 1, 2909712, 6560000, 562283431263, 561754464793, 0⟩]
private def mask_g13_6_8 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502383, 85204091, 28358498, 17245094629)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_8 : checkProfileCanon true 8 13 6 ivs_g13_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_8) (mask := mask_g13_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_8_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_9_0 : statsWU 296 87 41 = (500409, 84617813, 28244503, 17070970063) := groupStats_296_87_41
private def ivs_g13_6_9 : List AQInterval := [⟨0, 259, 3, 1146136, 3028586, 5896883791, 5002115930, 0⟩, ⟨0, 257, 2, 3028587, 5883306, 101406838677, 100876749589, 0⟩, ⟨0, 266, 2, 5883307, 6560000, 0, 0, 0⟩]
private def mask_g13_6_9 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500409, 84617813, 28244503, 17070970063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_9 : checkProfileCanon true 9 13 6 ivs_g13_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_9) (mask := mask_g13_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_9_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_10_0 : statsWU 295 87 41 = (498435, 84033509, 28130508, 16898016079) := groupStats_295_87_41
private def ivs_g13_6_10 : List AQInterval := [⟨0, 263, 3, 1277207, 3056669, 1532746435, 742435807, 0⟩, ⟨0, 257, 2, 3056670, 5809776, 109342465883, 108726720810, 0⟩, ⟨0, 265, 2, 5809777, 6560000, 0, 0, 0⟩]
private def mask_g13_6_10 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498435, 84033509, 28130508, 16898016079)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_10 : checkProfileCanon true 10 13 6 ivs_g13_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_10) (mask := mask_g13_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_10_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_11_0 : statsWU 294 87 41 = (496461, 83451179, 28016513, 16726228729) := groupStats_294_87_41
private def ivs_g13_6_11 : List AQInterval := [⟨0, 261, 3, 1408278, 2876935, 0, 0, 0⟩, ⟨0, 252, 2, 2876936, 5257530, 140622689914, 139829380254, 0⟩, ⟨0, 263, 2, 5257531, 6560000, 0, 0, 0⟩]
private def mask_g13_6_11 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496461, 83451179, 28016513, 16726228729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_11 : checkProfileCanon true 11 13 6 ivs_g13_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_11) (mask := mask_g13_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_11_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_12_0 : statsWU 293 87 41 = (494487, 82870823, 27902518, 16555604065) := groupStats_293_87_41
private theorem hst_g13_6_12_11 : statsWU 272 75 37 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_37
private def ivs_g13_6_12 : List AQInterval := [⟨0, 257, 3, 1539349, 2541384, 0, 0, 0⟩, ⟨11, 238, 2, 2541385, 5079731, 32663297112, 32138821434, 0⟩, ⟨11, 258, 2, 5079732, 6560000, 0, 0, 0⟩]
private def mask_g13_6_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494487, 82870823, 27902518, 16555604065)
  | 11 => (349011, 53826487, 17026451, 9957413999)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_12 : checkProfileCanon true 12 13 6 ivs_g13_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_12) (mask := mask_g13_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_12_0.symm | inr hi => subst hi; exact hst_g13_6_12_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_13_0 : statsWU 292 87 41 = (492513, 82292441, 27788523, 16386138139) := groupStats_292_87_41
private theorem hst_g13_6_13_11 : statsWU 271 75 37 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_37
private def ivs_g13_6_13 : List AQInterval := [⟨0, 259, 3, 1670420, 2310664, 0, 0, 0⟩, ⟨11, 234, 2, 2310665, 4504397, 57799137412, 57054849822, 0⟩, ⟨11, 259, 2, 4504398, 6560000, 0, 0, 0⟩]
private def mask_g13_6_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492513, 82292441, 27788523, 16386138139)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_13 : checkProfileCanon true 13 13 6 ivs_g13_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_13) (mask := mask_g13_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_13_0.symm | inr hi => subst hi; exact hst_g13_6_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_14_0 : statsWU 291 87 41 = (490539, 81716033, 27674528, 16217827003) := groupStats_291_87_41
private theorem hst_g13_6_14_11 : statsWU 270 75 37 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_37
private def ivs_g13_6_14 : List AQInterval := [⟨0, 261, 3, 1801491, 2239876, 0, 0, 0⟩, ⟨11, 231, 2, 2239877, 4040427, 73437830688, 71354912493, 0⟩, ⟨11, 259, 2, 4040428, 6560000, 0, 0, 0⟩]
private def mask_g13_6_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490539, 81716033, 27674528, 16217827003)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_14 : checkProfileCanon true 14 13 6 ivs_g13_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_14) (mask := mask_g13_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_14_0.symm | inr hi => subst hi; exact hst_g13_6_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_15_14 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) := groupStats_259_66_30
private def ivs_g13_6_15 : List AQInterval := [⟨14, 232, 2, 1932562, 5374579, 4403425171, 4098302566, 0⟩, ⟨14, 208, 1, 5374580, 6560000, 0, 0, 0⟩]
private def mask_g13_6_15 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260369, 37902615, 11149274, 6660818255)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_15 : checkProfileCanon true 15 13 6 ivs_g13_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_15) (mask := mask_g13_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_16_14 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) := groupStats_258_66_30
private def ivs_g13_6_16 : List AQInterval := [⟨14, 235, 2, 2063633, 5448890, 3533022108, 3230919523, 0⟩, ⟨14, 208, 1, 5448891, 6560000, 0, 0, 0⟩]
private def mask_g13_6_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259222, 37605542, 11099178, 6583876348)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_16 : checkProfileCanon true 16 13 6 ivs_g13_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_16) (mask := mask_g13_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_17_14 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) := groupStats_257_66_30
private def ivs_g13_6_17 : List AQInterval := [⟨14, 237, 2, 2194704, 5483766, 0, 0, 0⟩, ⟨14, 208, 1, 5483767, 6560000, 0, 0, 0⟩]
private def mask_g13_6_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258075, 37309616, 11049082, 6507527440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_17 : checkProfileCanon true 17 13 6 ivs_g13_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_17) (mask := mask_g13_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_18_14 : statsWU 256 66 30 = (256928, 37014837, 10998986, 6431769237) := groupStats_256_66_30
private def ivs_g13_6_18 : List AQInterval := [⟨14, 239, 2, 2325775, 5430624, 0, 0, 0⟩, ⟨14, 208, 1, 5430625, 6560000, 0, 0, 0⟩]
private def mask_g13_6_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256928, 37014837, 10998986, 6431769237)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_18 : checkProfileCanon true 18 13 6 ivs_g13_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_18) (mask := mask_g13_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_19_11 : statsWU 265 75 37 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_37
private def ivs_g13_6_19 : List AQInterval := [⟨11, 240, 2, 2456846, 4507214, 58370582858, 57483273953, 0⟩, ⟨11, 211, 1, 4507215, 6560000, 131760845338, 131591097219, 0⟩]
private def mask_g13_6_19 (i : Nat) : Bool := (i == 11)
private def pSt_g13_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_19 : checkProfileCanon true 19 13 6 ivs_g13_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_19) (mask := mask_g13_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_20_11 : statsWU 264 75 37 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_37
private def ivs_g13_6_20 : List AQInterval := [⟨11, 242, 2, 2587917, 4775954, 43859289681, 43103988301, 0⟩, ⟨11, 212, 1, 4775955, 6560000, 101441795008, 101302957327, 0⟩]
private def mask_g13_6_20 (i : Nat) : Bool := (i == 11)
private def pSt_g13_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_20 : checkProfileCanon true 20 13 6 ivs_g13_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_20) (mask := mask_g13_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_21_11 : statsWU 263 75 37 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_37
private def ivs_g13_6_21 : List AQInterval := [⟨11, 245, 2, 2718988, 4986015, 36798979465, 36124727655, 0⟩, ⟨11, 213, 1, 4986016, 6560000, 84654455760, 84521059386, 0⟩]
private def mask_g13_6_21 (i : Nat) : Bool := (i == 11)
private def pSt_g13_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_21 : checkProfileCanon true 21 13 6 ivs_g13_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_21) (mask := mask_g13_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_22_11 : statsWU 262 75 37 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_37
private def ivs_g13_6_22 : List AQInterval := [⟨11, 247, 2, 2850059, 5162721, 27514627225, 26935638462, 0⟩, ⟨11, 214, 1, 5162722, 6560000, 72073989957, 71942927187, 0⟩]
private def mask_g13_6_22 (i : Nat) : Bool := (i == 11)
private def pSt_g13_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_22 : checkProfileCanon true 22 13 6 ivs_g13_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_22) (mask := mask_g13_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_23_11 : statsWU 261 75 37 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_37
private def ivs_g13_6_23 : List AQInterval := [⟨11, 249, 2, 2981130, 5316730, 19484409129, 18979765969, 0⟩, ⟨11, 215, 1, 5316731, 6560000, 62633043751, 62502150090, 0⟩]
private def mask_g13_6_23 (i : Nat) : Bool := (i == 11)
private def pSt_g13_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_23 : checkProfileCanon true 23 13 6 ivs_g13_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_23) (mask := mask_g13_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_24_2 : statsWU 276 80 37 = (396264, 62374378, 20544833, 11728522806) := groupStats_276_80_37
private def ivs_g13_6_24 : List AQInterval := [⟨2, 258, 2, 3112201, 5003823, 108100488022, 106219302699, 0⟩, ⟨2, 272, 2, 5003824, 6560000, 0, 0, 0⟩]
private def mask_g13_6_24 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396264, 62374378, 20544833, 11728522806)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_24 : checkProfileCanon true 24 13 6 ivs_g13_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_24) (mask := mask_g13_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_24_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_25_2 : statsWU 275 80 37 = (394592, 61912906, 20456160, 11601156534) := groupStats_275_80_37
private def ivs_g13_6_25 : List AQInterval := [⟨2, 261, 2, 3243272, 5301119, 86325768034, 85543633476, 0⟩, ⟨2, 273, 2, 5301120, 6560000, 0, 0, 0⟩]
private def mask_g13_6_25 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394592, 61912906, 20456160, 11601156534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_25 : checkProfileCanon true 25 13 6 ivs_g13_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_25) (mask := mask_g13_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_25_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_26_2 : statsWU 274 80 37 = (392920, 61453106, 20367487, 11474711534) := groupStats_274_80_37
private def ivs_g13_6_26 : List AQInterval := [⟨2, 264, 2, 3374343, 5518653, 72783521780, 72106854601, 0⟩, ⟨2, 274, 2, 5518654, 6560000, 0, 0, 0⟩]
private def mask_g13_6_26 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392920, 61453106, 20367487, 11474711534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_26 : checkProfileCanon true 26 13 6 ivs_g13_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_26) (mask := mask_g13_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_26_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_27_2 : statsWU 273 80 37 = (391248, 60994978, 20278814, 11349184462) := groupStats_273_80_37
private def ivs_g13_6_27 : List AQInterval := [⟨2, 266, 2, 3505414, 5704341, 55092693490, 54441910614, 0⟩, ⟨2, 275, 2, 5704342, 6560000, 0, 0, 0⟩]
private def mask_g13_6_27 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391248, 60994978, 20278814, 11349184462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_27 : checkProfileCanon true 27 13 6 ivs_g13_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_27) (mask := mask_g13_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_28_2 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) := groupStats_272_80_37
private def ivs_g13_6_28 : List AQInterval := [⟨2, 268, 2, 3636485, 5864317, 40014687387, 39437264760, 0⟩, ⟨2, 276, 2, 5864318, 6560000, 0, 0, 0⟩]
private def mask_g13_6_28 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389576, 60538522, 20190141, 11224571974)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_28 : checkProfileCanon true 28 13 6 ivs_g13_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_28) (mask := mask_g13_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_29_2 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) := groupStats_271_80_37
private def ivs_g13_6_29 : List AQInterval := [⟨2, 270, 2, 3767556, 6009711, 26345771965, 25829138100, 0⟩, ⟨2, 277, 2, 6009712, 6560000, 0, 0, 0⟩]
private def mask_g13_6_29 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387904, 60083738, 20101468, 11100870726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_29 : checkProfileCanon true 29 13 6 ivs_g13_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_29) (mask := mask_g13_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_30_2 : statsWU 270 80 37 = (386232, 59630626, 20012795, 10978077374) := groupStats_270_80_37
private def ivs_g13_6_30 : List AQInterval := [⟨2, 271, 2, 3898627, 6143531, 6701015782, 6235970884, 0⟩, ⟨2, 279, 2, 6143532, 6560000, 0, 0, 0⟩]
private def mask_g13_6_30 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386232, 59630626, 20012795, 10978077374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_30 : checkProfileCanon true 30 13 6 ivs_g13_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_30) (mask := mask_g13_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_31_2 : statsWU 269 80 37 = (384560, 59179186, 19924122, 10856188574) := groupStats_269_80_37
private def ivs_g13_6_31 : List AQInterval := [⟨2, 274, 2, 4029698, 6236343, 4552648991, 4088697726, 0⟩, ⟨2, 231, 1, 6236344, 6560000, 163870340216, 163664907424, 0⟩]
private def mask_g13_6_31 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384560, 59179186, 19924122, 10856188574)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_31 : checkProfileCanon true 31 13 6 ivs_g13_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_31) (mask := mask_g13_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_31_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_32_2 : statsWU 268 80 37 = (382888, 58729418, 19835449, 10735200982) := groupStats_268_80_37
private def ivs_g13_6_32 : List AQInterval := [⟨2, 276, 2, 4160769, 6272367, 0, 0, 0⟩, ⟨2, 232, 1, 6272368, 6560000, 169200707796, 168972491698, 0⟩]
private def mask_g13_6_32 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382888, 58729418, 19835449, 10735200982)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_32 : checkProfileCanon true 32 13 6 ivs_g13_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_32) (mask := mask_g13_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_32_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_33_2 : statsWU 267 80 37 = (381216, 58281322, 19746776, 10615111254) := groupStats_267_80_37
private def ivs_g13_6_33 : List AQInterval := [⟨2, 278, 2, 4291840, 6198904, 0, 0, 0⟩, ⟨2, 234, 1, 6198905, 6560000, 198494989658, 198142824659, 0⟩]
private def mask_g13_6_33 (i : Nat) : Bool := (i == 2)
private def pSt_g13_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381216, 58281322, 19746776, 10615111254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_33 : checkProfileCanon true 33 13 6 ivs_g13_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_33) (mask := mask_g13_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_33_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_34_0 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) := groupStats_271_87_41
private def ivs_g13_6_34 : List AQInterval := [⟨0, 277, 2, 4422911, 6560000, 8009515456, 7469000104, 0⟩]
private def mask_g13_6_34 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451059, 70602413, 25394628, 13088030263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_34 : checkProfileCanon true 34 13 6 ivs_g13_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_34) (mask := mask_g13_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_34_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_35_0 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) := groupStats_270_87_41
private def ivs_g13_6_35 : List AQInterval := [⟨0, 278, 2, 4553982, 6560000, 0, 0, 0⟩]
private def mask_g13_6_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449085, 70067459, 25280633, 12943057729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_35 : checkProfileCanon true 35 13 6 ivs_g13_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_35) (mask := mask_g13_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_36_0 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) := groupStats_269_87_41
private def ivs_g13_6_36 : List AQInterval := [⟨0, 279, 2, 4685053, 6560000, 0, 0, 0⟩]
private def mask_g13_6_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447111, 69534479, 25166638, 12799153129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_36 : checkProfileCanon true 36 13 6 ivs_g13_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_36) (mask := mask_g13_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_37_0 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) := groupStats_268_87_41
private def ivs_g13_6_37 : List AQInterval := [⟨0, 280, 2, 4816124, 6560000, 0, 0, 0⟩]
private def mask_g13_6_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445137, 69003473, 25052643, 12656312515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_37 : checkProfileCanon true 37 13 6 ivs_g13_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_37) (mask := mask_g13_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_38_0 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) := groupStats_267_87_41
private def ivs_g13_6_38 : List AQInterval := [⟨0, 282, 2, 4947195, 6560000, 0, 0, 0⟩]
private def mask_g13_6_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443163, 68474441, 24938648, 12514531939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_38 : checkProfileCanon true 38 13 6 ivs_g13_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_38) (mask := mask_g13_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_39_0 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private def ivs_g13_6_39 : List AQInterval := [⟨0, 284, 2, 5078266, 6560000, 0, 0, 0⟩]
private def mask_g13_6_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441189, 67947383, 24824653, 12373807453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_39 : checkProfileCanon true 39 13 6 ivs_g13_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_39) (mask := mask_g13_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_40_0 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := groupStats_265_87_41
private theorem hst_g13_6_40_1 : statsWU 170 58 25 = (125528, 12422631, 4659252, 1449834919) := groupStats_170_58_25
private def ivs_g13_6_40 : List AQInterval := [⟨0, 284, 2, 5209337, 6179606, 0, 0, 0⟩, ⟨1, 176, 1, 6179607, 6560000, 0, 0, 0⟩]
private def mask_g13_6_40 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439215, 67422299, 24710658, 12234135109)
  | 1 => (125528, 12422631, 4659252, 1449834919)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_40 : checkProfileCanon true 40 13 6 ivs_g13_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_40) (mask := mask_g13_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_1.symm)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_40_0.symm | inr hi => subst hi; exact hst_g13_6_40_1.symm)
    (by decide +kernel)

private theorem hst_g13_6_41_0 : statsWU 264 87 41 = (437241, 66899189, 24596663, 12095510959) := groupStats_264_87_41
private theorem hst_g13_6_41_1 : statsWU 169 58 25 = (124644, 12272351, 4625491, 1424287319) := groupStats_169_58_25
private def ivs_g13_6_41 : List AQInterval := [⟨0, 286, 2, 5340408, 5883876, 0, 0, 0⟩, ⟨1, 177, 1, 5883877, 6560000, 0, 0, 0⟩]
private def mask_g13_6_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437241, 66899189, 24596663, 12095510959)
  | 1 => (124644, 12272351, 4625491, 1424287319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_41 : checkProfileCanon true 41 13 6 ivs_g13_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_41) (mask := mask_g13_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_1.symm)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_41_0.symm | inr hi => subst hi; exact hst_g13_6_41_1.symm)
    (by decide +kernel)

private theorem hst_g13_6_42_0 : statsWU 263 87 41 = (435267, 66378053, 24482668, 11957931055) := groupStats_263_87_41
private theorem hst_g13_6_42_1 : statsWU 168 58 25 = (123760, 12122955, 4591730, 1399039395) := groupStats_168_58_25
private def ivs_g13_6_42 : List AQInterval := [⟨0, 288, 2, 5471479, 5793773, 0, 0, 0⟩, ⟨1, 180, 1, 5793774, 6560000, 12112990965, 11974537197, 0⟩]
private def mask_g13_6_42 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (435267, 66378053, 24482668, 11957931055)
  | 1 => (123760, 12122955, 4591730, 1399039395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_42 : checkProfileCanon true 42 13 6 ivs_g13_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_42) (mask := mask_g13_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_1.symm)
    (by intro i hi; unfold mask_g13_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_42_0.symm | inr hi => subst hi; exact hst_g13_6_42_1.symm)
    (by decide +kernel)

private theorem hst_g13_6_43_15 : statsWU 148 53 24 = (91875, 7968500, 3123500, 811813250) := groupStats_148_53_24
private def ivs_g13_6_43 : List AQInterval := [⟨15, 172, 1, 5602550, 6560000, 0, 0, 0⟩]
private def mask_g13_6_43 (i : Nat) : Bool := (i == 15)
private def pSt_g13_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91875, 7968500, 3123500, 811813250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_43 : checkProfileCanon true 43 13 6 ivs_g13_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_43) (mask := mask_g13_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_15.symm)
    (by intro i hi; unfold mask_g13_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_43_15.symm)
    (by decide +kernel)

private theorem hst_g13_6_44_15 : statsWU 147 53 24 = (91125, 7857500, 3097225, 795385250) := groupStats_147_53_24
private def ivs_g13_6_44 : List AQInterval := [⟨15, 173, 1, 5733621, 6560000, 0, 0, 0⟩]
private def mask_g13_6_44 (i : Nat) : Bool := (i == 15)
private def pSt_g13_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91125, 7857500, 3097225, 795385250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_44 : checkProfileCanon true 44 13 6 ivs_g13_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_44) (mask := mask_g13_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_15.symm)
    (by intro i hi; unfold mask_g13_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_44_15.symm)
    (by decide +kernel)

private theorem hst_g13_6_45_1 : statsWU 165 58 25 = (121108, 11680071, 4490447, 1325075999) := groupStats_165_58_25
private theorem hst_g13_6_45_15 : statsWU 146 53 24 = (90375, 7747250, 3070950, 779178500) := groupStats_146_53_24
private def ivs_g13_6_45 : List AQInterval := [⟨15, 175, 1, 5864692, 6001860, 0, 0, 0⟩, ⟨1, 183, 1, 6001861, 6560000, 8898930890, 8721610695, 0⟩]
private def mask_g13_6_45 (i : Nat) : Bool := (i == 1) || ((i == 15))
private def pSt_g13_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (121108, 11680071, 4490447, 1325075999)
  | 15 => (90375, 7747250, 3070950, 779178500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_45 : checkProfileCanon true 45 13 6 ivs_g13_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_45) (mask := mask_g13_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_1.symm | inr hi => subst hi; exact hpT_g13_6_15.symm)
    (by intro i hi; unfold mask_g13_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_45_1.symm | inr hi => subst hi; exact hst_g13_6_45_15.symm)
    (by decide +kernel)

private theorem hst_g13_6_46_1 : statsWU 164 58 25 = (120224, 11534211, 4456686, 1301009099) := groupStats_164_58_25
private def ivs_g13_6_46 : List AQInterval := [⟨1, 185, 1, 5995763, 6560000, 12087275095, 11898645828, 0⟩]
private def mask_g13_6_46 (i : Nat) : Bool := (i == 1)
private def pSt_g13_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (120224, 11534211, 4456686, 1301009099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_46 : checkProfileCanon true 46 13 6 ivs_g13_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_46) (mask := mask_g13_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_1.symm)
    (by intro i hi; unfold mask_g13_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_46_1.symm)
    (by decide +kernel)

theorem groupHi_13_6_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g13_6_7, hpr_g13_6_7⟩
  | 8 => exact ⟨ivs_g13_6_8, hpr_g13_6_8⟩
  | 9 => exact ⟨ivs_g13_6_9, hpr_g13_6_9⟩
  | 10 => exact ⟨ivs_g13_6_10, hpr_g13_6_10⟩
  | 11 => exact ⟨ivs_g13_6_11, hpr_g13_6_11⟩
  | 12 => exact ⟨ivs_g13_6_12, hpr_g13_6_12⟩
  | 13 => exact ⟨ivs_g13_6_13, hpr_g13_6_13⟩
  | 14 => exact ⟨ivs_g13_6_14, hpr_g13_6_14⟩
  | 15 => exact ⟨ivs_g13_6_15, hpr_g13_6_15⟩
  | 16 => exact ⟨ivs_g13_6_16, hpr_g13_6_16⟩
  | 17 => exact ⟨ivs_g13_6_17, hpr_g13_6_17⟩
  | 18 => exact ⟨ivs_g13_6_18, hpr_g13_6_18⟩
  | 19 => exact ⟨ivs_g13_6_19, hpr_g13_6_19⟩
  | 20 => exact ⟨ivs_g13_6_20, hpr_g13_6_20⟩
  | 21 => exact ⟨ivs_g13_6_21, hpr_g13_6_21⟩
  | 22 => exact ⟨ivs_g13_6_22, hpr_g13_6_22⟩
  | 23 => exact ⟨ivs_g13_6_23, hpr_g13_6_23⟩
  | 24 => exact ⟨ivs_g13_6_24, hpr_g13_6_24⟩
  | 25 => exact ⟨ivs_g13_6_25, hpr_g13_6_25⟩
  | 26 => exact ⟨ivs_g13_6_26, hpr_g13_6_26⟩
  | 27 => exact ⟨ivs_g13_6_27, hpr_g13_6_27⟩
  | 28 => exact ⟨ivs_g13_6_28, hpr_g13_6_28⟩
  | 29 => exact ⟨ivs_g13_6_29, hpr_g13_6_29⟩
  | 30 => exact ⟨ivs_g13_6_30, hpr_g13_6_30⟩
  | 31 => exact ⟨ivs_g13_6_31, hpr_g13_6_31⟩
  | 32 => exact ⟨ivs_g13_6_32, hpr_g13_6_32⟩
  | 33 => exact ⟨ivs_g13_6_33, hpr_g13_6_33⟩
  | 34 => exact ⟨ivs_g13_6_34, hpr_g13_6_34⟩
  | 35 => exact ⟨ivs_g13_6_35, hpr_g13_6_35⟩
  | 36 => exact ⟨ivs_g13_6_36, hpr_g13_6_36⟩
  | 37 => exact ⟨ivs_g13_6_37, hpr_g13_6_37⟩
  | 38 => exact ⟨ivs_g13_6_38, hpr_g13_6_38⟩
  | 39 => exact ⟨ivs_g13_6_39, hpr_g13_6_39⟩
  | 40 => exact ⟨ivs_g13_6_40, hpr_g13_6_40⟩
  | 41 => exact ⟨ivs_g13_6_41, hpr_g13_6_41⟩
  | 42 => exact ⟨ivs_g13_6_42, hpr_g13_6_42⟩
  | 43 => exact ⟨ivs_g13_6_43, hpr_g13_6_43⟩
  | 44 => exact ⟨ivs_g13_6_44, hpr_g13_6_44⟩
  | 45 => exact ⟨ivs_g13_6_45, hpr_g13_6_45⟩
  | 46 => exact ⟨ivs_g13_6_46, hpr_g13_6_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
