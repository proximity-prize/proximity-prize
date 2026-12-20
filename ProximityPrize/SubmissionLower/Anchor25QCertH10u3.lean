import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g10_3_0 := baseRank_90_44
private abbrev pT_g10_3_0 := tailRank_90_44
private theorem hpT_g10_3_0 : buildWUTables 90 44 = (pB_g10_3_0, pT_g10_3_0) := rank_eq_90_44
private abbrev pB_g10_3_2 := baseRank_83_40
private abbrev pT_g10_3_2 := tailRank_83_40
private theorem hpT_g10_3_2 : buildWUTables 83 40 = (pB_g10_3_2, pT_g10_3_2) := rank_eq_83_40
private abbrev pB_g10_3_7 := baseRank_73_35
private abbrev pT_g10_3_7 := tailRank_73_35
private theorem hpT_g10_3_7 : buildWUTables 73 35 = (pB_g10_3_7, pT_g10_3_7) := rank_eq_73_35
private abbrev pB_g10_3_11 := baseRank_78_40
private abbrev pT_g10_3_11 := tailRank_78_40
private theorem hpT_g10_3_11 : buildWUTables 78 40 = (pB_g10_3_11, pT_g10_3_11) := rank_eq_78_40
private abbrev pB_g10_3_12 := baseRank_67_35
private abbrev pT_g10_3_12 := tailRank_67_35
private theorem hpT_g10_3_12 : buildWUTables 67 35 = (pB_g10_3_12, pT_g10_3_12) := rank_eq_67_35
private abbrev pB_g10_3_16 := baseRank_74_35
private abbrev pT_g10_3_16 := tailRank_74_35
private theorem hpT_g10_3_16 : buildWUTables 74 35 = (pB_g10_3_16, pT_g10_3_16) := rank_eq_74_35
private abbrev pB_g10_3_20 := baseRank_64_31
private abbrev pT_g10_3_20 := tailRank_64_31
private theorem hpT_g10_3_20 : buildWUTables 64 31 = (pB_g10_3_20, pT_g10_3_20) := rank_eq_64_31
private abbrev pB_g10_3_21 := baseRank_81_39
private abbrev pT_g10_3_21 := tailRank_81_39
private theorem hpT_g10_3_21 : buildWUTables 81 39 = (pB_g10_3_21, pT_g10_3_21) := rank_eq_81_39
private def pTbl_g10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_3_0, pT_g10_3_0)
  | 2 => (pB_g10_3_2, pT_g10_3_2)
  | 7 => (pB_g10_3_7, pT_g10_3_7)
  | 11 => (pB_g10_3_11, pT_g10_3_11)
  | 12 => (pB_g10_3_12, pT_g10_3_12)
  | 16 => (pB_g10_3_16, pT_g10_3_16)
  | 20 => (pB_g10_3_20, pT_g10_3_20)
  | 21 => (pB_g10_3_21, pT_g10_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_3_7_2 : statsWU 293 83 40 = (455510, 75912320, 24571710, 15139596450) := groupStats_293_83_40
private def ivs_g10_3_7 : List AQInterval := [⟨2, 253, 4, 894044, 2057917, 0, 0, 0⟩, ⟨2, 256, 3, 2057918, 3863971, 50069891285, 49215070376, 0⟩, ⟨2, 245, 2, 3863972, 6560000, 0, 0, 0⟩]
private def mask_g10_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455510, 75912320, 24571710, 15139596450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_7 : checkProfileCanon true 7 10 3 ivs_g10_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_7) (mask := mask_g10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_8_2 : statsWU 292 83 40 = (453706, 75383748, 24472244, 14984724854) := groupStats_292_83_40
private def ivs_g10_3_8 : List AQInterval := [⟨2, 249, 4, 1025115, 1786313, 0, 0, 0⟩, ⟨2, 249, 3, 1786314, 3314830, 108087304594, 107092666180, 0⟩, ⟨2, 246, 2, 3314831, 6560000, 0, 0, 0⟩]
private def mask_g10_3_8 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (453706, 75383748, 24472244, 14984724854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_8 : checkProfileCanon true 8 10 3 ivs_g10_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_8) (mask := mask_g10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_8_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_9_0 : statsWU 296 90 44 = (532980, 90500145, 31138410, 18281155485) := groupStats_296_90_44
private def ivs_g10_3_9 : List AQInterval := [⟨0, 263, 4, 1156186, 2499563, 7678291085, 6605190425, 0⟩, ⟨0, 240, 2, 2499564, 4440172, 381236049245, 380189040231, 0⟩, ⟨0, 250, 2, 4440173, 6560000, 0, 0, 0⟩]
private def mask_g10_3_9 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532980, 90500145, 31138410, 18281155485)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_9 : checkProfileCanon true 9 10 3 ivs_g10_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_9) (mask := mask_g10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_9_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_10_0 : statsWU 295 90 44 = (530865, 89874105, 31011885, 18095847645) := groupStats_295_90_44
private def ivs_g10_3_10 : List AQInterval := [⟨0, 267, 4, 1287257, 2508298, 0, 0, 0⟩, ⟨0, 266, 3, 2508299, 4285288, 45426292942, 44557287671, 0⟩, ⟨0, 249, 2, 4285289, 6560000, 0, 0, 0⟩]
private def mask_g10_3_10 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530865, 89874105, 31011885, 18095847645)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_10 : checkProfileCanon true 10 10 3 ivs_g10_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_10) (mask := mask_g10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_10_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_11_0 : statsWU 294 90 44 = (528750, 89250180, 30885360, 17911789770) := groupStats_294_90_44
private def ivs_g10_3_11 : List AQInterval := [⟨0, 262, 4, 1418328, 2084211, 0, 0, 0⟩, ⟨0, 251, 3, 2084212, 3153704, 156987594646, 155171521276, 0⟩, ⟨0, 221, 1, 3153705, 6560000, 593507635624, 593291790744, 0⟩]
private def mask_g10_3_11 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528750, 89250180, 30885360, 17911789770)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_11 : checkProfileCanon true 11 10 3 ivs_g10_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_11) (mask := mask_g10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_11_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_12_11 : statsWU 272 78 40 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_40
private def ivs_g10_3_12 : List AQInterval := [⟨11, 242, 3, 1549399, 3169593, 46129403895, 45118777786, 0⟩, ⟨11, 206, 1, 3169594, 6560000, 249189004549, 249006699294, 0⟩]
private def mask_g10_3_12 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_12 : checkProfileCanon true 12 10 3 ivs_g10_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_12) (mask := mask_g10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_13_11 : statsWU 271 78 40 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_40
private def ivs_g10_3_13 : List AQInterval := [⟨11, 245, 3, 1680470, 3355714, 32149119697, 31322536520, 0⟩, ⟨11, 206, 1, 3355715, 6560000, 230676100230, 230518578804, 0⟩]
private def mask_g10_3_13 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_13 : checkProfileCanon true 13 10 3 ivs_g10_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_13) (mask := mask_g10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_14_11 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_40
private def ivs_g10_3_14 : List AQInterval := [⟨11, 248, 3, 1811541, 3512318, 20747647673, 20054760135, 0⟩, ⟨11, 206, 1, 3512319, 6560000, 231931325915, 231787872426, 0⟩]
private def mask_g10_3_14 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_14 : checkProfileCanon true 14 10 3 ivs_g10_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_14) (mask := mask_g10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_15_11 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_40
private def ivs_g10_3_15 : List AQInterval := [⟨11, 250, 3, 1942612, 3644332, 6993619681, 6315630427, 0⟩, ⟨11, 244, 2, 3644333, 6560000, 4227438993, 3859255080, 0⟩]
private def mask_g10_3_15 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_15 : checkProfileCanon true 15 10 3 ivs_g10_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_15) (mask := mask_g10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_16_2 : statsWU 284 83 40 = (439274, 71220116, 23676516, 13783441254) := groupStats_284_83_40
private def ivs_g10_3_16 : List AQInterval := [⟨2, 261, 3, 2073683, 3510953, 106155170134, 103369563797, 0⟩, ⟨2, 254, 2, 3510954, 5974159, 175862638635, 175287680428, 0⟩, ⟨2, 263, 2, 5974160, 6560000, 0, 0, 0⟩]
private def mask_g10_3_16 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439274, 71220116, 23676516, 13783441254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_16 : checkProfileCanon true 16 10 3 ivs_g10_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_16) (mask := mask_g10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_16_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_17_2 : statsWU 283 83 40 = (437470, 70707780, 23577050, 13637937830) := groupStats_283_83_40
private def ivs_g10_3_17 : List AQInterval := [⟨2, 265, 3, 2204754, 3740878, 82109338397, 81145836024, 0⟩, ⟨2, 258, 2, 3740879, 6370731, 144720195914, 144129299293, 0⟩, ⟨2, 268, 2, 6370732, 6560000, 0, 0, 0⟩]
private def mask_g10_3_17 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437470, 70707780, 23577050, 13637937830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_17 : checkProfileCanon true 17 10 3 ivs_g10_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_17) (mask := mask_g10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_17_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_18_2 : statsWU 282 83 40 = (435666, 70197248, 23477584, 13493457274) := groupStats_282_83_40
private def ivs_g10_3_18 : List AQInterval := [⟨2, 268, 3, 2335825, 3918277, 58231876493, 57308780246, 0⟩, ⟨2, 258, 2, 3918278, 6560000, 76794597090, 76331340569, 0⟩]
private def mask_g10_3_18 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435666, 70197248, 23477584, 13493457274)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_18 : checkProfileCanon true 18 10 3 ivs_g10_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_18) (mask := mask_g10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_18_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_19_2 : statsWU 281 83 40 = (433862, 69688520, 23378118, 13349995978) := groupStats_281_83_40
private def ivs_g10_3_19 : List AQInterval := [⟨2, 270, 3, 2466896, 4069026, 30437001297, 29641021092, 0⟩, ⟨2, 257, 2, 4069027, 6560000, 18183480386, 17767285751, 0⟩]
private def mask_g10_3_19 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433862, 69688520, 23378118, 13349995978)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_19 : checkProfileCanon true 19 10 3 ivs_g10_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_19) (mask := mask_g10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_19_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_20_2 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) := groupStats_280_83_40
private def ivs_g10_3_20 : List AQInterval := [⟨2, 273, 3, 2597967, 4200536, 13726158539, 12884043460, 0⟩, ⟨2, 257, 2, 4200537, 6560000, 0, 0, 0⟩]
private def mask_g10_3_20 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432058, 69181596, 23278652, 13207550334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_20 : checkProfileCanon true 20 10 3 ivs_g10_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_20) (mask := mask_g10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_20_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_21_2 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) := groupStats_279_83_40
private def ivs_g10_3_21 : List AQInterval := [⟨2, 276, 3, 2729038, 4294868, 1445128313, 753980477, 0⟩, ⟨2, 257, 2, 4294869, 6560000, 0, 0, 0⟩]
private def mask_g10_3_21 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430254, 68676476, 23179186, 13066116734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_21 : checkProfileCanon true 21 10 3 ivs_g10_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_21) (mask := mask_g10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_21_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_22_2 : statsWU 278 83 40 = (428450, 68173160, 23079720, 12925691570) := groupStats_278_83_40
private def ivs_g10_3_22 : List AQInterval := [⟨2, 279, 3, 2860109, 4242978, 0, 0, 0⟩, ⟨2, 258, 2, 4242979, 6560000, 8519147010, 8088586455, 0⟩]
private def mask_g10_3_22 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428450, 68173160, 23079720, 12925691570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_22 : checkProfileCanon true 22 10 3 ivs_g10_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_22) (mask := mask_g10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_22_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_23_2 : statsWU 277 83 40 = (426646, 67671648, 22980254, 12786271234) := groupStats_277_83_40
private def ivs_g10_3_23 : List AQInterval := [⟨2, 272, 3, 2991180, 3859164, 0, 0, 0⟩, ⟨2, 253, 2, 3859165, 5613709, 155177633067, 154139235671, 0⟩, ⟨2, 259, 2, 5613710, 6560000, 0, 0, 0⟩]
private def mask_g10_3_23 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (426646, 67671648, 22980254, 12786271234)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_23 : checkProfileCanon true 23 10 3 ivs_g10_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_23) (mask := mask_g10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_23_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_24_0 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) := groupStats_281_90_44
private def ivs_g10_3_24 : List AQInterval := [⟨0, 284, 3, 3122251, 4663578, 3026803937, 2206192889, 0⟩, ⟨0, 261, 2, 4663579, 6560000, 0, 0, 0⟩]
private def mask_g10_3_24 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501255, 81331620, 29240535, 15630859560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_24 : checkProfileCanon true 24 10 3 ivs_g10_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_24) (mask := mask_g10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_24_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_25_0 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) := groupStats_280_90_44
private def ivs_g10_3_25 : List AQInterval := [⟨0, 289, 3, 3253322, 4746001, 4533923060, 3722977008, 0⟩, ⟨0, 261, 2, 4746002, 6560000, 0, 0, 0⟩]
private def mask_g10_3_25 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499140, 80737305, 29114010, 15463857045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_25 : checkProfileCanon true 25 10 3 ivs_g10_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_25) (mask := mask_g10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_25_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_26_0 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) := groupStats_279_90_44
private def ivs_g10_3_26 : List AQInterval := [⟨0, 288, 3, 3384393, 4587808, 0, 0, 0⟩, ⟨0, 262, 2, 4587809, 6560000, 0, 0, 0⟩]
private def mask_g10_3_26 (i : Nat) : Bool := (i == 0)
private def pSt_g10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497025, 80145105, 28987485, 15298041045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_26 : checkProfileCanon true 26 10 3 ivs_g10_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_26) (mask := mask_g10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_0.symm)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_26_0.symm)
    (by decide +kernel)

private theorem hst_g10_3_27_0 : statsWU 278 90 44 = (494910, 79555020, 28860960, 15133407330) := groupStats_278_90_44
private theorem hst_g10_3_27_11 : statsWU 257 78 40 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_40
private def ivs_g10_3_27 : List AQInterval := [⟨0, 286, 3, 3515464, 4045795, 0, 0, 0⟩, ⟨11, 248, 2, 4045796, 5978036, 54373037132, 53661471783, 0⟩, ⟨11, 252, 2, 5978037, 6560000, 0, 0, 0⟩]
private def mask_g10_3_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494910, 79555020, 28860960, 15133407330)
  | 11 => (350400, 51646000, 17737460, 9059177200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_27 : checkProfileCanon true 27 10 3 ivs_g10_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_27) (mask := mask_g10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_27_0.symm | inr hi => subst hi; exact hst_g10_3_27_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_28_20 : statsWU 227 64 31 = (213248, 27516880, 8862432, 4252662064) := groupStats_227_64_31
private def ivs_g10_3_28 : List AQInterval := [⟨20, 228, 2, 3646535, 5982310, 22098790278, 21600565765, 0⟩, ⟨20, 232, 2, 5982311, 6560000, 0, 0, 0⟩]
private def mask_g10_3_28 (i : Nat) : Bool := (i == 20)
private def pSt_g10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (213248, 27516880, 8862432, 4252662064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_28 : checkProfileCanon true 28 10 3 ivs_g10_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_28) (mask := mask_g10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_29_20 : statsWU 226 64 31 = (212160, 27269904, 8816208, 4196598512) := groupStats_226_64_31
private def ivs_g10_3_29 : List AQInterval := [⟨20, 230, 2, 3777606, 6129858, 12560966079, 12222673817, 0⟩, ⟨20, 234, 2, 6129859, 6560000, 0, 0, 0⟩]
private def mask_g10_3_29 (i : Nat) : Bool := (i == 20)
private def pSt_g10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212160, 27269904, 8816208, 4196598512)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_29 : checkProfileCanon true 29 10 3 ivs_g10_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_29) (mask := mask_g10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_30_20 : statsWU 225 64 31 = (211072, 27024016, 8769984, 4141027824) := groupStats_225_64_31
private def ivs_g10_3_30 : List AQInterval := [⟨20, 231, 2, 3908677, 6232631, 1988964404, 1739402094, 0⟩, ⟨20, 237, 2, 6232632, 6560000, 0, 0, 0⟩]
private def mask_g10_3_30 (i : Nat) : Bool := (i == 20)
private def pSt_g10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211072, 27024016, 8769984, 4141027824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_30 : checkProfileCanon true 30 10 3 ivs_g10_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_30) (mask := mask_g10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_31_20 : statsWU 224 64 31 = (209984, 26779216, 8723760, 4085947824) := groupStats_224_64_31
private def ivs_g10_3_31 : List AQInterval := [⟨20, 233, 2, 4039748, 6173526, 0, 0, 0⟩, ⟨20, 198, 1, 6173527, 6560000, 0, 0, 0⟩]
private def mask_g10_3_31 (i : Nat) : Bool := (i == 20)
private def pSt_g10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (209984, 26779216, 8723760, 4085947824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_31 : checkProfileCanon true 31 10 3 ivs_g10_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_31) (mask := mask_g10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_31_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_32_7 : statsWU 191 73 35 = (218322, 24669450, 10251798, 3252930408) := groupStats_191_73_35
private def ivs_g10_3_32 : List AQInterval := [⟨7, 214, 2, 4170819, 6276626, 0, 0, 0⟩, ⟨7, 176, 1, 6276627, 6560000, 0, 0, 0⟩]
private def mask_g10_3_32 (i : Nat) : Bool := (i == 7)
private def pSt_g10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218322, 24669450, 10251798, 3252930408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_32 : checkProfileCanon true 32 10 3 ivs_g10_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_32) (mask := mask_g10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_7.symm)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_32_7.symm)
    (by decide +kernel)

private theorem hst_g10_3_33_7 : statsWU 190 73 35 = (216918, 24401286, 10183752, 3201711084) := groupStats_190_73_35
private theorem hst_g10_3_33_12 : statsWU 236 67 35 = (242165, 32513775, 10540425, 5225037125) := groupStats_236_67_35
private def ivs_g10_3_33 : List AQInterval := [⟨7, 215, 2, 4301890, 4397806, 0, 0, 0⟩, ⟨12, 245, 2, 4397807, 6553883, 0, 0, 0⟩, ⟨12, 248, 2, 6553884, 6560000, 0, 0, 0⟩]
private def mask_g10_3_33 (i : Nat) : Bool := (i == 7) || ((i == 12))
private def pSt_g10_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (216918, 24401286, 10183752, 3201711084)
  | 12 => (242165, 32513775, 10540425, 5225037125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_33 : checkProfileCanon true 33 10 3 ivs_g10_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_33) (mask := mask_g10_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_7.symm | inr hi => subst hi; exact hpT_g10_3_12.symm)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_33_7.symm | inr hi => subst hi; exact hst_g10_3_33_12.symm)
    (by decide +kernel)

private theorem hst_g10_3_34_16 : statsWU 233 74 35 = (283680, 38123160, 13582590, 6074813400) := groupStats_233_74_35
private def ivs_g10_3_34 : List AQInterval := [⟨16, 241, 2, 4432961, 6560000, 28958271775, 27787916510, 0⟩]
private def mask_g10_3_34 (i : Nat) : Bool := (i == 16)
private def pSt_g10_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (283680, 38123160, 13582590, 6074813400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_34 : checkProfileCanon true 34 10 3 ivs_g10_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_34) (mask := mask_g10_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_3_35_21 : statsWU 239 81 39 = (343140, 47706780, 17967660, 7819842400) := groupStats_239_81_39
private def ivs_g10_3_35 : List AQInterval := [⟨21, 251, 2, 4564032, 5645961, 54107708195, 52798607509, 0⟩, ⟨21, 258, 2, 5645962, 6560000, 0, 0, 0⟩]
private def mask_g10_3_35 (i : Nat) : Bool := (i == 21)
private def pSt_g10_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343140, 47706780, 17967660, 7819842400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_35 : checkProfileCanon true 35 10 3 ivs_g10_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_35) (mask := mask_g10_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_21.symm)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_35_21.symm)
    (by decide +kernel)

private theorem hst_g10_3_36_11 : statsWU 248 78 40 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_40
private def ivs_g10_3_36 : List AQInterval := [⟨11, 260, 2, 4695103, 6486079, 33941717003, 33061699197, 0⟩, ⟨11, 258, 2, 6486080, 6560000, 0, 0, 0⟩]
private def mask_g10_3_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336000, 48002800, 16991000, 8137351600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_36 : checkProfileCanon true 36 10 3 ivs_g10_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_36) (mask := mask_g10_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_37_11 : statsWU 247 78 40 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_40
private def ivs_g10_3_37 : List AQInterval := [⟨11, 259, 2, 4826174, 6560000, 12331530906, 11898784738, 0⟩]
private def mask_g10_3_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_37 : checkProfileCanon true 37 10 3 ivs_g10_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_37) (mask := mask_g10_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_38_11 : statsWU 246 78 40 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_40
private def ivs_g10_3_38 : List AQInterval := [⟨11, 259, 2, 4957245, 6560000, 162415381, 0, 0⟩]
private def mask_g10_3_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_38 : checkProfileCanon true 38 10 3 ivs_g10_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_38) (mask := mask_g10_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_39_11 : statsWU 245 78 40 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_40
private def ivs_g10_3_39 : List AQInterval := [⟨11, 260, 2, 5088316, 6560000, 0, 0, 0⟩]
private def mask_g10_3_39 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_39 : checkProfileCanon true 39 10 3 ivs_g10_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_39) (mask := mask_g10_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_39_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_40_2 : statsWU 260 83 40 = (395978, 59421956, 21289332, 10566368054) := groupStats_260_83_40
private def ivs_g10_3_40 : List AQInterval := [⟨2, 272, 2, 5219387, 6560000, 67748861930, 66974196444, 0⟩]
private def mask_g10_3_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395978, 59421956, 21289332, 10566368054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_40 : checkProfileCanon true 40 10 3 ivs_g10_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_40) (mask := mask_g10_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_41_2 : statsWU 259 83 40 = (394174, 58952916, 21189866, 10444417654) := groupStats_259_83_40
private def ivs_g10_3_41 : List AQInterval := [⟨2, 272, 2, 5350458, 6560000, 37918319062, 37364752150, 0⟩]
private def mask_g10_3_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394174, 58952916, 21189866, 10444417654)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_41 : checkProfileCanon true 41 10 3 ivs_g10_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_41) (mask := mask_g10_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_41_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_42_2 : statsWU 258 83 40 = (392370, 58485680, 21090400, 10323403530) := groupStats_258_83_40
private def ivs_g10_3_42 : List AQInterval := [⟨2, 272, 2, 5481529, 6560000, 18097681119, 17682533800, 0⟩]
private def mask_g10_3_42 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392370, 58485680, 21090400, 10323403530)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_42 : checkProfileCanon true 42 10 3 ivs_g10_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_42) (mask := mask_g10_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_42_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_43_2 : statsWU 257 83 40 = (390566, 58020248, 20990934, 10203322074) := groupStats_257_83_40
private def ivs_g10_3_43 : List AQInterval := [⟨2, 272, 2, 5612600, 6560000, 8982061299, 8613351704, 0⟩]
private def mask_g10_3_43 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390566, 58020248, 20990934, 10203322074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_43 : checkProfileCanon true 43 10 3 ivs_g10_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_43) (mask := mask_g10_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_43_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_44_2 : statsWU 256 83 40 = (388762, 57556620, 20891468, 10084169678) := groupStats_256_83_40
private def ivs_g10_3_44 : List AQInterval := [⟨2, 273, 2, 5743671, 6560000, 0, 0, 0⟩]
private def mask_g10_3_44 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388762, 57556620, 20891468, 10084169678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_44 : checkProfileCanon true 44 10 3 ivs_g10_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_44) (mask := mask_g10_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_44_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_45_2 : statsWU 255 83 40 = (386958, 57094796, 20792002, 9965942734) := groupStats_255_83_40
private def ivs_g10_3_45 : List AQInterval := [⟨2, 274, 2, 5874742, 6560000, 0, 0, 0⟩]
private def mask_g10_3_45 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386958, 57094796, 20792002, 9965942734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_45 : checkProfileCanon true 45 10 3 ivs_g10_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_45) (mask := mask_g10_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_45_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_46_2 : statsWU 254 83 40 = (385154, 56634776, 20692536, 9848637634) := groupStats_254_83_40
private def ivs_g10_3_46 : List AQInterval := [⟨2, 275, 2, 6005813, 6560000, 0, 0, 0⟩]
private def mask_g10_3_46 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385154, 56634776, 20692536, 9848637634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_46 : checkProfileCanon true 46 10 3 ivs_g10_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_46) (mask := mask_g10_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_46_2.symm)
    (by decide +kernel)

theorem groupHi_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g10_3_7, hpr_g10_3_7⟩
  | 8 => exact ⟨ivs_g10_3_8, hpr_g10_3_8⟩
  | 9 => exact ⟨ivs_g10_3_9, hpr_g10_3_9⟩
  | 10 => exact ⟨ivs_g10_3_10, hpr_g10_3_10⟩
  | 11 => exact ⟨ivs_g10_3_11, hpr_g10_3_11⟩
  | 12 => exact ⟨ivs_g10_3_12, hpr_g10_3_12⟩
  | 13 => exact ⟨ivs_g10_3_13, hpr_g10_3_13⟩
  | 14 => exact ⟨ivs_g10_3_14, hpr_g10_3_14⟩
  | 15 => exact ⟨ivs_g10_3_15, hpr_g10_3_15⟩
  | 16 => exact ⟨ivs_g10_3_16, hpr_g10_3_16⟩
  | 17 => exact ⟨ivs_g10_3_17, hpr_g10_3_17⟩
  | 18 => exact ⟨ivs_g10_3_18, hpr_g10_3_18⟩
  | 19 => exact ⟨ivs_g10_3_19, hpr_g10_3_19⟩
  | 20 => exact ⟨ivs_g10_3_20, hpr_g10_3_20⟩
  | 21 => exact ⟨ivs_g10_3_21, hpr_g10_3_21⟩
  | 22 => exact ⟨ivs_g10_3_22, hpr_g10_3_22⟩
  | 23 => exact ⟨ivs_g10_3_23, hpr_g10_3_23⟩
  | 24 => exact ⟨ivs_g10_3_24, hpr_g10_3_24⟩
  | 25 => exact ⟨ivs_g10_3_25, hpr_g10_3_25⟩
  | 26 => exact ⟨ivs_g10_3_26, hpr_g10_3_26⟩
  | 27 => exact ⟨ivs_g10_3_27, hpr_g10_3_27⟩
  | 28 => exact ⟨ivs_g10_3_28, hpr_g10_3_28⟩
  | 29 => exact ⟨ivs_g10_3_29, hpr_g10_3_29⟩
  | 30 => exact ⟨ivs_g10_3_30, hpr_g10_3_30⟩
  | 31 => exact ⟨ivs_g10_3_31, hpr_g10_3_31⟩
  | 32 => exact ⟨ivs_g10_3_32, hpr_g10_3_32⟩
  | 33 => exact ⟨ivs_g10_3_33, hpr_g10_3_33⟩
  | 34 => exact ⟨ivs_g10_3_34, hpr_g10_3_34⟩
  | 35 => exact ⟨ivs_g10_3_35, hpr_g10_3_35⟩
  | 36 => exact ⟨ivs_g10_3_36, hpr_g10_3_36⟩
  | 37 => exact ⟨ivs_g10_3_37, hpr_g10_3_37⟩
  | 38 => exact ⟨ivs_g10_3_38, hpr_g10_3_38⟩
  | 39 => exact ⟨ivs_g10_3_39, hpr_g10_3_39⟩
  | 40 => exact ⟨ivs_g10_3_40, hpr_g10_3_40⟩
  | 41 => exact ⟨ivs_g10_3_41, hpr_g10_3_41⟩
  | 42 => exact ⟨ivs_g10_3_42, hpr_g10_3_42⟩
  | 43 => exact ⟨ivs_g10_3_43, hpr_g10_3_43⟩
  | 44 => exact ⟨ivs_g10_3_44, hpr_g10_3_44⟩
  | 45 => exact ⟨ivs_g10_3_45, hpr_g10_3_45⟩
  | 46 => exact ⟨ivs_g10_3_46, hpr_g10_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
