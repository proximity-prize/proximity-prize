import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g10_2_0 := baseRank_90_45
private abbrev pT_g10_2_0 := tailRank_90_45
private theorem hpT_g10_2_0 : buildWUTables 90 45 = (pB_g10_2_0, pT_g10_2_0) := rank_eq_90_45
private abbrev pB_g10_2_2 := baseRank_83_41
private abbrev pT_g10_2_2 := tailRank_83_41
private theorem hpT_g10_2_2 : buildWUTables 83 41 = (pB_g10_2_2, pT_g10_2_2) := rank_eq_83_41
private abbrev pB_g10_2_7 := baseRank_73_36
private abbrev pT_g10_2_7 := tailRank_73_36
private theorem hpT_g10_2_7 : buildWUTables 73 36 = (pB_g10_2_7, pT_g10_2_7) := rank_eq_73_36
private abbrev pB_g10_2_11 := baseRank_78_41
private abbrev pT_g10_2_11 := tailRank_78_41
private theorem hpT_g10_2_11 : buildWUTables 78 41 = (pB_g10_2_11, pT_g10_2_11) := rank_eq_78_41
private abbrev pB_g10_2_14 := baseRank_69_34
private abbrev pT_g10_2_14 := tailRank_69_34
private theorem hpT_g10_2_14 : buildWUTables 69 34 = (pB_g10_2_14, pT_g10_2_14) := rank_eq_69_34
private abbrev pB_g10_2_16 := baseRank_74_36
private abbrev pT_g10_2_16 := tailRank_74_36
private theorem hpT_g10_2_16 : buildWUTables 74 36 = (pB_g10_2_16, pT_g10_2_16) := rank_eq_74_36
private abbrev pB_g10_2_20 := baseRank_64_32
private abbrev pT_g10_2_20 := tailRank_64_32
private theorem hpT_g10_2_20 : buildWUTables 64 32 = (pB_g10_2_20, pT_g10_2_20) := rank_eq_64_32
private def pTbl_g10_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_2_0, pT_g10_2_0)
  | 2 => (pB_g10_2_2, pT_g10_2_2)
  | 7 => (pB_g10_2_7, pT_g10_2_7)
  | 11 => (pB_g10_2_11, pT_g10_2_11)
  | 14 => (pB_g10_2_14, pT_g10_2_14)
  | 16 => (pB_g10_2_16, pT_g10_2_16)
  | 20 => (pB_g10_2_20, pT_g10_2_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_2_8_2 : statsWU 292 83 41 = (454209, 75467623, 24513741, 15001362313) := groupStats_292_83_41
private def ivs_g10_2_8 : List AQInterval := [⟨2, 250, 4, 1025115, 1914640, 0, 0, 0⟩, ⟨2, 252, 3, 1914641, 3551256, 84145689238, 83190989596, 0⟩, ⟨2, 246, 2, 3551257, 6560000, 0, 0, 0⟩]
private def mask_g10_2_8 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454209, 75467623, 24513741, 15001362313)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_8 : checkProfileCanon true 8 10 2 ivs_g10_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_8) (mask := mask_g10_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_8_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_9_2 : statsWU 291 83 41 = (452403, 74940271, 24414110, 14847375529) := groupStats_291_83_41
private def ivs_g10_2_9 : List AQInterval := [⟨2, 252, 4, 1156186, 1677059, 0, 0, 0⟩, ⟨2, 242, 3, 1677060, 2755201, 150842870339, 148601680531, 0⟩, ⟨2, 218, 1, 2755202, 6560000, 539082422645, 538831517136, 0⟩]
private def mask_g10_2_9 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (452403, 74940271, 24414110, 14847375529)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_9 : checkProfileCanon true 9 10 2 ivs_g10_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_9) (mask := mask_g10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_9_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_10_0 : statsWU 295 90 45 = (531116, 89916775, 31034475, 18104419295) := groupStats_295_90_45
private def ivs_g10_2_10 : List AQInterval := [⟨0, 268, 4, 1287257, 2549968, 770844181, 0, 0⟩, ⟨0, 267, 3, 2549969, 4352888, 40542281624, 39662343820, 0⟩, ⟨0, 249, 2, 4352889, 6560000, 0, 0, 0⟩]
private def mask_g10_2_10 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531116, 89916775, 31034475, 18104419295)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_10 : checkProfileCanon true 10 10 2 ivs_g10_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_10) (mask := mask_g10_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_10_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_11_0 : statsWU 294 90 45 = (529000, 89292555, 30907860, 17920274395) := groupStats_294_90_45
private def ivs_g10_2_11 : List AQInterval := [⟨0, 262, 4, 1418328, 2147119, 0, 0, 0⟩, ⟨0, 255, 3, 2147120, 3409991, 155542313951, 153824140225, 0⟩, ⟨0, 250, 2, 3409992, 6560000, 0, 0, 0⟩]
private def mask_g10_2_11 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529000, 89292555, 30907860, 17920274395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_11 : checkProfileCanon true 11 10 2 ivs_g10_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_11) (mask := mask_g10_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_11_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_12_11 : statsWU 272 78 41 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_41
private def ivs_g10_2_12 : List AQInterval := [⟨11, 242, 3, 1549399, 3169593, 46129403895, 45118777786, 0⟩, ⟨11, 206, 1, 3169594, 6560000, 249189004549, 249006699294, 0⟩]
private def mask_g10_2_12 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_12 : checkProfileCanon true 12 10 2 ivs_g10_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_12) (mask := mask_g10_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_13_11 : statsWU 271 78 41 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_41
private def ivs_g10_2_13 : List AQInterval := [⟨11, 245, 3, 1680470, 3355714, 32149119697, 31322536520, 0⟩, ⟨11, 206, 1, 3355715, 6560000, 230676100230, 230518578804, 0⟩]
private def mask_g10_2_13 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_13 : checkProfileCanon true 13 10 2 ivs_g10_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_13) (mask := mask_g10_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_14_11 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_41
private def ivs_g10_2_14 : List AQInterval := [⟨11, 248, 3, 1811541, 3512318, 20747647673, 20054760135, 0⟩, ⟨11, 206, 1, 3512319, 6560000, 231931325915, 231787872426, 0⟩]
private def mask_g10_2_14 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_14 : checkProfileCanon true 14 10 2 ivs_g10_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_14) (mask := mask_g10_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_15_11 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_41
private def ivs_g10_2_15 : List AQInterval := [⟨11, 250, 3, 1942612, 3644332, 6993619681, 6315630427, 0⟩, ⟨11, 244, 2, 3644333, 6560000, 4227438993, 3859255080, 0⟩]
private def mask_g10_2_15 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_15 : checkProfileCanon true 15 10 2 ivs_g10_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_15) (mask := mask_g10_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_16_2 : statsWU 284 83 41 = (439761, 71299375, 23716693, 13798746913) := groupStats_284_83_41
private def ivs_g10_2_16 : List AQInterval := [⟨2, 259, 3, 2073683, 3461858, 103201099489, 102038773223, 0⟩, ⟨2, 252, 2, 3461859, 5830339, 173467651028, 172910931358, 0⟩, ⟨2, 262, 2, 5830340, 6560000, 0, 0, 0⟩]
private def mask_g10_2_16 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (439761, 71299375, 23716693, 13798746913)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_16 : checkProfileCanon true 16 10 2 ivs_g10_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_16) (mask := mask_g10_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_16_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_17_2 : statsWU 283 83 41 = (437955, 70786471, 23617062, 13653082177) := groupStats_283_83_41
private def ivs_g10_2_17 : List AQInterval := [⟨2, 264, 3, 2204754, 3723185, 82868870720, 81904757987, 0⟩, ⟨2, 257, 2, 3723186, 6322698, 140217820335, 139701660967, 0⟩, ⟨2, 267, 2, 6322699, 6560000, 0, 0, 0⟩]
private def mask_g10_2_17 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437955, 70786471, 23617062, 13653082177)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_17 : checkProfileCanon true 17 10 2 ivs_g10_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_17) (mask := mask_g10_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_17_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_18_2 : statsWU 282 83 41 = (436149, 70275373, 23517431, 13508441443) := groupStats_282_83_41
private def ivs_g10_2_18 : List AQInterval := [⟨2, 267, 3, 2335825, 3904386, 58334920968, 57411366561, 0⟩, ⟨2, 259, 2, 3904387, 6560000, 103182803467, 102712267292, 0⟩]
private def mask_g10_2_18 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436149, 70275373, 23517431, 13508441443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_18 : checkProfileCanon true 18 10 2 ivs_g10_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_18) (mask := mask_g10_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_18_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_19_2 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) := groupStats_281_83_41
private def ivs_g10_2_19 : List AQInterval := [⟨2, 270, 3, 2466896, 4063773, 37404327219, 36607482444, 0⟩, ⟨2, 257, 2, 4063774, 6560000, 24144149913, 23727031865, 0⟩]
private def mask_g10_2_19 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_19 : checkProfileCanon true 19 10 2 ivs_g10_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_19) (mask := mask_g10_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_19_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_20_2 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) := groupStats_280_83_41
private def ivs_g10_2_20 : List AQInterval := [⟨2, 272, 3, 2597967, 4199482, 11885687203, 11190071541, 0⟩, ⟨2, 257, 2, 4199483, 6560000, 0, 0, 0⟩]
private def mask_g10_2_20 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_20 : checkProfileCanon true 20 10 2 ivs_g10_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_20) (mask := mask_g10_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_20_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_21_2 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := groupStats_279_83_41
private def ivs_g10_2_21 : List AQInterval := [⟨2, 275, 3, 2729038, 4299025, 0, 0, 0⟩, ⟨2, 257, 2, 4299026, 6560000, 0, 0, 0⟩]
private def mask_g10_2_21 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_21 : checkProfileCanon true 21 10 2 ivs_g10_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_21) (mask := mask_g10_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_21_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_22_2 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := groupStats_278_83_41
private def ivs_g10_2_22 : List AQInterval := [⟨2, 279, 3, 2860109, 4322281, 0, 0, 0⟩, ⟨2, 258, 2, 4322282, 6560000, 0, 0, 0⟩]
private def mask_g10_2_22 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_22 : checkProfileCanon true 22 10 2 ivs_g10_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_22) (mask := mask_g10_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_22_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_23_2 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_41
private def ivs_g10_2_23 : List AQInterval := [⟨2, 275, 3, 2991180, 4041629, 0, 0, 0⟩, ⟨2, 259, 2, 4041630, 6214926, 139355178725, 138580822322, 0⟩, ⟨2, 266, 2, 6214927, 6560000, 0, 0, 0⟩]
private def mask_g10_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_23 : checkProfileCanon true 23 10 2 ivs_g10_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_23) (mask := mask_g10_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_23_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_24_0 : statsWU 281 90 45 = (501492, 81370251, 29261865, 15638265731) := groupStats_281_90_45
private def ivs_g10_2_24 : List AQInterval := [⟨0, 284, 3, 3122251, 4664048, 5954234621, 5133260260, 0⟩, ⟨0, 261, 2, 4664049, 6560000, 0, 0, 0⟩]
private def mask_g10_2_24 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501492, 81370251, 29261865, 15638265731)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_24 : checkProfileCanon true 24 10 2 ivs_g10_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_24) (mask := mask_g10_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_24_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_25_0 : statsWU 280 90 45 = (499376, 80775655, 29135250, 15471184255) := groupStats_280_90_45
private def ivs_g10_2_25 : List AQInterval := [⟨0, 288, 3, 3253322, 4758090, 0, 0, 0⟩, ⟨0, 261, 2, 4758091, 6560000, 0, 0, 0⟩]
private def mask_g10_2_25 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499376, 80775655, 29135250, 15471184255)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_25 : checkProfileCanon true 25 10 2 ivs_g10_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_25) (mask := mask_g10_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_25_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_26_0 : statsWU 279 90 45 = (497260, 80183175, 29008635, 15305289855) := groupStats_279_90_45
private def ivs_g10_2_26 : List AQInterval := [⟨0, 289, 3, 3384393, 4635689, 0, 0, 0⟩, ⟨0, 262, 2, 4635690, 6560000, 0, 0, 0⟩]
private def mask_g10_2_26 (i : Nat) : Bool := (i == 0)
private def pSt_g10_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497260, 80183175, 29008635, 15305289855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_26 : checkProfileCanon true 26 10 2 ivs_g10_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_26) (mask := mask_g10_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_0.symm)
    (by intro i hi; unfold mask_g10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_26_0.symm)
    (by decide +kernel)

private theorem hst_g10_2_27_0 : statsWU 278 90 45 = (495144, 79592811, 28882020, 15140578299) := groupStats_278_90_45
private theorem hst_g10_2_27_11 : statsWU 257 78 41 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_41
private def ivs_g10_2_27 : List AQInterval := [⟨0, 286, 3, 3515464, 4105427, 0, 0, 0⟩, ⟨11, 250, 2, 4105428, 6187165, 48665688833, 48109939670, 0⟩, ⟨11, 255, 2, 6187166, 6560000, 0, 0, 0⟩]
private def mask_g10_2_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495144, 79592811, 28882020, 15140578299)
  | 11 => (350400, 51646000, 17737460, 9059177200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_27 : checkProfileCanon true 27 10 2 ivs_g10_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_27) (mask := mask_g10_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_0.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_27_0.symm | inr hi => subst hi; exact hst_g10_2_27_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_28_20 : statsWU 227 64 32 = (213444, 27542262, 8874976, 4256576478) := groupStats_227_64_32
private def ivs_g10_2_28 : List AQInterval := [⟨20, 228, 2, 3646535, 5947094, 25570610692, 25071955104, 0⟩, ⟨20, 232, 2, 5947095, 6560000, 0, 0, 0⟩]
private def mask_g10_2_28 (i : Nat) : Bool := (i == 20)
private def pSt_g10_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (213444, 27542262, 8874976, 4256576478)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_28 : checkProfileCanon true 28 10 2 ivs_g10_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_28) (mask := mask_g10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_20.symm)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_2_29_20 : statsWU 226 64 32 = (212355, 27295059, 8828688, 4200461397) := groupStats_226_64_32
private def ivs_g10_2_29 : List AQInterval := [⟨20, 230, 2, 3777606, 6118580, 14913017891, 14574433583, 0⟩, ⟨20, 233, 2, 6118581, 6560000, 0, 0, 0⟩]
private def mask_g10_2_29 (i : Nat) : Bool := (i == 20)
private def pSt_g10_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212355, 27295059, 8828688, 4200461397)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_29 : checkProfileCanon true 29 10 2 ivs_g10_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_29) (mask := mask_g10_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_20.symm)
    (by intro i hi; unfold mask_g10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_2_30_20 : statsWU 225 64 32 = (211266, 27048945, 8782400, 4144839633) := groupStats_225_64_32
private def ivs_g10_2_30 : List AQInterval := [⟨20, 231, 2, 3908677, 6235379, 3718961775, 3469184649, 0⟩, ⟨20, 236, 2, 6235380, 6560000, 0, 0, 0⟩]
private def mask_g10_2_30 (i : Nat) : Bool := (i == 20)
private def pSt_g10_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211266, 27048945, 8782400, 4144839633)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_30 : checkProfileCanon true 30 10 2 ivs_g10_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_30) (mask := mask_g10_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_20.symm)
    (by intro i hi; unfold mask_g10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_2_31_20 : statsWU 224 64 32 = (210177, 26803920, 8736112, 4089709008) := groupStats_224_64_32
private def ivs_g10_2_31 : List AQInterval := [⟨20, 233, 2, 4039748, 6229889, 0, 0, 0⟩, ⟨20, 198, 1, 6229890, 6560000, 0, 0, 0⟩]
private def mask_g10_2_31 (i : Nat) : Bool := (i == 20)
private def pSt_g10_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (210177, 26803920, 8736112, 4089709008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_31 : checkProfileCanon true 31 10 2 ivs_g10_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_31) (mask := mask_g10_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_20.symm)
    (by intro i hi; unfold mask_g10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_31_20.symm)
    (by decide +kernel)

private theorem hst_g10_2_32_7 : statsWU 191 73 36 = (218633, 24704826, 10274345, 3257581084) := groupStats_191_73_36
private def ivs_g10_2_32 : List AQInterval := [⟨7, 214, 2, 4170819, 6422390, 71269374, 0, 0⟩, ⟨7, 218, 2, 6422391, 6560000, 0, 0, 0⟩]
private def mask_g10_2_32 (i : Nat) : Bool := (i == 7)
private def pSt_g10_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218633, 24704826, 10274345, 3257581084)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_32 : checkProfileCanon true 32 10 2 ivs_g10_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_32) (mask := mask_g10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_7.symm)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_32_7.symm)
    (by decide +kernel)

private theorem hst_g10_2_33_7 : statsWU 190 73 36 = (217227, 24436280, 10206154, 3206288798) := groupStats_190_73_36
private theorem hst_g10_2_33_14 : statsWU 241 69 34 = (261450, 35882490, 11718630, 5890103520) := groupStats_241_69_34
private def ivs_g10_2_33 : List AQInterval := [⟨7, 214, 2, 4301890, 4435684, 0, 0, 0⟩, ⟨14, 246, 2, 4435685, 6560000, 19362013784, 18663437682, 0⟩]
private def mask_g10_2_33 (i : Nat) : Bool := (i == 7) || ((i == 14))
private def pSt_g10_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (217227, 24436280, 10206154, 3206288798)
  | 14 => (261450, 35882490, 11718630, 5890103520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_33 : checkProfileCanon true 33 10 2 ivs_g10_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_33) (mask := mask_g10_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_7.symm | inr hi => subst hi; exact hpT_g10_2_14.symm)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_33_7.symm | inr hi => subst hi; exact hst_g10_2_33_14.symm)
    (by decide +kernel)

private theorem hst_g10_2_34_16 : statsWU 233 74 36 = (284271, 38202944, 13625731, 6087495596) := groupStats_233_74_36
private def ivs_g10_2_34 : List AQInterval := [⟨16, 241, 2, 4432961, 6560000, 48231457428, 47058708229, 0⟩]
private def mask_g10_2_34 (i : Nat) : Bool := (i == 16)
private def pSt_g10_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (284271, 38202944, 13625731, 6087495596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_34 : checkProfileCanon true 34 10 2 ivs_g10_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_34) (mask := mask_g10_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_35_16 : statsWU 232 74 36 = (282828, 37866725, 13554802, 6009156569) := groupStats_232_74_36
private def ivs_g10_2_35 : List AQInterval := [⟨16, 241, 2, 4564032, 6560000, 26465722582, 25955684001, 0⟩]
private def mask_g10_2_35 (i : Nat) : Bool := (i == 16)
private def pSt_g10_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (282828, 37866725, 13554802, 6009156569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_35 : checkProfileCanon true 35 10 2 ivs_g10_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_35) (mask := mask_g10_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_35_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_36_11 : statsWU 248 78 41 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_41
private def ivs_g10_2_36 : List AQInterval := [⟨11, 260, 2, 4695103, 6486079, 33941717003, 33061699197, 0⟩, ⟨11, 258, 2, 6486080, 6560000, 0, 0, 0⟩]
private def mask_g10_2_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336000, 48002800, 16991000, 8137351600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_36 : checkProfileCanon true 36 10 2 ivs_g10_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_36) (mask := mask_g10_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_37_11 : statsWU 247 78 41 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_41
private def ivs_g10_2_37 : List AQInterval := [⟨11, 259, 2, 4826174, 6560000, 12331530906, 11898784738, 0⟩]
private def mask_g10_2_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_37 : checkProfileCanon true 37 10 2 ivs_g10_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_37) (mask := mask_g10_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_38_11 : statsWU 246 78 41 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_41
private def ivs_g10_2_38 : List AQInterval := [⟨11, 259, 2, 4957245, 6560000, 162415381, 0, 0⟩]
private def mask_g10_2_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_38 : checkProfileCanon true 38 10 2 ivs_g10_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_38) (mask := mask_g10_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_39_11 : statsWU 245 78 41 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_41
private def ivs_g10_2_39 : List AQInterval := [⟨11, 260, 2, 5088316, 6560000, 0, 0, 0⟩]
private def mask_g10_2_39 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_39 : checkProfileCanon true 39 10 2 ivs_g10_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_39) (mask := mask_g10_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_39_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_40_2 : statsWU 260 83 41 = (396417, 59488135, 21325549, 10578107113) := groupStats_260_83_41
private def ivs_g10_2_40 : List AQInterval := [⟨2, 273, 2, 5219387, 6560000, 73612587177, 72666652790, 0⟩]
private def mask_g10_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_40 : checkProfileCanon true 40 10 2 ivs_g10_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_40) (mask := mask_g10_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_41_2 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) := groupStats_259_83_41
private def ivs_g10_2_41 : List AQInterval := [⟨2, 272, 2, 5350458, 6560000, 43551295825, 42878101604, 0⟩]
private def mask_g10_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_41 : checkProfileCanon true 41 10 2 ivs_g10_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_41) (mask := mask_g10_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_41_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_42_2 : statsWU 258 83 41 = (392805, 58550821, 21126287, 10334873227) := groupStats_258_83_41
private def ivs_g10_2_42 : List AQInterval := [⟨2, 272, 2, 5481529, 6560000, 22361167722, 21849539911, 0⟩]
private def mask_g10_2_42 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_42 : checkProfileCanon true 42 10 2 ivs_g10_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_42) (mask := mask_g10_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_42_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_43_2 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) := groupStats_257_83_41
private def ivs_g10_2_43 : List AQInterval := [⟨2, 272, 2, 5612600, 6560000, 13446871449, 12874458418, 0⟩]
private def mask_g10_2_43 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_43 : checkProfileCanon true 43 10 2 ivs_g10_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_43) (mask := mask_g10_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_43_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_44_2 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) := groupStats_256_83_41
private def ivs_g10_2_44 : List AQInterval := [⟨2, 273, 2, 5743671, 6560000, 0, 0, 0⟩]
private def mask_g10_2_44 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_44 : checkProfileCanon true 44 10 2 ivs_g10_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_44) (mask := mask_g10_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_44_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_45_2 : statsWU 255 83 41 = (387387, 57158395, 20827394, 9977016133) := groupStats_255_83_41
private def ivs_g10_2_45 : List AQInterval := [⟨2, 274, 2, 5874742, 6560000, 0, 0, 0⟩]
private def mask_g10_2_45 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387387, 57158395, 20827394, 9977016133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_45 : checkProfileCanon true 45 10 2 ivs_g10_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_45) (mask := mask_g10_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_45_2.symm)
    (by decide +kernel)

private theorem hst_g10_2_46_2 : statsWU 254 83 41 = (385581, 56697865, 20727763, 9859580983) := groupStats_254_83_41
private def ivs_g10_2_46 : List AQInterval := [⟨2, 275, 2, 6005813, 6560000, 0, 0, 0⟩]
private def mask_g10_2_46 (i : Nat) : Bool := (i == 2)
private def pSt_g10_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385581, 56697865, 20727763, 9859580983)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_46 : checkProfileCanon true 46 10 2 ivs_g10_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_46) (mask := mask_g10_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_2_2.symm)
    (by intro i hi; unfold mask_g10_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_2_46_2.symm)
    (by decide +kernel)

theorem groupHi_10_2_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 46) :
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
  | 8 => exact ⟨ivs_g10_2_8, hpr_g10_2_8⟩
  | 9 => exact ⟨ivs_g10_2_9, hpr_g10_2_9⟩
  | 10 => exact ⟨ivs_g10_2_10, hpr_g10_2_10⟩
  | 11 => exact ⟨ivs_g10_2_11, hpr_g10_2_11⟩
  | 12 => exact ⟨ivs_g10_2_12, hpr_g10_2_12⟩
  | 13 => exact ⟨ivs_g10_2_13, hpr_g10_2_13⟩
  | 14 => exact ⟨ivs_g10_2_14, hpr_g10_2_14⟩
  | 15 => exact ⟨ivs_g10_2_15, hpr_g10_2_15⟩
  | 16 => exact ⟨ivs_g10_2_16, hpr_g10_2_16⟩
  | 17 => exact ⟨ivs_g10_2_17, hpr_g10_2_17⟩
  | 18 => exact ⟨ivs_g10_2_18, hpr_g10_2_18⟩
  | 19 => exact ⟨ivs_g10_2_19, hpr_g10_2_19⟩
  | 20 => exact ⟨ivs_g10_2_20, hpr_g10_2_20⟩
  | 21 => exact ⟨ivs_g10_2_21, hpr_g10_2_21⟩
  | 22 => exact ⟨ivs_g10_2_22, hpr_g10_2_22⟩
  | 23 => exact ⟨ivs_g10_2_23, hpr_g10_2_23⟩
  | 24 => exact ⟨ivs_g10_2_24, hpr_g10_2_24⟩
  | 25 => exact ⟨ivs_g10_2_25, hpr_g10_2_25⟩
  | 26 => exact ⟨ivs_g10_2_26, hpr_g10_2_26⟩
  | 27 => exact ⟨ivs_g10_2_27, hpr_g10_2_27⟩
  | 28 => exact ⟨ivs_g10_2_28, hpr_g10_2_28⟩
  | 29 => exact ⟨ivs_g10_2_29, hpr_g10_2_29⟩
  | 30 => exact ⟨ivs_g10_2_30, hpr_g10_2_30⟩
  | 31 => exact ⟨ivs_g10_2_31, hpr_g10_2_31⟩
  | 32 => exact ⟨ivs_g10_2_32, hpr_g10_2_32⟩
  | 33 => exact ⟨ivs_g10_2_33, hpr_g10_2_33⟩
  | 34 => exact ⟨ivs_g10_2_34, hpr_g10_2_34⟩
  | 35 => exact ⟨ivs_g10_2_35, hpr_g10_2_35⟩
  | 36 => exact ⟨ivs_g10_2_36, hpr_g10_2_36⟩
  | 37 => exact ⟨ivs_g10_2_37, hpr_g10_2_37⟩
  | 38 => exact ⟨ivs_g10_2_38, hpr_g10_2_38⟩
  | 39 => exact ⟨ivs_g10_2_39, hpr_g10_2_39⟩
  | 40 => exact ⟨ivs_g10_2_40, hpr_g10_2_40⟩
  | 41 => exact ⟨ivs_g10_2_41, hpr_g10_2_41⟩
  | 42 => exact ⟨ivs_g10_2_42, hpr_g10_2_42⟩
  | 43 => exact ⟨ivs_g10_2_43, hpr_g10_2_43⟩
  | 44 => exact ⟨ivs_g10_2_44, hpr_g10_2_44⟩
  | 45 => exact ⟨ivs_g10_2_45, hpr_g10_2_45⟩
  | 46 => exact ⟨ivs_g10_2_46, hpr_g10_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
