import ProximityPrize.SubmissionLower.AnchorRankGroup24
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
private abbrev pB_g10_2_22 := baseRank_64_34
private abbrev pT_g10_2_22 := tailRank_64_34
private theorem hpT_g10_2_22 : buildWUTables 64 34 = (pB_g10_2_22, pT_g10_2_22) := rank_eq_64_34
private abbrev pB_g10_2_34 := baseRank_70_34
private abbrev pT_g10_2_34 := tailRank_70_34
private theorem hpT_g10_2_34 : buildWUTables 70 34 = (pB_g10_2_34, pT_g10_2_34) := rank_eq_70_34
private def pTbl_g10_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 22 => (pB_g10_2_22, pT_g10_2_22)
  | 34 => (pB_g10_2_34, pT_g10_2_34)
  | 0 => (pB_g10_2_0, pT_g10_2_0)
  | 2 => (pB_g10_2_2, pT_g10_2_2)
  | 7 => (pB_g10_2_7, pT_g10_2_7)
  | 11 => (pB_g10_2_11, pT_g10_2_11)
  | 14 => (pB_g10_2_14, pT_g10_2_14)
  | 16 => (pB_g10_2_16, pT_g10_2_16)
  | 20 => (pB_g10_2_20, pT_g10_2_20)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_2_8_2 : statsWU 292 83 41 = (454209, 75467623, 24513741, 15001362313) := groupStats_292_83_41
private def ivs_g10_2_8 : List AQInterval := [⟨2, 250, 4, 1025304, 1895921, 0, 0, 0⟩, ⟨2, 251, 3, 1895922, 3479569, 90603672474, 90144803994, 0⟩, ⟨2, 252, 3, 3479570, 3722515, 0, 0, 0⟩, ⟨2, 246, 2, 3722516, 6560000, 0, 0, 0⟩]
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
private theorem hst_g10_2_9_11 : statsWU 275 78 41 = (379200, 59321200, 19230380, 11105393200) := groupStats_275_78_41
private def ivs_g10_2_9 : List AQInterval := [⟨2, 252, 4, 1156375, 1665489, 0, 0, 0⟩, ⟨11, 239, 3, 1665490, 3264271, 37909004556, 37506288153, 0⟩, ⟨2, 214, 1, 3264272, 6560000, 498412464522, 498217445418, 0⟩]
private def mask_g10_2_9 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g10_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (452403, 74940271, 24414110, 14847375529)
  | 11 => (379200, 59321200, 19230380, 11105393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_9 : checkProfileCanon true 9 10 2 ivs_g10_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_9) (mask := mask_g10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_2.symm | inr hi => subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_9_2.symm | inr hi => subst hi; exact hst_g10_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_10_0 : statsWU 295 90 45 = (531116, 89916775, 31034475, 18104419295) := groupStats_295_90_45
private def ivs_g10_2_10 : List AQInterval := [⟨0, 267, 4, 1287446, 2532162, 0, 0, 0⟩, ⟨0, 268, 3, 2532163, 4281091, 97371463497, 96828791493, 0⟩, ⟨0, 267, 3, 4281092, 4421912, 0, 0, 0⟩, ⟨0, 249, 2, 4421913, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_11 : List AQInterval := [⟨0, 262, 4, 1418517, 2114686, 0, 0, 0⟩, ⟨0, 253, 3, 2114687, 3178159, 197742686416, 197196660953, 0⟩, ⟨0, 255, 3, 3178160, 3669020, 0, 0, 0⟩, ⟨0, 250, 2, 3669021, 6558816, 0, 0, 0⟩, ⟨0, 251, 2, 6558817, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_12 : List AQInterval := [⟨11, 241, 3, 1549588, 2788788, 69750957156, 69323102316, 0⟩, ⟨11, 242, 3, 2788789, 3479554, 0, 0, 0⟩, ⟨11, 206, 1, 3479555, 6560000, 243535710568, 243372464168, 0⟩]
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
private def ivs_g10_2_13 : List AQInterval := [⟨11, 242, 3, 1680659, 3273020, 25069004556, 24668836893, 0⟩, ⟨11, 245, 3, 3273021, 3579422, 0, 0, 0⟩, ⟨11, 206, 1, 3579423, 6560000, 243535710568, 243372464168, 0⟩]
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
private def ivs_g10_2_14 : List AQInterval := [⟨11, 249, 3, 1811730, 3442787, 30762963018, 30345174510, 0⟩, ⟨11, 248, 3, 3442788, 3666891, 0, 0, 0⟩, ⟨11, 206, 1, 3666892, 6560000, 234783712592, 234623006992, 0⟩]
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
private def ivs_g10_2_15 : List AQInterval := [⟨11, 252, 3, 1942801, 3604036, 17962963018, 17547715310, 0⟩, ⟨11, 250, 3, 3604037, 3694218, 0, 0, 0⟩, ⟨11, 244, 2, 3694219, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_16 : List AQInterval := [⟨2, 260, 3, 2073872, 3299296, 134424392936, 133928511352, 0⟩, ⟨2, 259, 3, 3299297, 3804819, 0, 0, 0⟩, ⟨2, 252, 2, 3804820, 6399265, 0, 0, 0⟩, ⟨2, 254, 2, 6399266, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_17 : List AQInterval := [⟨2, 263, 3, 2204943, 3672225, 83170012618, 82688303537, 0⟩, ⟨2, 264, 3, 3672226, 4028103, 0, 0, 0⟩, ⟨2, 257, 2, 4028104, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_18 : List AQInterval := [⟨2, 267, 3, 2336014, 3882309, 61858006039, 61376329115, 0⟩, ⟨2, 267, 3, 3882310, 4127610, 0, 0, 0⟩, ⟨2, 259, 2, 4127611, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_19 : List AQInterval := [⟨2, 269, 3, 2467085, 4019312, 36936412618, 36460439393, 0⟩, ⟨2, 270, 3, 4019313, 4214583, 0, 0, 0⟩, ⟨2, 257, 2, 4214584, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_20 : List AQInterval := [⟨2, 271, 3, 2598156, 4151663, 12024419214, 11554155246, 0⟩, ⟨2, 272, 3, 4151664, 4243276, 0, 0, 0⟩, ⟨2, 257, 2, 4243277, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_21 : List AQInterval := [⟨2, 274, 3, 2729227, 4254873, 0, 0, 0⟩, ⟨2, 257, 2, 4254874, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_22 : List AQInterval := [⟨2, 279, 3, 2860298, 4311180, 0, 0, 0⟩, ⟨2, 258, 2, 4311181, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_23 : List AQInterval := [⟨2, 275, 3, 2991369, 4012188, 0, 0, 0⟩, ⟨2, 258, 2, 4012189, 6096497, 147016868460, 146708207709, 0⟩, ⟨2, 259, 2, 6096498, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_24 : List AQInterval := [⟨0, 282, 3, 3122440, 4592146, 0, 0, 0⟩, ⟨0, 284, 3, 4592147, 4681443, 0, 0, 0⟩, ⟨0, 261, 2, 4681444, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_25 : List AQInterval := [⟨0, 288, 3, 3253511, 4719652, 5838603245, 5283366985, 0⟩, ⟨0, 261, 2, 4719653, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_26 : List AQInterval := [⟨0, 289, 3, 3384582, 4613176, 0, 0, 0⟩, ⟨0, 262, 2, 4613177, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_27 : List AQInterval := [⟨0, 286, 3, 3515653, 4062723, 0, 0, 0⟩, ⟨11, 247, 2, 4062724, 5972633, 45175374588, 44918118588, 0⟩, ⟨11, 250, 2, 5972634, 6546333, 0, 0, 0⟩, ⟨11, 251, 2, 6546334, 6560000, 0, 0, 0⟩]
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
private theorem hst_g10_2_28_22 : statsWU 231 64 34 = (217800, 28541964, 9060128, 4486013532) := groupStats_231_64_34
private def ivs_g10_2_28 : List AQInterval := [⟨22, 231, 2, 3646724, 5800843, 25164357028, 24985375136, 0⟩, ⟨20, 246, 2, 5800844, 6560000, 0, 0, 0⟩]
private def mask_g10_2_28 (i : Nat) : Bool := (i == 20) || (((i == 22)))
private def pSt_g10_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (213444, 27542262, 8874976, 4256576478)
  | 22 => (217800, 28541964, 9060128, 4486013532)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_28 : checkProfileCanon true 28 10 2 ivs_g10_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_28) (mask := mask_g10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_20.symm | inr hi => subst hi; exact hpT_g10_2_22.symm)
    (by intro i hi; unfold mask_g10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_28_20.symm | inr hi => subst hi; exact hst_g10_2_28_22.symm)
    (by decide +kernel)

private theorem hst_g10_2_29_20 : statsWU 226 64 32 = (212355, 27295059, 8828688, 4200461397) := groupStats_226_64_32
private def ivs_g10_2_29 : List AQInterval := [⟨20, 229, 2, 3777795, 5992085, 17487570964, 17315074067, 0⟩, ⟨20, 230, 2, 5992086, 6371234, 0, 0, 0⟩, ⟨20, 233, 2, 6371235, 6556757, 0, 0, 0⟩, ⟨20, 234, 2, 6556758, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_30 : List AQInterval := [⟨20, 229, 2, 3908866, 4401042, 17455570964, 17283078037, 0⟩, ⟨20, 231, 2, 4401043, 6294336, 0, 0, 0⟩, ⟨20, 236, 2, 6294337, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_31 : List AQInterval := [⟨20, 230, 2, 4039937, 5807505, 5724373822, 5554470923, 0⟩, ⟨20, 198, 1, 5807506, 6560000, 115046214885, 114958451286, 0⟩]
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

private theorem hst_g10_2_32_34 : statsWU 223 70 34 = (244755, 31433535, 11098080, 4791871665) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 70 34 = (45325, 2217040, 1827280, 117531610)) (by decide +kernel : tailPlate 70 34 = (1295, 60200)) (by decide +kernel)
private def ivs_g10_2_32 : List AQInterval := [⟨34, 236, 2, 4171008, 6560000, 35375502575, 35173636015, 0⟩]
private def mask_g10_2_32 (i : Nat) : Bool := (i == 34)
private def pSt_g10_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 34 => (244755, 31433535, 11098080, 4791871665)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_32 : checkProfileCanon true 32 10 2 ivs_g10_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_32) (mask := mask_g10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g10_2_34.symm)
    (by intro i hi; unfold mask_g10_2_32 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g10_2_32_34.symm)
    (by decide +kernel)

private theorem hst_g10_2_33_7 : statsWU 190 73 36 = (217227, 24436280, 10206154, 3206288798) := groupStats_190_73_36
private theorem hst_g10_2_33_16 : statsWU 234 74 36 = (285714, 38540606, 13696660, 6166508504) := groupStats_234_74_36
private def ivs_g10_2_33 : List AQInterval := [⟨7, 214, 2, 4302079, 4367880, 0, 0, 0⟩, ⟨16, 241, 2, 4367881, 6560000, 49189848393, 48964757730, 0⟩]
private def mask_g10_2_33 (i : Nat) : Bool := (i == 7) || (((i == 16)))
private def pSt_g10_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (217227, 24436280, 10206154, 3206288798)
  | 16 => (285714, 38540606, 13696660, 6166508504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_33 : checkProfileCanon true 33 10 2 ivs_g10_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_33) (mask := mask_g10_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_2_7.symm | inr hi => subst hi; exact hpT_g10_2_16.symm)
    (by intro i hi; unfold mask_g10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_2_33_7.symm | inr hi => subst hi; exact hst_g10_2_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_2_34_16 : statsWU 233 74 36 = (284271, 38202944, 13625731, 6087495596) := groupStats_233_74_36
private def ivs_g10_2_34 : List AQInterval := [⟨16, 242, 2, 4433150, 6560000, 51119444767, 50892675191, 0⟩]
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
private def ivs_g10_2_35 : List AQInterval := [⟨16, 242, 2, 4564221, 6560000, 33109852026, 32888198589, 0⟩]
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
private def ivs_g10_2_36 : List AQInterval := [⟨11, 260, 2, 4695292, 6403418, 39359338366, 39088856708, 0⟩, ⟨11, 260, 2, 6403419, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_37 : List AQInterval := [⟨11, 262, 2, 4826363, 6382533, 42061330391, 41787146311, 0⟩, ⟨11, 259, 2, 6382534, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_2_38 : List AQInterval := [⟨11, 261, 2, 4957434, 6560000, 3203358437, 2948021932, 0⟩]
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
private def ivs_g10_2_39 : List AQInterval := [⟨11, 260, 2, 5088505, 6560000, 0, 0, 0⟩]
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

private theorem hst_g10_2_40_11 : statsWU 244 78 41 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 78 41 = (62400, 3406000, 2808260, 201401200)) (by decide +kernel : tailPlate 78 41 = (1600, 82940)) (by decide +kernel)
private def ivs_g10_2_40 : List AQInterval := [⟨11, 261, 2, 5219576, 6560000, 3105358437, 2850041385, 0⟩]
private def mask_g10_2_40 (i : Nat) : Bool := (i == 11)
private def pSt_g10_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (329600, 46425200, 16659240, 7748465200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_2_40 : checkProfileCanon true 40 10 2 ivs_g10_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_2) (ySt := yStLit) (pSt := pSt_g10_2_40) (mask := mask_g10_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g10_2_11.symm)
    (by intro i hi; unfold mask_g10_2_40 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g10_2_40_11.symm)
    (by decide +kernel)

private theorem hst_g10_2_41_2 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) := groupStats_259_83_41
private def ivs_g10_2_41 : List AQInterval := [⟨2, 273, 2, 5350647, 6560000, 74879246082, 74570650836, 0⟩]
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
private def ivs_g10_2_42 : List AQInterval := [⟨2, 272, 2, 5481718, 6560000, 48805659497, 48505624762, 0⟩]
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
private def ivs_g10_2_43 : List AQInterval := [⟨2, 273, 2, 5612789, 6560000, 28533663977, 28237922797, 0⟩]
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
private def ivs_g10_2_44 : List AQInterval := [⟨2, 273, 2, 5743860, 6560000, 5298472945, 5009174678, 0⟩]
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
private def ivs_g10_2_45 : List AQInterval := [⟨2, 274, 2, 5874931, 6560000, 8204068460, 7912629172, 0⟩]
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
private def ivs_g10_2_46 : List AQInterval := [⟨2, 276, 2, 6006002, 6560000, 0, 0, 0⟩]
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
