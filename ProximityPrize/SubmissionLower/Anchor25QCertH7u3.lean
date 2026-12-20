import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g7_3_0 := baseRank_93_44
private abbrev pT_g7_3_0 := tailRank_93_44
private theorem hpT_g7_3_0 : buildWUTables 93 44 = (pB_g7_3_0, pT_g7_3_0) := rank_eq_93_44
private abbrev pB_g7_3_1 := baseRank_64_28
private abbrev pT_g7_3_1 := tailRank_64_28
private theorem hpT_g7_3_1 : buildWUTables 64 28 = (pB_g7_3_1, pT_g7_3_1) := rank_eq_64_28
private abbrev pB_g7_3_2 := baseRank_86_40
private abbrev pT_g7_3_2 := tailRank_86_40
private theorem hpT_g7_3_2 : buildWUTables 86 40 = (pB_g7_3_2, pT_g7_3_2) := rank_eq_86_40
private abbrev pB_g7_3_9 := baseRank_64_29
private abbrev pT_g7_3_9 := tailRank_64_29
private theorem hpT_g7_3_9 : buildWUTables 64 29 = (pB_g7_3_9, pT_g7_3_9) := rank_eq_64_29
private abbrev pB_g7_3_11 := baseRank_81_40
private abbrev pT_g7_3_11 := tailRank_81_40
private theorem hpT_g7_3_11 : buildWUTables 81 40 = (pB_g7_3_11, pT_g7_3_11) := rank_eq_81_40
private abbrev pB_g7_3_16 := baseRank_77_35
private abbrev pT_g7_3_16 := tailRank_77_35
private theorem hpT_g7_3_16 : buildWUTables 77 35 = (pB_g7_3_16, pT_g7_3_16) := rank_eq_77_35
private abbrev pB_g7_3_21 := baseRank_84_39
private abbrev pT_g7_3_21 := tailRank_84_39
private theorem hpT_g7_3_21 : buildWUTables 84 39 = (pB_g7_3_21, pT_g7_3_21) := rank_eq_84_39
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 1 => (pB_g7_3_1, pT_g7_3_1)
  | 2 => (pB_g7_3_2, pT_g7_3_2)
  | 9 => (pB_g7_3_9, pT_g7_3_9)
  | 11 => (pB_g7_3_11, pT_g7_3_11)
  | 16 => (pB_g7_3_16, pT_g7_3_16)
  | 21 => (pB_g7_3_21, pT_g7_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_2 : statsWU 296 86 40 = (489458, 82650957, 27295586, 16667164487) := groupStats_296_86_40
private def ivs_g7_3_4 : List AQInterval := [⟨2, 254, 6, 510989, 1423969, 0, 0, 0⟩, ⟨2, 230, 3, 1423970, 2497053, 337662953174, 337205471812, 0⟩, ⟨2, 233, 3, 2497054, 3410217, 0, 0, 0⟩, ⟨2, 280, 3, 3410218, 6560000, 0, 0, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489458, 82650957, 27295586, 16667164487)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_4 : checkProfileCanon true 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_4_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_5_2 : statsWU 295 86 40 = (487531, 82080565, 27185665, 16498328455) := groupStats_295_86_40
private def ivs_g7_3_5 : List AQInterval := [⟨2, 248, 6, 642060, 1108669, 0, 0, 0⟩, ⟨2, 252, 5, 1108670, 2039232, 37082909640, 36327835887, 0⟩, ⟨2, 253, 5, 2039233, 2112674, 0, 0, 0⟩, ⟨2, 229, 2, 2112675, 6560000, 0, 0, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (487531, 82080565, 27185665, 16498328455)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_5 : checkProfileCanon true 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_5_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_6_2 : statsWU 294 86 40 = (485604, 81512100, 27075744, 16330631280) := groupStats_294_86_40
private def ivs_g7_3_6 : List AQInterval := [⟨2, 252, 6, 773131, 992127, 0, 0, 0⟩, ⟨2, 250, 5, 992128, 1793021, 122276421049, 121475607338, 0⟩, ⟨2, 250, 5, 1793022, 1971772, 0, 0, 0⟩, ⟨2, 227, 2, 1971773, 4117208, 478972099872, 478634726493, 0⟩, ⟨2, 227, 2, 4117209, 6170568, 0, 0, 0⟩, ⟨2, 284, 3, 6170569, 6560000, 0, 0, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (485604, 81512100, 27075744, 16330631280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_6 : checkProfileCanon true 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_7_2 : statsWU 293 86 40 = (483677, 80945562, 26965823, 16164069108) := groupStats_293_86_40
private def ivs_g7_3_7 : List AQInterval := [⟨2, 257, 6, 904202, 993178, 0, 0, 0⟩, ⟨2, 253, 5, 993179, 1806415, 126269988249, 125455657482, 0⟩, ⟨2, 259, 4, 1806416, 3031766, 105816101103, 105207910998, 0⟩, ⟨2, 286, 3, 3031767, 6560000, 0, 0, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483677, 80945562, 26965823, 16164069108)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_7 : checkProfileCanon true 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_8_2 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) := groupStats_292_86_40
private def ivs_g7_3_8 : List AQInterval := [⟨2, 256, 5, 1035273, 1305682, 129738755749, 128911092134, 0⟩, ⟨2, 259, 5, 1305683, 2206098, 0, 0, 0⟩, ⟨2, 245, 3, 2206099, 3445995, 248370132978, 247915711692, 0⟩, ⟨2, 245, 3, 3445996, 3894828, 0, 0, 0⟩, ⟨2, 287, 3, 3894829, 6560000, 0, 0, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (481750, 80380951, 26855902, 15998638085)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_8 : checkProfileCanon true 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_8_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_9_2 : statsWU 291 86 40 = (479823, 79818267, 26745981, 15834334357) := groupStats_291_86_40
private def ivs_g7_3_9 : List AQInterval := [⟨2, 261, 5, 1166344, 1592186, 92740355749, 91917282248, 0⟩, ⟨2, 264, 5, 1592187, 2314875, 0, 0, 0⟩, ⟨2, 249, 3, 2314876, 3688927, 226827726246, 226373304960, 0⟩, ⟨2, 249, 3, 3688928, 4100964, 0, 0, 0⟩, ⟨2, 289, 3, 4100965, 6560000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479823, 79818267, 26745981, 15834334357)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_9 : checkProfileCanon true 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_9_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_10_2 : statsWU 290 86 40 = (477896, 79257510, 26636060, 15671154070) := groupStats_290_86_40
private def ivs_g7_3_10 : List AQInterval := [⟨2, 267, 5, 1297415, 2311628, 13796399151, 13000350234, 0⟩, ⟨2, 267, 5, 2311629, 2344423, 0, 0, 0⟩, ⟨2, 253, 3, 2344424, 3853799, 239352499328, 238885837738, 0⟩, ⟨2, 252, 3, 3853800, 4228853, 0, 0, 0⟩, ⟨2, 290, 3, 4228854, 6558694, 0, 0, 0⟩, ⟨2, 291, 3, 6558695, 6560000, 0, 0, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477896, 79257510, 26636060, 15671154070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_10 : checkProfileCanon true 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_10_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_11_2 : statsWU 289 86 40 = (475969, 78698680, 26526139, 15509093370) := groupStats_289_86_40
private def ivs_g7_3_11 : List AQInterval := [⟨2, 271, 5, 1428486, 2337064, 0, 0, 0⟩, ⟨2, 273, 4, 2337065, 3637065, 0, 0, 0⟩, ⟨2, 274, 4, 3637066, 3676412, 0, 0, 0⟩, ⟨2, 292, 3, 3676413, 6560000, 0, 0, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475969, 78698680, 26526139, 15509093370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_11 : checkProfileCanon true 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_11_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_12_2 : statsWU 288 86 40 = (474042, 78141777, 26416218, 15348148403) := groupStats_288_86_40
private def ivs_g7_3_12 : List AQInterval := [⟨2, 267, 5, 1559557, 1892866, 0, 0, 0⟩, ⟨2, 255, 4, 1892867, 2602153, 136635301103, 136023287491, 0⟩, ⟨2, 257, 4, 2602154, 2888947, 0, 0, 0⟩, ⟨2, 242, 2, 2888948, 5298514, 407164077432, 406826704053, 0⟩, ⟨2, 239, 2, 5298515, 6560000, 0, 0, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474042, 78141777, 26416218, 15348148403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_12 : checkProfileCanon true 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_12_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_13_0 : statsWU 292 93 44 = (554625, 93446250, 33401880, 18656843250) := groupStats_292_93_44
private def ivs_g7_3_13 : List AQInterval := [⟨0, 276, 5, 1690628, 2525314, 0, 0, 0⟩, ⟨0, 279, 5, 2525315, 2611855, 0, 0, 0⟩, ⟨0, 282, 4, 2611856, 3909445, 0, 0, 0⟩, ⟨0, 295, 3, 3909446, 6560000, 0, 0, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554625, 93446250, 33401880, 18656843250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_13 : checkProfileCanon true 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_13_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_14_0 : statsWU 291 93 44 = (552375, 92789250, 33262935, 18464999250) := groupStats_291_93_44
private def ivs_g7_3_14 : List AQInterval := [⟨0, 278, 5, 1821699, 2328694, 0, 0, 0⟩, ⟨0, 274, 4, 2328695, 3373749, 123505433257, 122788713674, 0⟩, ⟨0, 276, 4, 3373750, 3623588, 0, 0, 0⟩, ⟨0, 243, 2, 3623589, 6560000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552375, 92789250, 33262935, 18464999250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_14 : checkProfileCanon true 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_14_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_15_11 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private def ivs_g7_3_15 : List AQInterval := [⟨11, 253, 4, 1952770, 2181086, 52102644921, 51554335914, 0⟩, ⟨11, 256, 4, 2181087, 3164145, 0, 0, 0⟩, ⟨11, 256, 3, 3164146, 4897412, 0, 0, 0⟩, ⟨11, 291, 3, 4897413, 6560000, 0, 0, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_15 : checkProfileCanon true 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_16_11 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private def ivs_g7_3_16 : List AQInterval := [⟨11, 257, 4, 2083841, 2860868, 34882644921, 34337754084, 0⟩, ⟨11, 260, 4, 2860869, 3259970, 0, 0, 0⟩, ⟨11, 234, 2, 3259971, 5486184, 173441386728, 173163489507, 0⟩, ⟨11, 231, 2, 5486185, 6294296, 0, 0, 0⟩, ⟨11, 234, 2, 6294297, 6560000, 0, 0, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_16 : checkProfileCanon true 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_17_11 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g7_3_17 : List AQInterval := [⟨11, 263, 4, 2214912, 3293244, 0, 0, 0⟩, ⟨11, 264, 4, 3293245, 3327370, 0, 0, 0⟩, ⟨11, 233, 2, 3327371, 5433182, 156401398872, 156131705259, 0⟩, ⟨11, 233, 2, 5433183, 6396835, 0, 0, 0⟩, ⟨11, 235, 2, 6396836, 6560000, 0, 0, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_17 : checkProfileCanon true 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_18_2 : statsWU 282 86 40 = (462480, 74840826, 25756692, 14405693170) := groupStats_282_86_40
private def ivs_g7_3_18 : List AQInterval := [⟨2, 276, 4, 2345983, 3308136, 63553621225, 62918962733, 0⟩, ⟨2, 277, 4, 3308137, 3528038, 0, 0, 0⟩, ⟨2, 274, 3, 3528039, 5221321, 0, 0, 0⟩, ⟨2, 301, 3, 5221322, 6557916, 0, 0, 0⟩, ⟨2, 302, 3, 6557917, 6560000, 0, 0, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462480, 74840826, 25756692, 14405693170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_18 : checkProfileCanon true 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_18_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_19_2 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) := groupStats_281_86_40
private def ivs_g7_3_19 : List AQInterval := [⟨2, 278, 4, 2477054, 2926861, 67144003682, 66501935185, 0⟩, ⟨2, 281, 4, 2926862, 3624584, 0, 0, 0⟩, ⟨2, 278, 3, 3624585, 5411949, 0, 0, 0⟩, ⟨2, 302, 3, 5411950, 6560000, 0, 0, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460553, 74297412, 25646771, 14252450422)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_19 : checkProfileCanon true 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_19_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_20_2 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) := groupStats_280_86_40
private def ivs_g7_3_20 : List AQInterval := [⟨2, 283, 4, 2608125, 3626015, 0, 0, 0⟩, ⟨2, 284, 4, 3626016, 3658953, 0, 0, 0⟩, ⟨2, 281, 3, 3658954, 5427291, 54757272474, 54302851188, 0⟩, ⟨2, 280, 3, 5427292, 5488522, 0, 0, 0⟩, ⟨2, 303, 3, 5488523, 6560000, 0, 0, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458626, 73755925, 25536850, 14100292575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_20 : checkProfileCanon true 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_20_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_21_2 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) := groupStats_279_86_40
private def ivs_g7_3_21 : List AQInterval := [⟨2, 286, 4, 2739196, 3573382, 0, 0, 0⟩, ⟨2, 278, 3, 3573383, 5179737, 79422872474, 78965391112, 0⟩, ⟨2, 278, 3, 5179738, 5347412, 0, 0, 0⟩, ⟨2, 304, 3, 5347413, 6560000, 0, 0, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456699, 73216365, 25426929, 13949215775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_21 : checkProfileCanon true 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_21_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_22_0 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) := groupStats_283_93_44
private def ivs_g7_3_22 : List AQInterval := [⟨0, 292, 4, 2870267, 3941491, 0, 0, 0⟩, ⟨0, 294, 4, 3941492, 4014801, 0, 0, 0⟩, ⟨0, 255, 2, 4014802, 6007138, 330655188705, 330292082580, 0⟩, ⟨0, 255, 2, 6007139, 6560000, 0, 0, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534375, 87614250, 32151375, 16977092250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_22 : checkProfileCanon true 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_22_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_23_0 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) := groupStats_282_93_44
private def ivs_g7_3_23 : List AQInterval := [⟨0, 299, 4, 3001338, 4100078, 0, 0, 0⟩, ⟨0, 256, 2, 4100079, 6013041, 335675983524, 335310197649, 0⟩, ⟨0, 257, 2, 6013042, 6560000, 0, 0, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532125, 86977500, 32012430, 16796892000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_23 : checkProfileCanon true 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_23_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_24_0 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) := groupStats_281_93_44
private def ivs_g7_3_24 : List AQInterval := [⟨0, 296, 4, 3132409, 3783595, 0, 0, 0⟩, ⟨0, 285, 3, 3783596, 5361923, 111835494087, 111303171873, 0⟩, ⟨0, 287, 3, 5361924, 5680401, 0, 0, 0⟩, ⟨0, 305, 3, 5680402, 6560000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529875, 86343000, 31873485, 16617963000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_24 : checkProfileCanon true 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_24_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_25_0 : statsWU 280 93 44 = (527625, 85710750, 31734540, 16440300750) := groupStats_280_93_44
private theorem hst_g7_3_25_11 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_40
private def ivs_g7_3_25 : List AQInterval := [⟨0, 299, 4, 3263480, 3431802, 0, 0, 0⟩, ⟨11, 261, 3, 3431803, 4583539, 39115034636, 38724020602, 0⟩, ⟨11, 263, 3, 4583540, 4893412, 0, 0, 0⟩, ⟨11, 242, 2, 4893413, 6560000, 0, 0, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527625, 85710750, 31734540, 16440300750)
  | 11 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_25 : checkProfileCanon true 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_25_0.symm | inr hi => subst hi; exact hst_g7_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_26_16 : statsWU 241 77 35 = (315018, 43821042, 15654366, 7224021672) := groupStats_241_77_35
private def ivs_g7_3_26 : List AQInterval := [⟨16, 253, 3, 3394551, 4965292, 47701542836, 47355330649, 0⟩, ⟨16, 254, 3, 4965293, 5403291, 0, 0, 0⟩, ⟨16, 231, 2, 5403292, 6560000, 911528919, 724396617, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 16)
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (315018, 43821042, 15654366, 7224021672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon true 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_16.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_26_16.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_16 : statsWU 240 77 35 = (313470, 43447974, 15575448, 7134112284) := groupStats_240_77_35
private def ivs_g7_3_27 : List AQInterval := [⟨16, 256, 3, 3525622, 5400445, 0, 0, 0⟩, ⟨16, 257, 3, 5400446, 5446325, 0, 0, 0⟩, ⟨16, 233, 2, 5446326, 6560000, 7170721587, 6979901949, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 16)
private def pSt_g7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (313470, 43447974, 15575448, 7134112284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_27 : checkProfileCanon true 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_16.symm)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_27_16.symm)
    (by decide +kernel)

private theorem hst_g7_3_28_11 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_40
private def ivs_g7_3_28 : List AQInterval := [⟨11, 268, 3, 3656693, 4788907, 31523010550, 31123941386, 0⟩, ⟨11, 270, 3, 4788908, 5110232, 0, 0, 0⟩, ⟨11, 243, 2, 5110233, 6560000, 0, 0, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_28 : checkProfileCanon true 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_29_11 : statsWU 255 81 40 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_40
private def ivs_g7_3_29 : List AQInterval := [⟨11, 273, 3, 3787764, 5040001, 20860998575, 20459291743, 0⟩, ⟨11, 273, 3, 5040002, 5199029, 0, 0, 0⟩, ⟨11, 244, 2, 5199030, 6560000, 0, 0, 0⟩]
private def mask_g7_3_29 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_29 : checkProfileCanon true 29 7 3 ivs_g7_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_29) (mask := mask_g7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_30_9 : statsWU 161 64 29 = (140400, 13449870, 5746790, 1498938210) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 64 29 = (34560, 1542870, 1265740, 74702250)) (by decide +kernel : tailPlate 64 29 = (1080, 45725)) (by decide +kernel)
private def ivs_g7_3_30 : List AQInterval := [⟨9, 186, 2, 3918835, 6560000, 0, 0, 0⟩]
private def mask_g7_3_30 (i : Nat) : Bool := (i == 9)
private def pSt_g7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (140400, 13449870, 5746790, 1498938210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_30 : checkProfileCanon true 30 7 3 ivs_g7_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_30) (mask := mask_g7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g7_3_9.symm)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g7_3_30_9.symm)
    (by decide +kernel)

private theorem hst_g7_3_31_2 : statsWU 269 86 40 = (437429, 67926750, 24327719, 12497057480) := groupStats_269_86_40
private def ivs_g7_3_31 : List AQInterval := [⟨2, 288, 3, 4049906, 5196376, 74939625826, 74464181405, 0⟩, ⟨2, 287, 3, 5196377, 5425361, 0, 0, 0⟩, ⟨2, 257, 2, 5425362, 6560000, 0, 0, 0⟩]
private def mask_g7_3_31 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437429, 67926750, 24327719, 12497057480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_31 : checkProfileCanon true 31 7 3 ivs_g7_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_31) (mask := mask_g7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_31_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_32_2 : statsWU 268 86 40 = (435502, 67408387, 24217798, 12357617833) := groupStats_268_86_40
private def ivs_g7_3_32 : List AQInterval := [⟨2, 292, 3, 4180977, 5409176, 53163619214, 52688251414, 0⟩, ⟨2, 291, 3, 5409177, 5575198, 0, 0, 0⟩, ⟨2, 258, 2, 5575199, 6560000, 0, 0, 0⟩]
private def mask_g7_3_32 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (435502, 67408387, 24217798, 12357617833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_32 : checkProfileCanon true 32 7 3 ivs_g7_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_32) (mask := mask_g7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_32_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_33_2 : statsWU 267 86 40 = (433575, 66891951, 24107877, 12219212985) := groupStats_267_86_40
private def ivs_g7_3_33 : List AQInterval := [⟨2, 293, 3, 4312048, 5612609, 0, 0, 0⟩, ⟨2, 295, 3, 5612610, 5708647, 0, 0, 0⟩, ⟨2, 260, 2, 5708648, 6560000, 106799322312, 106517030301, 0⟩]
private def mask_g7_3_33 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (433575, 66891951, 24107877, 12219212985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_33 : checkProfileCanon true 33 7 3 ivs_g7_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_33) (mask := mask_g7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_33_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_34_2 : statsWU 266 86 40 = (431648, 66377442, 23997956, 12081839082) := groupStats_266_86_40
private def ivs_g7_3_34 : List AQInterval := [⟨2, 298, 3, 4443119, 5771081, 0, 0, 0⟩, ⟨2, 261, 2, 5771082, 6560000, 84162526800, 83884824903, 0⟩]
private def mask_g7_3_34 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431648, 66377442, 23997956, 12081839082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_34 : checkProfileCanon true 34 7 3 ivs_g7_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_34) (mask := mask_g7_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_34_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_35_2 : statsWU 265 86 40 = (429721, 65864860, 23888035, 11945492270) := groupStats_265_86_40
private def ivs_g7_3_35 : List AQInterval := [⟨2, 301, 3, 4574190, 5789532, 0, 0, 0⟩, ⟨2, 261, 2, 5789533, 6560000, 84162526800, 83884824903, 0⟩]
private def mask_g7_3_35 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429721, 65864860, 23888035, 11945492270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_35 : checkProfileCanon true 35 7 3 ivs_g7_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_35) (mask := mask_g7_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_35_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_36_2 : statsWU 264 86 40 = (427794, 65354205, 23778114, 11810168695) := groupStats_264_86_40
private def ivs_g7_3_36 : List AQInterval := [⟨2, 299, 3, 4705261, 5535472, 0, 0, 0⟩, ⟨2, 259, 2, 5535473, 6560000, 0, 0, 0⟩]
private def mask_g7_3_36 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427794, 65354205, 23778114, 11810168695)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_36 : checkProfileCanon true 36 7 3 ivs_g7_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_36) (mask := mask_g7_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_36_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_37_0 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) := groupStats_268_93_44
private def ivs_g7_3_37 : List AQInterval := [⟨0, 314, 3, 4836332, 6402808, 0, 0, 0⟩, ⟨0, 320, 3, 6402809, 6560000, 0, 0, 0⟩]
private def mask_g7_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500625, 78299250, 30067200, 14405522250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_37 : checkProfileCanon true 37 7 3 ivs_g7_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_37) (mask := mask_g7_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_38_0 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) := groupStats_267_93_44
private def ivs_g7_3_38 : List AQInterval := [⟨0, 317, 3, 4967403, 6375094, 0, 0, 0⟩, ⟨0, 272, 2, 6375095, 6560000, 67996014624, 67675784499, 0⟩]
private def mask_g7_3_38 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498375, 77696250, 29928255, 14243918250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_38 : checkProfileCanon true 38 7 3 ivs_g7_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_38) (mask := mask_g7_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_38_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_39_0 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) := groupStats_266_93_44
private def ivs_g7_3_39 : List AQInterval := [⟨0, 313, 3, 5098474, 6117418, 0, 0, 0⟩, ⟨0, 269, 2, 6117419, 6560000, 84584819808, 84264589683, 0⟩]
private def mask_g7_3_39 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 77095500, 29789310, 14083518000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_39 : checkProfileCanon true 39 7 3 ivs_g7_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_39) (mask := mask_g7_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_39_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_40_0 : statsWU 265 93 44 = (493875, 76497000, 29650365, 13924317000) := groupStats_265_93_44
private def ivs_g7_3_40 : List AQInterval := [⟨0, 312, 3, 5229545, 5670373, 0, 0, 0⟩, ⟨0, 265, 2, 5670374, 6560000, 96162430176, 95844879801, 0⟩]
private def mask_g7_3_40 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493875, 76497000, 29650365, 13924317000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_40 : checkProfileCanon true 40 7 3 ivs_g7_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_40) (mask := mask_g7_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_40_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_41_0 : statsWU 264 93 44 = (491625, 75900750, 29511420, 13766310750) := groupStats_264_93_44
private def ivs_g7_3_41 : List AQInterval := [⟨0, 313, 3, 5360616, 5515327, 0, 0, 0⟩, ⟨0, 269, 2, 5515328, 6560000, 210834378345, 210482024568, 0⟩]
private def mask_g7_3_41 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (491625, 75900750, 29511420, 13766310750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_41 : checkProfileCanon true 41 7 3 ivs_g7_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_41) (mask := mask_g7_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_41_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_42_21 : statsWU 232 84 39 = (351440, 47862540, 19008020, 7640921540) := groupStats_232_84_39
private def ivs_g7_3_42 : List AQInterval := [⟨21, 254, 2, 5491687, 6560000, 30959380845, 30707430750, 0⟩]
private def mask_g7_3_42 (i : Nat) : Bool := (i == 21)
private def pSt_g7_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (351440, 47862540, 19008020, 7640921540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_42 : checkProfileCanon true 42 7 3 ivs_g7_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_42) (mask := mask_g7_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_21.symm)
    (by intro i hi; unfold mask_g7_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_42_21.symm)
    (by decide +kernel)

private theorem hst_g7_3_43_9 : statsWU 148 64 29 = (126360, 11273670, 5152365, 1161430650) := groupStats_148_64_29
private def ivs_g7_3_43 : List AQInterval := [⟨9, 158, 1, 5622758, 6560000, 52300679247, 52246251738, 0⟩]
private def mask_g7_3_43 (i : Nat) : Bool := (i == 9)
private def pSt_g7_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (126360, 11273670, 5152365, 1161430650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_43 : checkProfileCanon true 43 7 3 ivs_g7_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_43) (mask := mask_g7_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_9.symm)
    (by intro i hi; unfold mask_g7_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_43_9.symm)
    (by decide +kernel)

private theorem hst_g7_3_44_11 : statsWU 240 81 40 = (345261, 48175820, 18092480, 7928145400) := groupStats_240_81_40
private def ivs_g7_3_44 : List AQInterval := [⟨11, 259, 2, 5753829, 6560000, 36869390776, 36620210153, 0⟩]
private def mask_g7_3_44 (i : Nat) : Bool := (i == 11)
private def pSt_g7_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345261, 48175820, 18092480, 7928145400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_44 : checkProfileCanon true 44 7 3 ivs_g7_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_44) (mask := mask_g7_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_44_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_45_0 : statsWU 260 93 44 = (482625, 73538250, 28955640, 13146143250) := groupStats_260_93_44
private def ivs_g7_3_45 : List AQInterval := [⟨0, 271, 2, 5884900, 6560000, 157586388705, 157244753928, 0⟩]
private def mask_g7_3_45 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (482625, 73538250, 28955640, 13146143250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_45 : checkProfileCanon true 45 7 3 ivs_g7_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_45) (mask := mask_g7_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_45_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_46_2 : statsWU 254 86 40 = (408524, 60353640, 22678904, 10512363100) := groupStats_254_86_40
private def ivs_g7_3_46 : List AQInterval := [⟨2, 273, 2, 6015971, 6560000, 106927281920, 106628938405, 0⟩]
private def mask_g7_3_46 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (408524, 60353640, 22678904, 10512363100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_46 : checkProfileCanon true 46 7 3 ivs_g7_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_46) (mask := mask_g7_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_46_2.symm)
    (by decide +kernel)

theorem groupHi_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, hpr_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, hpr_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, hpr_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, hpr_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, hpr_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, hpr_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, hpr_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, hpr_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, hpr_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, hpr_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, hpr_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, hpr_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, hpr_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, hpr_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, hpr_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, hpr_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, hpr_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, hpr_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, hpr_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, hpr_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, hpr_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, hpr_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, hpr_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, hpr_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, hpr_g7_3_28⟩
  | 29 => exact ⟨ivs_g7_3_29, hpr_g7_3_29⟩
  | 30 => exact ⟨ivs_g7_3_30, hpr_g7_3_30⟩
  | 31 => exact ⟨ivs_g7_3_31, hpr_g7_3_31⟩
  | 32 => exact ⟨ivs_g7_3_32, hpr_g7_3_32⟩
  | 33 => exact ⟨ivs_g7_3_33, hpr_g7_3_33⟩
  | 34 => exact ⟨ivs_g7_3_34, hpr_g7_3_34⟩
  | 35 => exact ⟨ivs_g7_3_35, hpr_g7_3_35⟩
  | 36 => exact ⟨ivs_g7_3_36, hpr_g7_3_36⟩
  | 37 => exact ⟨ivs_g7_3_37, hpr_g7_3_37⟩
  | 38 => exact ⟨ivs_g7_3_38, hpr_g7_3_38⟩
  | 39 => exact ⟨ivs_g7_3_39, hpr_g7_3_39⟩
  | 40 => exact ⟨ivs_g7_3_40, hpr_g7_3_40⟩
  | 41 => exact ⟨ivs_g7_3_41, hpr_g7_3_41⟩
  | 42 => exact ⟨ivs_g7_3_42, hpr_g7_3_42⟩
  | 43 => exact ⟨ivs_g7_3_43, hpr_g7_3_43⟩
  | 44 => exact ⟨ivs_g7_3_44, hpr_g7_3_44⟩
  | 45 => exact ⟨ivs_g7_3_45, hpr_g7_3_45⟩
  | 46 => exact ⟨ivs_g7_3_46, hpr_g7_3_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
