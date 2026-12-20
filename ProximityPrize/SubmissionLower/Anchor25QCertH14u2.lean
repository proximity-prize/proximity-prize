import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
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

private abbrev pB_g14_2_0 := baseRank_86_45
private abbrev pT_g14_2_0 := tailRank_86_45
private theorem hpT_g14_2_0 : buildWUTables 86 45 = (pB_g14_2_0, pT_g14_2_0) := rank_eq_86_45
private abbrev pB_g14_2_1 := baseRank_57_29
private abbrev pT_g14_2_1 := tailRank_57_29
private theorem hpT_g14_2_1 : buildWUTables 57 29 = (pB_g14_2_1, pT_g14_2_1) := rank_eq_57_29
private abbrev pB_g14_2_2 := baseRank_79_41
private abbrev pT_g14_2_2 := tailRank_79_41
private theorem hpT_g14_2_2 : buildWUTables 79 41 = (pB_g14_2_2, pT_g14_2_2) := rank_eq_79_41
private abbrev pB_g14_2_11 := baseRank_74_41
private abbrev pT_g14_2_11 := tailRank_74_41
private theorem hpT_g14_2_11 : buildWUTables 74 41 = (pB_g14_2_11, pT_g14_2_11) := rank_eq_74_41
private abbrev pB_g14_2_13 := baseRank_49_26
private abbrev pT_g14_2_13 := tailRank_49_26
private theorem hpT_g14_2_13 : buildWUTables 49 26 = (pB_g14_2_13, pT_g14_2_13) := rank_eq_49_26
private abbrev pB_g14_2_17 := baseRank_54_29
private abbrev pT_g14_2_17 := tailRank_54_29
private theorem hpT_g14_2_17 : buildWUTables 54 29 = (pB_g14_2_17, pT_g14_2_17) := rank_eq_54_29
private abbrev pB_g14_2_39 := baseRank_98_52
private abbrev pT_g14_2_39 := tailRank_98_52
private theorem hpT_g14_2_39 : buildWUTables 98 52 = (pB_g14_2_39, pT_g14_2_39) := rank_eq_98_52
private abbrev pB_g14_2_40 := baseRank_104_55
private abbrev pT_g14_2_40 := tailRank_104_55
private theorem hpT_g14_2_40 : buildWUTables 104 55 = (pB_g14_2_40, pT_g14_2_40) := rank_eq_104_55
private abbrev pB_g14_2_26 := baseRank_98_52
private abbrev pT_g14_2_26 := tailRank_98_52
private theorem hpT_g14_2_26 : buildWUTables 98 52 = (pB_g14_2_26, pT_g14_2_26) := rank_eq_98_52
private def pTbl_g14_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 26 => (pB_g14_2_26, pT_g14_2_26)
  | 0 => (pB_g14_2_0, pT_g14_2_0)
  | 1 => (pB_g14_2_1, pT_g14_2_1)
  | 2 => (pB_g14_2_2, pT_g14_2_2)
  | 11 => (pB_g14_2_11, pT_g14_2_11)
  | 13 => (pB_g14_2_13, pT_g14_2_13)
  | 17 => (pB_g14_2_17, pT_g14_2_17)
  | 39 => (pB_g14_2_39, pT_g14_2_39)
  | 40 => (pB_g14_2_40, pT_g14_2_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g14_2_12_11 : statsWU 272 74 41 = (340784, 52477487, 16409426, 9703587223) := groupStats_272_74_41
private def ivs_g14_2_12 : List AQInterval := [⟨11, 233, 2, 1536296, 3474752, 86741302819, 86447303675, 0⟩, ⟨11, 232, 2, 3474753, 4537337, 0, 0, 0⟩, ⟨11, 206, 1, 4537338, 6560000, 129879722712, 129743858196, 0⟩]
private def mask_g14_2_12 (i : Nat) : Bool := (i == 11)
private def pSt_g14_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340784, 52477487, 16409426, 9703587223)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_12 : checkProfileCanon true 12 14 2 ivs_g14_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_12) (mask := mask_g14_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_13_11 : statsWU 271 74 41 = (339340, 52084719, 16338423, 9596754327) := groupStats_271_74_41
private def ivs_g14_2_13 : List AQInterval := [⟨11, 235, 2, 1667367, 3900912, 67989310635, 67702136715, 0⟩, ⟨11, 234, 2, 3900913, 4640697, 0, 0, 0⟩, ⟨11, 208, 1, 4640698, 6560000, 133335718664, 133197561076, 0⟩]
private def mask_g14_2_13 (i : Nat) : Bool := (i == 11)
private def pSt_g14_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339340, 52084719, 16338423, 9596754327)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_13 : checkProfileCanon true 13 14 2 ivs_g14_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_13) (mask := mask_g14_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_14_11 : statsWU 270 74 41 = (337896, 51693395, 16267420, 9490705523) := groupStats_270_74_41
private def ivs_g14_2_14 : List AQInterval := [⟨11, 238, 2, 1798438, 4119218, 60087306720, 59800147092, 0⟩, ⟨11, 237, 2, 4119219, 4809436, 0, 0, 0⟩, ⟨11, 209, 1, 4809437, 6560000, 127559718664, 127422707612, 0⟩]
private def mask_g14_2_14 (i : Nat) : Bool := (i == 11)
private def pSt_g14_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337896, 51693395, 16267420, 9490705523)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_14 : checkProfileCanon true 14 14 2 ivs_g14_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_14) (mask := mask_g14_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_15_11 : statsWU 269 74 41 = (336452, 51303515, 16196417, 9385437923) := groupStats_269_74_41
private def ivs_g14_2_15 : List AQInterval := [⟨11, 240, 2, 1929509, 4293530, 51423306720, 51137866896, 0⟩, ⟨11, 239, 2, 4293531, 4896626, 0, 0, 0⟩, ⟨11, 210, 1, 4896627, 6560000, 121783718664, 121647854148, 0⟩]
private def mask_g14_2_15 (i : Nat) : Bool := (i == 11)
private def pSt_g14_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336452, 51303515, 16196417, 9385437923)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_15 : checkProfileCanon true 15 14 2 ivs_g14_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_15) (mask := mask_g14_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_16_11 : statsWU 268 74 41 = (335008, 50915079, 16125414, 9280948639) := groupStats_268_74_41
private def ivs_g14_2_16 : List AQInterval := [⟨11, 242, 2, 2060580, 4462560, 42759306720, 42475586700, 0⟩, ⟨11, 241, 2, 4462561, 4974513, 0, 0, 0⟩, ⟨11, 211, 1, 4974514, 6560000, 123511716640, 123374705588, 0⟩]
private def mask_g14_2_16 (i : Nat) : Bool := (i == 11)
private def pSt_g14_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335008, 50915079, 16125414, 9280948639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_16 : checkProfileCanon true 16 14 2 ivs_g14_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_16) (mask := mask_g14_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_17_11 : statsWU 267 74 41 = (333564, 50528087, 16054411, 9177234783) := groupStats_267_74_41
private def ivs_g14_2_17 : List AQInterval := [⟨11, 245, 2, 2191651, 4418413, 44943295060, 44654512496, 0⟩, ⟨11, 242, 2, 4418414, 4981641, 0, 0, 0⟩, ⟨11, 212, 1, 4981642, 6560000, 125239714616, 125101557028, 0⟩]
private def mask_g14_2_17 (i : Nat) : Bool := (i == 11)
private def pSt_g14_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_17 : checkProfileCanon true 17 14 2 ivs_g14_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_17) (mask := mask_g14_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_18_11 : statsWU 266 74 41 = (332120, 50142539, 15983408, 9074293467) := groupStats_266_74_41
private def ivs_g14_2_18 : List AQInterval := [⟨11, 247, 2, 2322722, 4575391, 36279295060, 35992232300, 0⟩, ⟨11, 244, 2, 4575392, 5043847, 0, 0, 0⟩, ⟨11, 213, 1, 5043848, 6560000, 119463714616, 119326703564, 0⟩]
private def mask_g14_2_18 (i : Nat) : Bool := (i == 11)
private def pSt_g14_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332120, 50142539, 15983408, 9074293467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_18 : checkProfileCanon true 18 14 2 ivs_g14_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_18) (mask := mask_g14_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_19_2 : statsWU 281 79 41 = (397700, 63507360, 20431120, 12144387780) := groupStats_281_79_41
private def ivs_g14_2_19 : List AQInterval := [⟨2, 253, 2, 2453793, 4214583, 148626393112, 148287619514, 0⟩, ⟨2, 253, 2, 4214584, 5248409, 0, 0, 0⟩, ⟨2, 275, 2, 5248410, 6560000, 0, 0, 0⟩]
private def mask_g14_2_19 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397700, 63507360, 20431120, 12144387780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_19 : checkProfileCanon true 19 14 2 ivs_g14_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_19) (mask := mask_g14_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_19_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_20_2 : statsWU 280 79 41 = (396060, 63046520, 20345020, 12014891740) := groupStats_280_79_41
private def ivs_g14_2_20 : List AQInterval := [⟨2, 254, 2, 2584864, 4740360, 93599215010, 93275961730, 0⟩, ⟨2, 255, 2, 4740361, 5351841, 0, 0, 0⟩, ⟨2, 276, 2, 5351842, 6560000, 0, 0, 0⟩]
private def mask_g14_2_20 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (396060, 63046520, 20345020, 12014891740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_20 : checkProfileCanon true 20 14 2 ivs_g14_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_20) (mask := mask_g14_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_20_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_21_2 : statsWU 279 79 41 = (394420, 62587320, 20258920, 11886315740) := groupStats_279_79_41
private def ivs_g14_2_21 : List AQInterval := [⟨2, 259, 2, 2715935, 4884342, 101605593112, 101272653032, 0⟩, ⟨2, 258, 2, 4884343, 5517607, 0, 0, 0⟩, ⟨2, 277, 2, 5517608, 6560000, 0, 0, 0⟩]
private def mask_g14_2_21 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394420, 62587320, 20258920, 11886315740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_21 : checkProfileCanon true 21 14 2 ivs_g14_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_21) (mask := mask_g14_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_21_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_22_2 : statsWU 278 79 41 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_41
private def ivs_g14_2_22 : List AQInterval := [⟨2, 261, 2, 2847006, 5058646, 85861593112, 85530606272, 0⟩, ⟨2, 260, 2, 5058647, 5603563, 0, 0, 0⟩, ⟨2, 279, 2, 5603564, 6560000, 0, 0, 0⟩]
private def mask_g14_2_22 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_22 : checkProfileCanon true 22 14 2 ivs_g14_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_22) (mask := mask_g14_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_22_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_23_2 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_41
private def ivs_g14_2_23 : List AQInterval := [⟨2, 263, 2, 2978077, 5228383, 70117593112, 69788559512, 0⟩, ⟨2, 262, 2, 5228384, 5681590, 0, 0, 0⟩, ⟨2, 281, 2, 5681591, 6559144, 0, 0, 0⟩, ⟨2, 282, 2, 6559145, 6560000, 0, 0, 0⟩]
private def mask_g14_2_23 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_23 : checkProfileCanon true 23 14 2 ivs_g14_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_23) (mask := mask_g14_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_23_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_24_2 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_41
private def ivs_g14_2_24 : List AQInterval := [⟨2, 265, 2, 3109148, 5393598, 54373593112, 54046512752, 0⟩, ⟨2, 263, 2, 5393599, 5689192, 0, 0, 0⟩, ⟨2, 227, 1, 5689193, 6560000, 238470064522, 238307294522, 0⟩]
private def mask_g14_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_24 : checkProfileCanon true 24 14 2 ivs_g14_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_24) (mask := mask_g14_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_25_2 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_41
private def ivs_g14_2_25 : List AQInterval := [⟨2, 268, 2, 3240219, 5343822, 58981580132, 58648775032, 0⟩, ⟨2, 265, 2, 5343823, 5751508, 0, 0, 0⟩, ⟨2, 228, 1, 5751509, 6560000, 227974064522, 227812596682, 0⟩]
private def mask_g14_2_25 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_25 : checkProfileCanon true 25 14 2 ivs_g14_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_25) (mask := mask_g14_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_25_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_26_2 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_41
private def ivs_g14_2_26 : List AQInterval := [⟨2, 265, 2, 3371290, 5687035, 0, 0, 0⟩, ⟨2, 267, 2, 5687036, 5801328, 0, 0, 0⟩, ⟨2, 229, 1, 5801329, 6560000, 231289262278, 231126492278, 0⟩]
private def mask_g14_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_26 : checkProfileCanon true 26 14 2 ivs_g14_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_26) (mask := mask_g14_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_27_2 : statsWU 273 79 41 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_41
private def ivs_g14_2_27 : List AQInterval := [⟨2, 269, 2, 3502361, 5830906, 0, 0, 0⟩, ⟨2, 270, 2, 5830907, 5877838, 0, 0, 0⟩, ⟨2, 229, 1, 5877839, 6560000, 231289262278, 231126492278, 0⟩]
private def mask_g14_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_27 : checkProfileCanon true 27 14 2 ivs_g14_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_27) (mask := mask_g14_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_28_2 : statsWU 272 79 41 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_41
private def ivs_g14_2_28 : List AQInterval := [⟨2, 272, 2, 3633432, 5871400, 0, 0, 0⟩, ⟨2, 229, 1, 5871401, 6560000, 231289262278, 231126492278, 0⟩]
private def mask_g14_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_28 : checkProfileCanon true 28 14 2 ivs_g14_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_28) (mask := mask_g14_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_28_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_29_2 : statsWU 271 79 41 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_41
private def ivs_g14_2_29 : List AQInterval := [⟨2, 274, 2, 3764503, 5792780, 0, 0, 0⟩, ⟨2, 232, 1, 5792781, 6560000, 241234855546, 241068179066, 0⟩]
private def mask_g14_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g14_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_29 : checkProfileCanon true 29 14 2 ivs_g14_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_29) (mask := mask_g14_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_2.symm)
    (by intro i hi; unfold mask_g14_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g14_2_30_0 : statsWU 275 86 45 = (451088, 71410812, 25164546, 13418142540) := groupStats_275_86_45
private def ivs_g14_2_30 : List AQInterval := [⟨0, 276, 2, 3895574, 6016911, 54536671308, 54161214513, 0⟩, ⟨0, 275, 2, 6016912, 6332413, 0, 0, 0⟩, ⟨0, 279, 2, 6332414, 6560000, 0, 0, 0⟩]
private def mask_g14_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g14_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451088, 71410812, 25164546, 13418142540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_30 : checkProfileCanon true 30 14 2 ivs_g14_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_30) (mask := mask_g14_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_0.symm)
    (by intro i hi; unfold mask_g14_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g14_2_31_0 : statsWU 274 86 45 = (449152, 70878412, 25053864, 13271732540) := groupStats_274_86_45
private def ivs_g14_2_31 : List AQInterval := [⟨0, 278, 2, 4026645, 6183418, 35951071308, 35577920289, 0⟩, ⟨0, 277, 2, 6183419, 6387050, 0, 0, 0⟩, ⟨0, 281, 2, 6387051, 6560000, 0, 0, 0⟩]
private def mask_g14_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_g14_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449152, 70878412, 25053864, 13271732540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_31 : checkProfileCanon true 31 14 2 ivs_g14_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_31) (mask := mask_g14_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_0.symm)
    (by intro i hi; unfold mask_g14_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_31_0.symm)
    (by decide +kernel)

private theorem hst_g14_2_32_0 : statsWU 273 86 45 = (447216, 70347948, 24943182, 13126385404) := groupStats_273_86_45
private def ivs_g14_2_32 : List AQInterval := [⟨0, 278, 2, 4157716, 6370560, 0, 0, 0⟩, ⟨0, 279, 2, 6370561, 6425659, 0, 0, 0⟩, ⟨0, 282, 2, 6425660, 6560000, 0, 0, 0⟩]
private def mask_g14_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_g14_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447216, 70347948, 24943182, 13126385404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_32 : checkProfileCanon true 32 14 2 ivs_g14_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_32) (mask := mask_g14_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_0.symm)
    (by intro i hi; unfold mask_g14_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_32_0.symm)
    (by decide +kernel)

private theorem hst_g14_2_33_0 : statsWU 272 86 45 = (445280, 69819420, 24832500, 12982097260) := groupStats_272_86_45
private def ivs_g14_2_33 : List AQInterval := [⟨0, 282, 2, 4288787, 6487244, 0, 0, 0⟩, ⟨0, 284, 2, 6487245, 6560000, 0, 0, 0⟩]
private def mask_g14_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_g14_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445280, 69819420, 24832500, 12982097260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_33 : checkProfileCanon true 33 14 2 ivs_g14_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_33) (mask := mask_g14_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_0.symm)
    (by intro i hi; unfold mask_g14_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_33_0.symm)
    (by decide +kernel)

private theorem hst_g14_2_34_0 : statsWU 271 86 45 = (443344, 69292828, 24721818, 12838864236) := groupStats_271_86_45
private def ivs_g14_2_34 : List AQInterval := [⟨0, 284, 2, 4419858, 6440489, 0, 0, 0⟩, ⟨0, 238, 1, 6440490, 6560000, 273561203424, 273369824016, 0⟩]
private def mask_g14_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_g14_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443344, 69292828, 24721818, 12838864236)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_34 : checkProfileCanon true 34 14 2 ivs_g14_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_34) (mask := mask_g14_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_0.symm)
    (by intro i hi; unfold mask_g14_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_34_0.symm)
    (by decide +kernel)

private theorem hst_g14_2_35_0 : statsWU 270 86 45 = (441408, 68768172, 24611136, 12696682460) := groupStats_270_86_45
private theorem hst_g14_2_35_11 : statsWU 249 74 41 = (307572, 43809155, 14776357, 7439691243) := groupStats_249_74_41
private def ivs_g14_2_35 : List AQInterval := [⟨0, 283, 2, 4550929, 6220325, 0, 0, 0⟩, ⟨11, 220, 1, 6220326, 6560000, 86535712592, 86404434220, 0⟩]
private def mask_g14_2_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g14_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441408, 68768172, 24611136, 12696682460)
  | 11 => (307572, 43809155, 14776357, 7439691243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_35 : checkProfileCanon true 35 14 2 ivs_g14_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_35) (mask := mask_g14_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_0.symm | inr hi => subst hi; exact hpT_g14_2_11.symm)
    (by intro i hi; unfold mask_g14_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_35_0.symm | inr hi => subst hi; exact hst_g14_2_35_11.symm)
    (by decide +kernel)

private theorem hst_g14_2_36_0 : statsWU 269 86 45 = (439472, 68245452, 24500454, 12555548060) := groupStats_269_86_45
private theorem hst_g14_2_36_1 : statsWU 174 57 29 = (127455, 12841780, 4695970, 1531028030) := groupStats_174_57_29
private def ivs_g14_2_36 : List AQInterval := [⟨0, 279, 2, 4682000, 5709656, 0, 0, 0⟩, ⟨1, 175, 1, 5709657, 6560000, 0, 0, 0⟩]
private def mask_g14_2_36 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439472, 68245452, 24500454, 12555548060)
  | 1 => (127455, 12841780, 4695970, 1531028030)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_36 : checkProfileCanon true 36 14 2 ivs_g14_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_36) (mask := mask_g14_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_0.symm | inr hi => subst hi; exact hpT_g14_2_1.symm)
    (by intro i hi; unfold mask_g14_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_36_0.symm | inr hi => subst hi; exact hst_g14_2_36_1.symm)
    (by decide +kernel)

private theorem hst_g14_2_37_0 : statsWU 268 86 45 = (437536, 67724668, 24389772, 12415457164) := groupStats_268_86_45
private theorem hst_g14_2_37_1 : statsWU 173 57 29 = (126585, 12690400, 4663055, 1504687910) := groupStats_173_57_29
private def ivs_g14_2_37 : List AQInterval := [⟨0, 281, 2, 4813071, 5408919, 0, 0, 0⟩, ⟨1, 177, 1, 5408920, 6560000, 15011055051, 14951647971, 0⟩]
private def mask_g14_2_37 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g14_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437536, 67724668, 24389772, 12415457164)
  | 1 => (126585, 12690400, 4663055, 1504687910)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_37 : checkProfileCanon true 37 14 2 ivs_g14_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_37) (mask := mask_g14_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_0.symm | inr hi => subst hi; exact hpT_g14_2_1.symm)
    (by intro i hi; unfold mask_g14_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_37_0.symm | inr hi => subst hi; exact hst_g14_2_37_1.symm)
    (by decide +kernel)

private theorem hst_g14_2_38_0 : statsWU 267 86 45 = (435600, 67205820, 24279090, 12276405900) := groupStats_267_86_45
private theorem hst_g14_2_38_13 : statsWU 179 49 26 = (101075, 10249200, 3214575, 1248406900) := groupStats_179_49_26
private def ivs_g14_2_38 : List AQInterval := [⟨0, 283, 2, 4944142, 5321175, 0, 0, 0⟩, ⟨13, 183, 1, 5321176, 6560000, 6751872110, 6700262110, 0⟩]
private def mask_g14_2_38 (i : Nat) : Bool := (i == 0) || ((i == 13))
private def pSt_g14_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (435600, 67205820, 24279090, 12276405900)
  | 13 => (101075, 10249200, 3214575, 1248406900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_38 : checkProfileCanon true 38 14 2 ivs_g14_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_38) (mask := mask_g14_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_0.symm | inr hi => subst hi; exact hpT_g14_2_13.symm)
    (by intro i hi; unfold mask_g14_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_38_0.symm | inr hi => subst hi; exact hst_g14_2_38_13.symm)
    (by decide +kernel)

private theorem hst_g14_2_39_0 : statsWU 266 86 45 = (433664, 66688908, 24168408, 12138390396) := groupStats_266_86_45
private theorem hst_g14_2_39_26 : statsWU 338 98 52 = (725000, 139766875, 46207000, 32176111875) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 98 52 = (122500, 8421875, 6942075, 626801875)) (by decide +kernel : tailPlate 98 52 = (2500, 162925)) (by decide +kernel)
private def ivs_g14_2_39 : List AQInterval := [⟨0, 285, 2, 5075213, 5303745, 0, 0, 0⟩, ⟨26, 321, 2, 5303746, 6560000, 163240159815, 162692299815, 0⟩]
private def mask_g14_2_39 (i : Nat) : Bool := (i == 0) || (((i == 26)))
private def pSt_g14_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (433664, 66688908, 24168408, 12138390396)
  | 26 => (725000, 139766875, 46207000, 32176111875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_39 : checkProfileCanon true 39 14 2 ivs_g14_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_39) (mask := mask_g14_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_0.symm | inr hi => subst hi; exact hpT_g14_2_26.symm)
    (by intro i hi; unfold mask_g14_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_39_0.symm | inr hi => subst hi; exact hst_g14_2_39_26.symm)
    (by decide +kernel)

private theorem hst_g14_2_40_1 : statsWU 170 57 29 = (123975, 12241480, 4564310, 1427471930) := groupStats_170_57_29
private theorem hst_g14_2_40_39 : statsWU 263 98 52 = (537500, 83329375, 33987625, 15100549375) := groupStats_263_98_52
private def ivs_g14_2_40 : List AQInterval := [⟨39, 291, 2, 5206284, 6123798, 0, 0, 0⟩, ⟨1, 177, 1, 6123799, 6560000, 0, 0, 0⟩]
private def mask_g14_2_40 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (123975, 12241480, 4564310, 1427471930)
  | 39 => (537500, 83329375, 33987625, 15100549375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_40 : checkProfileCanon true 40 14 2 ivs_g14_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_40) (mask := mask_g14_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_1.symm | inr hi => subst hi; exact hpT_g14_2_39.symm)
    (by intro i hi; unfold mask_g14_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_40_1.symm | inr hi => subst hi; exact hst_g14_2_40_39.symm)
    (by decide +kernel)

private theorem hst_g14_2_41_1 : statsWU 169 57 29 = (123105, 12093580, 4531395, 1402328930) := groupStats_169_57_29
private theorem hst_g14_2_41_39 : statsWU 262 98 52 = (535000, 82671875, 33824700, 14927626875) := groupStats_262_98_52
private def ivs_g14_2_41 : List AQInterval := [⟨39, 291, 2, 5337355, 6062106, 0, 0, 0⟩, ⟨1, 178, 1, 6062107, 6560000, 2476656354, 2419321614, 0⟩]
private def mask_g14_2_41 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (123105, 12093580, 4531395, 1402328930)
  | 39 => (535000, 82671875, 33824700, 14927626875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_41 : checkProfileCanon true 41 14 2 ivs_g14_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_41) (mask := mask_g14_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_1.symm | inr hi => subst hi; exact hpT_g14_2_39.symm)
    (by intro i hi; unfold mask_g14_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_41_1.symm | inr hi => subst hi; exact hst_g14_2_41_39.symm)
    (by decide +kernel)

private theorem hst_g14_2_42_1 : statsWU 168 57 29 = (122235, 11946550, 4498480, 1377480860) := groupStats_168_57_29
private theorem hst_g14_2_42_39 : statsWU 261 98 52 = (532500, 82016875, 33661775, 14756016875) := groupStats_261_98_52
private def ivs_g14_2_42 : List AQInterval := [⟨39, 290, 2, 5468426, 5977942, 0, 0, 0⟩, ⟨1, 179, 1, 5977943, 6560000, 3871855051, 3813829928, 0⟩]
private def mask_g14_2_42 (i : Nat) : Bool := (i == 1) || ((i == 39))
private def pSt_g14_2_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (122235, 11946550, 4498480, 1377480860)
  | 39 => (532500, 82016875, 33661775, 14756016875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_42 : checkProfileCanon true 42 14 2 ivs_g14_2_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_42) (mask := mask_g14_2_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_1.symm | inr hi => subst hi; exact hpT_g14_2_39.symm)
    (by intro i hi; unfold mask_g14_2_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_42_1.symm | inr hi => subst hi; exact hst_g14_2_42_39.symm)
    (by decide +kernel)

private theorem hst_g14_2_43_1 : statsWU 167 57 29 = (121365, 11800390, 4465565, 1352925980) := groupStats_167_57_29
private theorem hst_g14_2_43_40 : statsWU 260 104 55 = (587081, 90927330, 39293670, 16356475538) := groupStats_260_104_55
private def ivs_g14_2_43 : List AQInterval := [⟨40, 294, 2, 5599497, 6349026, 0, 0, 0⟩, ⟨1, 179, 1, 6349027, 6560000, 0, 0, 0⟩]
private def mask_g14_2_43 (i : Nat) : Bool := (i == 1) || ((i == 40))
private def pSt_g14_2_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (121365, 11800390, 4465565, 1352925980)
  | 40 => (587081, 90927330, 39293670, 16356475538)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_43 : checkProfileCanon true 43 14 2 ivs_g14_2_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_43) (mask := mask_g14_2_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g14_2_1.symm | inr hi => subst hi; exact hpT_g14_2_40.symm)
    (by intro i hi; unfold mask_g14_2_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g14_2_43_1.symm | inr hi => subst hi; exact hst_g14_2_43_40.symm)
    (by decide +kernel)

private theorem hst_g14_2_44_26 : statsWU 333 98 52 = (712500, 135566875, 45392375, 30764886875) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 98 52 = (122500, 8421875, 6942075, 626801875)) (by decide +kernel : tailPlate 98 52 = (2500, 162925)) (by decide +kernel)
private def ivs_g14_2_44 : List AQInterval := [⟨26, 329, 2, 5730568, 6560000, 79272146835, 78727264335, 0⟩]
private def mask_g14_2_44 (i : Nat) : Bool := (i == 26)
private def pSt_g14_2_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 26 => (712500, 135566875, 45392375, 30764886875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_44 : checkProfileCanon true 44 14 2 ivs_g14_2_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_44) (mask := mask_g14_2_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_44 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g14_2_26.symm)
    (by intro i hi; unfold mask_g14_2_44 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g14_2_44_26.symm)
    (by decide +kernel)

private theorem hst_g14_2_45_17 : statsWU 172 54 29 = (114464, 11338012, 3999996, 1333827628) := groupStats_172_54_29
private def ivs_g14_2_45 : List AQInterval := [⟨17, 190, 1, 5861639, 6560000, 11686249270, 11624959616, 0⟩]
private def mask_g14_2_45 (i : Nat) : Bool := (i == 17)
private def pSt_g14_2_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (114464, 11338012, 3999996, 1333827628)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_45 : checkProfileCanon true 45 14 2 ivs_g14_2_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_45) (mask := mask_g14_2_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_17.symm)
    (by intro i hi; unfold mask_g14_2_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_45_17.symm)
    (by decide +kernel)

private theorem hst_g14_2_46_1 : statsWU 164 57 29 = (118755, 11367130, 4366820, 1281003080) := groupStats_164_57_29
private def ivs_g14_2_46 : List AQInterval := [⟨1, 187, 1, 5992710, 6560000, 14393444753, 14330025988, 0⟩]
private def mask_g14_2_46 (i : Nat) : Bool := (i == 1)
private def pSt_g14_2_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (118755, 11367130, 4366820, 1281003080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g14_2_46 : checkProfileCanon true 46 14 2 ivs_g14_2_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g14_2) (ySt := yStLit) (pSt := pSt_g14_2_46) (mask := mask_g14_2_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g14_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g14_2_1.symm)
    (by intro i hi; unfold mask_g14_2_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g14_2_46_1.symm)
    (by decide +kernel)

theorem groupHi_14_2_ok (d : Nat) (hd1 : 12 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 14 2 ivs = true := by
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
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g14_2_12, hpr_g14_2_12⟩
  | 13 => exact ⟨ivs_g14_2_13, hpr_g14_2_13⟩
  | 14 => exact ⟨ivs_g14_2_14, hpr_g14_2_14⟩
  | 15 => exact ⟨ivs_g14_2_15, hpr_g14_2_15⟩
  | 16 => exact ⟨ivs_g14_2_16, hpr_g14_2_16⟩
  | 17 => exact ⟨ivs_g14_2_17, hpr_g14_2_17⟩
  | 18 => exact ⟨ivs_g14_2_18, hpr_g14_2_18⟩
  | 19 => exact ⟨ivs_g14_2_19, hpr_g14_2_19⟩
  | 20 => exact ⟨ivs_g14_2_20, hpr_g14_2_20⟩
  | 21 => exact ⟨ivs_g14_2_21, hpr_g14_2_21⟩
  | 22 => exact ⟨ivs_g14_2_22, hpr_g14_2_22⟩
  | 23 => exact ⟨ivs_g14_2_23, hpr_g14_2_23⟩
  | 24 => exact ⟨ivs_g14_2_24, hpr_g14_2_24⟩
  | 25 => exact ⟨ivs_g14_2_25, hpr_g14_2_25⟩
  | 26 => exact ⟨ivs_g14_2_26, hpr_g14_2_26⟩
  | 27 => exact ⟨ivs_g14_2_27, hpr_g14_2_27⟩
  | 28 => exact ⟨ivs_g14_2_28, hpr_g14_2_28⟩
  | 29 => exact ⟨ivs_g14_2_29, hpr_g14_2_29⟩
  | 30 => exact ⟨ivs_g14_2_30, hpr_g14_2_30⟩
  | 31 => exact ⟨ivs_g14_2_31, hpr_g14_2_31⟩
  | 32 => exact ⟨ivs_g14_2_32, hpr_g14_2_32⟩
  | 33 => exact ⟨ivs_g14_2_33, hpr_g14_2_33⟩
  | 34 => exact ⟨ivs_g14_2_34, hpr_g14_2_34⟩
  | 35 => exact ⟨ivs_g14_2_35, hpr_g14_2_35⟩
  | 36 => exact ⟨ivs_g14_2_36, hpr_g14_2_36⟩
  | 37 => exact ⟨ivs_g14_2_37, hpr_g14_2_37⟩
  | 38 => exact ⟨ivs_g14_2_38, hpr_g14_2_38⟩
  | 39 => exact ⟨ivs_g14_2_39, hpr_g14_2_39⟩
  | 40 => exact ⟨ivs_g14_2_40, hpr_g14_2_40⟩
  | 41 => exact ⟨ivs_g14_2_41, hpr_g14_2_41⟩
  | 42 => exact ⟨ivs_g14_2_42, hpr_g14_2_42⟩
  | 43 => exact ⟨ivs_g14_2_43, hpr_g14_2_43⟩
  | 44 => exact ⟨ivs_g14_2_44, hpr_g14_2_44⟩
  | 45 => exact ⟨ivs_g14_2_45, hpr_g14_2_45⟩
  | 46 => exact ⟨ivs_g14_2_46, hpr_g14_2_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
