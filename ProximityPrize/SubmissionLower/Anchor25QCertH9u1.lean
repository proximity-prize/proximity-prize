import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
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

private abbrev pB_g9_1_0 := baseRank_62_31
private abbrev pT_g9_1_0 := tailRank_62_31
private theorem hpT_g9_1_0 : buildWUTables 62 31 = (pB_g9_1_0, pT_g9_1_0) := rank_eq_62_31
private abbrev pB_g9_1_5 := baseRank_79_42
private abbrev pT_g9_1_5 := tailRank_79_42
private theorem hpT_g9_1_5 : buildWUTables 79 42 = (pB_g9_1_5, pT_g9_1_5) := rank_eq_79_42
private abbrev pB_g9_1_13 := baseRank_71_35
private abbrev pT_g9_1_13 := tailRank_71_35
private theorem hpT_g9_1_13 : buildWUTables 71 35 = (pB_g9_1_13, pT_g9_1_13) := rank_eq_71_35
private abbrev pB_g9_1_14 := baseRank_70_35
private abbrev pT_g9_1_14 := tailRank_70_35
private theorem hpT_g9_1_14 : buildWUTables 70 35 = (pB_g9_1_14, pT_g9_1_14) := rank_eq_70_35
private abbrev pB_g9_1_20 := baseRank_74_37
private abbrev pT_g9_1_20 := tailRank_74_37
private theorem hpT_g9_1_20 : buildWUTables 74 37 = (pB_g9_1_20, pT_g9_1_20) := rank_eq_74_37
private abbrev pB_g9_1_36 := baseRank_91_46
private abbrev pT_g9_1_36 := tailRank_91_46
private theorem hpT_g9_1_36 : buildWUTables 91 46 = (pB_g9_1_36, pT_g9_1_36) := rank_eq_91_46
private abbrev pB_g9_1_51 := baseRank_84_42
private abbrev pT_g9_1_51 := tailRank_84_42
private theorem hpT_g9_1_51 : buildWUTables 84 42 = (pB_g9_1_51, pT_g9_1_51) := rank_eq_84_42
private abbrev pB_g9_1_58 := baseRank_82_41
private abbrev pT_g9_1_58 := tailRank_82_41
private theorem hpT_g9_1_58 : buildWUTables 82 41 = (pB_g9_1_58, pT_g9_1_58) := rank_eq_82_41
private def pTbl_g9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_1_0, pT_g9_1_0)
  | 5 => (pB_g9_1_5, pT_g9_1_5)
  | 13 => (pB_g9_1_13, pT_g9_1_13)
  | 14 => (pB_g9_1_14, pT_g9_1_14)
  | 20 => (pB_g9_1_20, pT_g9_1_20)
  | 36 => (pB_g9_1_36, pT_g9_1_36)
  | 51 => (pB_g9_1_51, pT_g9_1_51)
  | 58 => (pB_g9_1_58, pT_g9_1_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_1_8_51 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) := groupStats_292_84_42
private def ivs_g9_1_8 : List AQInterval := [⟨51, 253, 4, 1027985, 2297829, 58268093636, 56566911540, 0⟩, ⟨51, 235, 2, 2297830, 4387847, 275403788733, 274462946284, 0⟩, ⟨51, 246, 2, 4387848, 6950000, 0, 0, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (464099, 77219787, 25344501, 15356142843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon true 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_51 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) := groupStats_291_84_42
private def ivs_g9_1_9 : List AQInterval := [⟨51, 257, 4, 1159056, 2463691, 37903254551, 36306745745, 0⟩, ⟨51, 237, 2, 2463692, 4663755, 245429011690, 244743052596, 0⟩, ⟨51, 249, 2, 4663756, 6950000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (462250, 76679879, 25241258, 15198489707)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon true 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_51 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) := groupStats_290_84_42
private def ivs_g9_1_10 : List AQInterval := [⟨51, 261, 4, 1290127, 2600183, 21771582741, 20445467711, 0⟩, ⟨51, 239, 2, 2600184, 4787229, 242086235973, 241275647716, 0⟩, ⟨51, 250, 2, 4787230, 6950000, 0, 0, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (460401, 76141820, 25138015, 15041914538)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon true 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_10_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_51 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) := groupStats_289_84_42
private def ivs_g9_1_11 : List AQInterval := [⟨51, 264, 4, 1421198, 2719780, 1984010345, 859992061, 0⟩, ⟨51, 240, 2, 2719781, 4820754, 236908262782, 236104603634, 0⟩, ⟨51, 250, 2, 4820755, 6950000, 0, 0, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon true 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_11_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_14 : statsWU 262 70 35 = (295488, 43740108, 13461840, 7786554300) := groupStats_262_70_35
private def ivs_g9_1_12 : List AQInterval := [⟨14, 230, 3, 1552269, 3510527, 53815638737, 52855200959, 0⟩, ⟨14, 225, 2, 3510528, 6950000, 0, 0, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 14)
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (295488, 43740108, 13461840, 7786554300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon true 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_12_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_14 : statsWU 261 70 35 = (294192, 43400556, 13401570, 7697591676) := groupStats_261_70_35
private def ivs_g9_1_13 : List AQInterval := [⟨14, 234, 3, 1683340, 3740289, 41102730989, 40315575500, 0⟩, ⟨14, 225, 2, 3740290, 6950000, 0, 0, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 14)
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (294192, 43400556, 13401570, 7697591676)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon true 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_13_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_14 : statsWU 260 70 35 = (292896, 43062300, 13341300, 7609306860) := groupStats_260_70_35
private def ivs_g9_1_14 : List AQInterval := [⟨14, 237, 3, 1814411, 3907827, 29247979975, 28494346815, 0⟩, ⟨14, 226, 2, 3907828, 6950000, 0, 0, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 14)
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (292896, 43062300, 13341300, 7609306860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon true 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_14_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_14 : statsWU 259 70 35 = (291600, 42725340, 13281030, 7521697260) := groupStats_259_70_35
private def ivs_g9_1_15 : List AQInterval := [⟨14, 239, 3, 1945482, 4041506, 16097364028, 15451805046, 0⟩, ⟨14, 227, 2, 4041507, 6950000, 0, 0, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 14)
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (291600, 42725340, 13281030, 7521697260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon true 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_15_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_14 : statsWU 258 70 35 = (290304, 42389676, 13220760, 7434760284) := groupStats_258_70_35
private def ivs_g9_1_16 : List AQInterval := [⟨14, 241, 3, 2076553, 4155339, 4474372084, 3860821396, 0⟩, ⟨14, 228, 2, 4155340, 6950000, 0, 0, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 14)
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (290304, 42389676, 13220760, 7434760284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon true 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_14 : statsWU 257 70 35 = (289008, 42055308, 13160490, 7348493340) := groupStats_257_70_35
private def ivs_g9_1_17 : List AQInterval := [⟨14, 245, 3, 2207624, 4212934, 3203115604, 2647604093, 0⟩, ⟨14, 229, 2, 4212935, 6950000, 0, 0, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 14)
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (289008, 42055308, 13160490, 7348493340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon true 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_17_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_14 : statsWU 256 70 35 = (287712, 41722236, 13100220, 7262893836) := groupStats_256_70_35
private def ivs_g9_1_18 : List AQInterval := [⟨14, 248, 3, 2338695, 4139361, 433451289, 0, 0⟩, ⟨14, 229, 2, 4139362, 6950000, 0, 0, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 14)
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (287712, 41722236, 13100220, 7262893836)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon true 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_14.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_18_14.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_5 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_42
private def ivs_g9_1_19 : List AQInterval := [⟨5, 254, 3, 2469766, 3789903, 38045701264, 37118357873, 0⟩, ⟨5, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨5, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 5)
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon true 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_5.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_19_5.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_5 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_42
private def ivs_g9_1_20 : List AQInterval := [⟨5, 257, 3, 2600837, 3964107, 22367421649, 21482370197, 0⟩, ⟨5, 248, 2, 3964108, 6584266, 67594315481, 67019349449, 0⟩, ⟨5, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 5)
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon true 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_5.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_20_5.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_5 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_42
private def ivs_g9_1_21 : List AQInterval := [⟨5, 259, 3, 2731908, 4103007, 5354991910, 4628573843, 0⟩, ⟨5, 250, 2, 4103008, 6764991, 56066138187, 55498177455, 0⟩, ⟨5, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 5)
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon true 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_5.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_21_5.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_5 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_42
private def ivs_g9_1_22 : List AQInterval := [⟨5, 262, 3, 2862979, 4143038, 0, 0, 0⟩, ⟨5, 250, 2, 4143039, 6738654, 53681996409, 53109937442, 0⟩, ⟨5, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 5)
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon true 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_5.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_22_5.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_5 : statsWU 261 79 42 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_42
private theorem hst_g9_1_23_36 : statsWU 282 91 46 = (513475, 83692101, 30286377, 16146859165) := groupStats_282_91_46
private def ivs_g9_1_23 : List AQInterval := [⟨5, 260, 3, 2994050, 3423568, 0, 0, 0⟩, ⟨36, 281, 3, 3423569, 4851009, 25105713481, 23747805717, 0⟩, ⟨5, 250, 2, 4851010, 6950000, 0, 0, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364900, 54602160, 18709120, 9725535380)
  | 36 => (513475, 83692101, 30286377, 16146859165)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon true 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_23_5.symm | inr hi => subst hi; exact hst_g9_1_23_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_51 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g9_1_24 : List AQInterval := [⟨51, 275, 3, 3125121, 4309872, 39892725572, 38029417582, 0⟩, ⟨51, 260, 2, 4309873, 6550253, 95562760753, 94829950910, 0⟩, ⟨51, 270, 2, 6550254, 6950000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon true 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_51 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private def ivs_g9_1_25 : List AQInterval := [⟨51, 278, 3, 3256192, 4507492, 19631223611, 18430106295, 0⟩, ⟨51, 264, 2, 4507493, 6912686, 81291134812, 80582269808, 0⟩, ⟨51, 274, 2, 6912687, 6950000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon true 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_51 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private def ivs_g9_1_26 : List AQInterval := [⟨51, 281, 3, 3387263, 4650619, 5441537193, 4578606026, 0⟩, ⟨51, 262, 2, 4650620, 6950000, 21674147469, 21144513065, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon true 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_26_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_51 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) := groupStats_273_84_42
private def ivs_g9_1_27 : List AQInterval := [⟨51, 285, 3, 3518334, 4692911, 2540790424, 1684839898, 0⟩, ⟨51, 263, 2, 4692912, 6950000, 29616579292, 29080566597, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 51)
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (428968, 67277714, 23382884, 12541482254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon true 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_51.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_27_51.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_36 : statsWU 277 91 46 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_46
private def ivs_g9_1_28 : List AQInterval := [⟨36, 290, 3, 3649405, 5033843, 15693346328, 14540763548, 0⟩, ⟨36, 265, 2, 5033844, 6950000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 36)
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (502665, 80665301, 29632372, 15299333545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon true 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_28_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_29_36 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_46
private def ivs_g9_1_29 : List AQInterval := [⟨36, 293, 3, 3780476, 5167699, 0, 0, 0⟩, ⟨36, 265, 2, 5167700, 6950000, 0, 0, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 36)
private def pSt_g9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_29 : checkProfileCanon true 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_29_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_30_36 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_46
private def ivs_g9_1_30 : List AQInterval := [⟨36, 297, 3, 3911547, 5197140, 0, 0, 0⟩, ⟨36, 266, 2, 5197141, 6950000, 0, 0, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 36)
private def pSt_g9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_30 : checkProfileCanon true 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_30_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_31_5 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_42
private theorem hst_g9_1_31_36 : statsWU 274 91 46 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_46
private def ivs_g9_1_31 : List AQInterval := [⟨36, 293, 3, 4042618, 4590470, 0, 0, 0⟩, ⟨5, 253, 2, 4590471, 6576623, 50704148521, 50062618287, 0⟩, ⟨5, 259, 2, 6576624, 6950000, 0, 0, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 36 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_31 : checkProfileCanon true 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_31_5.symm | inr hi => subst hi; exact hst_g9_1_31_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_32_5 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_42
private theorem hst_g9_1_32_13 : statsWU 185 71 35 = (200466, 21953580, 9159720, 2804698050) := groupStats_185_71_35
private theorem hst_g9_1_32_36 : statsWU 273 91 46 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_46
private def ivs_g9_1_32 : List AQInterval := [⟨36, 296, 3, 4173689, 4360303, 0, 0, 0⟩, ⟨13, 210, 2, 4360304, 6925999, 0, 0, 0⟩, ⟨5, 263, 2, 6926000, 6950000, 0, 0, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 13 => (200466, 21953580, 9159720, 2804698050)
  | 36 => (494017, 78282777, 29109168, 14642937373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_32 : checkProfileCanon true 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_13.symm | inr hi => subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_32_13.symm | inr hi => subst hi; exact hst_g9_1_32_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_33_5 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_42
private theorem hst_g9_1_33_13 : statsWU 184 71 35 = (199134, 21707160, 9096894, 2759110350) := groupStats_184_71_35
private def ivs_g9_1_33 : List AQInterval := [⟨13, 211, 2, 4304760, 6830873, 93776828, 0, 0⟩, ⟨5, 262, 2, 6830874, 6950000, 0, 0, 0⟩]
private def mask_g9_1_33 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g9_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 13 => (199134, 21707160, 9096894, 2759110350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_33 : checkProfileCanon true 33 9 1 ivs_g9_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_33) (mask := mask_g9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_33_5.symm | inr hi => subst hi; exact hst_g9_1_33_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_34_5 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_42
private theorem hst_g9_1_34_13 : statsWU 183 71 35 = (197802, 21462072, 9034068, 2714014158) := groupStats_183_71_35
private def ivs_g9_1_34 : List AQInterval := [⟨13, 214, 2, 4435831, 6720532, 0, 0, 0⟩, ⟨5, 261, 2, 6720533, 6950000, 0, 0, 0⟩]
private def mask_g9_1_34 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g9_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346860, 49983920, 17762020, 8543085540)
  | 13 => (197802, 21462072, 9034068, 2714014158)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_34 : checkProfileCanon true 34 9 1 ivs_g9_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_34) (mask := mask_g9_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_34_5.symm | inr hi => subst hi; exact hst_g9_1_34_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_35_20 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) := groupStats_188_74_37
private def ivs_g9_1_35 : List AQInterval := [⟨20, 217, 2, 4566902, 6950000, 0, 0, 0⟩]
private def mask_g9_1_35 (i : Nat) : Bool := (i == 20)
private def pSt_g9_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (219488, 24518759, 10445174, 3187788479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_35 : checkProfileCanon true 35 9 1 ivs_g9_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_35) (mask := mask_g9_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_20.symm)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_35_20.symm)
    (by decide +kernel)

private theorem hst_g9_1_36_5 : statsWU 248 79 42 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_42
private theorem hst_g9_1_36_20 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) := groupStats_187_74_37
private def ivs_g9_1_36 : List AQInterval := [⟨20, 220, 2, 4697973, 6768931, 0, 0, 0⟩, ⟨5, 261, 2, 6768932, 6950000, 0, 0, 0⟩]
private def mask_g9_1_36 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (218044, 24247287, 10374171, 3136751743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_36 : checkProfileCanon true 36 9 1 ivs_g9_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_36) (mask := mask_g9_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_20.symm)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_36_5.symm | inr hi => subst hi; exact hst_g9_1_36_20.symm)
    (by decide +kernel)

private theorem hst_g9_1_37_5 : statsWU 247 79 42 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_42
private theorem hst_g9_1_37_20 : statsWU 186 74 37 = (216600, 23977259, 10303168, 3086256507) := groupStats_186_74_37
private def ivs_g9_1_37 : List AQInterval := [⟨20, 220, 2, 4829044, 5173927, 0, 0, 0⟩, ⟨5, 258, 2, 5173928, 6950000, 0, 0, 0⟩]
private def mask_g9_1_37 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 20 => (216600, 23977259, 10303168, 3086256507)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_37 : checkProfileCanon true 37 9 1 ivs_g9_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_37) (mask := mask_g9_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_20.symm)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_37_5.symm | inr hi => subst hi; exact hst_g9_1_37_20.symm)
    (by decide +kernel)

private theorem hst_g9_1_38_5 : statsWU 246 79 42 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_42
private theorem hst_g9_1_38_20 : statsWU 185 74 37 = (215156, 23708675, 10232165, 3036299883) := groupStats_185_74_37
private theorem hst_g9_1_38_58 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) := groupStats_236_82_41
private def ivs_g9_1_38 : List AQInterval := [⟨20, 222, 2, 4960115, 5062340, 0, 0, 0⟩, ⟨58, 256, 2, 5062341, 6366605, 44189668099, 43078343448, 0⟩, ⟨5, 259, 2, 6366606, 6950000, 0, 0, 0⟩]
private def mask_g9_1_38 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 20 => (215156, 23708675, 10232165, 3036299883)
  | 58 => (345744, 47626383, 18326098, 7717968783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_38 : checkProfileCanon true 38 9 1 ivs_g9_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_38) (mask := mask_g9_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_20.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_38_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_38_20.symm | inr hi => subst hi; exact hst_g9_1_38_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_39_5 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_42
private theorem hst_g9_1_39_58 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) := groupStats_235_82_41
private def ivs_g9_1_39 : List AQInterval := [⟨58, 257, 2, 5091186, 6365961, 47826510686, 46521595993, 0⟩, ⟨5, 260, 2, 6365962, 6950000, 0, 0, 0⟩]
private def mask_g9_1_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (343980, 47210079, 18229953, 7619721039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_39 : checkProfileCanon true 39 9 1 ivs_g9_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_39) (mask := mask_g9_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_39_5.symm | inr hi => subst hi; exact hst_g9_1_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_40_5 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_42
private theorem hst_g9_1_40_58 : statsWU 234 82 41 = (342216, 46795539, 18133808, 7522304139) := groupStats_234_82_41
private def ivs_g9_1_40 : List AQInterval := [⟨58, 261, 2, 5222257, 6673521, 38844579732, 37790601434, 0⟩, ⟨5, 261, 2, 6673522, 6950000, 0, 0, 0⟩]
private def mask_g9_1_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337020, 47548520, 17245420, 7940295340)
  | 58 => (342216, 46795539, 18133808, 7522304139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_40 : checkProfileCanon true 40 9 1 ivs_g9_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_40) (mask := mask_g9_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_40_5.symm | inr hi => subst hi; exact hst_g9_1_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_41_5 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_42
private theorem hst_g9_1_41_58 : statsWU 233 82 41 = (340452, 46382763, 18037663, 7425714555) := groupStats_233_82_41
private def ivs_g9_1_41 : List AQInterval := [⟨58, 264, 2, 5353328, 6899537, 29312821900, 28530861311, 0⟩, ⟨5, 263, 2, 6899538, 6950000, 0, 0, 0⟩]
private def mask_g9_1_41 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | 58 => (340452, 46382763, 18037663, 7425714555)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_41 : checkProfileCanon true 41 9 1 ivs_g9_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_41) (mask := mask_g9_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_5.symm | inr hi => subst hi; exact hpT_g9_1_58.symm)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_41_5.symm | inr hi => subst hi; exact hst_g9_1_41_58.symm)
    (by decide +kernel)

private theorem hst_g9_1_42_5 : statsWU 242 79 42 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_42
private def ivs_g9_1_42 : List AQInterval := [⟨5, 263, 2, 5484399, 6950000, 8371238900, 7924101262, 0⟩]
private def mask_g9_1_42 (i : Nat) : Bool := (i == 5)
private def pSt_g9_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_42 : checkProfileCanon true 42 9 1 ivs_g9_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_42) (mask := mask_g9_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_5.symm)
    (by intro i hi; unfold mask_g9_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_42_5.symm)
    (by decide +kernel)

private theorem hst_g9_1_43_5 : statsWU 241 79 42 = (332100, 46352960, 16987120, 7649770980) := groupStats_241_79_42
private def ivs_g9_1_43 : List AQInterval := [⟨5, 263, 2, 5615470, 6950000, 0, 0, 0⟩]
private def mask_g9_1_43 (i : Nat) : Bool := (i == 5)
private def pSt_g9_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332100, 46352960, 16987120, 7649770980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_43 : checkProfileCanon true 43 9 1 ivs_g9_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_43) (mask := mask_g9_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_5.symm)
    (by intro i hi; unfold mask_g9_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_43_5.symm)
    (by decide +kernel)

private theorem hst_g9_1_44_36 : statsWU 261 91 46 = (468073, 71342757, 27539556, 12786172857) := groupStats_261_91_46
private def ivs_g9_1_44 : List AQInterval := [⟨36, 276, 2, 5746541, 6950000, 64741768199, 63626228038, 0⟩]
private def mask_g9_1_44 (i : Nat) : Bool := (i == 36)
private def pSt_g9_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (468073, 71342757, 27539556, 12786172857)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_44 : checkProfileCanon true 44 9 1 ivs_g9_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_44) (mask := mask_g9_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_36.symm)
    (by intro i hi; unfold mask_g9_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_44_36.symm)
    (by decide +kernel)

private theorem hst_g9_1_45_0 : statsWU 146 62 31 = (118784, 10425088, 4715968, 1058207488) := groupStats_146_62_31
private def ivs_g9_1_45 : List AQInterval := [⟨0, 165, 1, 5877612, 6950000, 24301315830, 24187238597, 0⟩]
private def mask_g9_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (118784, 10425088, 4715968, 1058207488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_45 : checkProfileCanon true 45 9 1 ivs_g9_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_45) (mask := mask_g9_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_46_0 : statsWU 145 62 31 = (117760, 10275584, 4673808, 1036379904) := groupStats_145_62_31
private def ivs_g9_1_46 : List AQInterval := [⟨0, 163, 1, 6008683, 6950000, 18622023397, 18551700790, 0⟩]
private def mask_g9_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (117760, 10275584, 4673808, 1036379904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_46 : checkProfileCanon true 46 9 1 ivs_g9_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_46) (mask := mask_g9_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_46_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_47_0 : statsWU 144 62 31 = (116736, 10127104, 4631648, 1014850304) := groupStats_144_62_31
private def ivs_g9_1_47 : List AQInterval := [⟨0, 163, 1, 6139754, 6950000, 6315521013, 6270203425, 0⟩]
private def mask_g9_1_47 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (116736, 10127104, 4631648, 1014850304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_47 : checkProfileCanon true 47 9 1 ivs_g9_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_47) (mask := mask_g9_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_47_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_48_0 : statsWU 143 62 31 = (115712, 9979648, 4589488, 993616640) := groupStats_143_62_31
private def ivs_g9_1_48 : List AQInterval := [⟨0, 162, 1, 6270825, 6950000, 3434039838, 3447688406, 0⟩]
private def mask_g9_1_48 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (115712, 9979648, 4589488, 993616640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_48 : checkProfileCanon true 48 9 1 ivs_g9_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_48) (mask := mask_g9_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_48_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_49_0 : statsWU 142 62 31 = (114688, 9833216, 4547328, 972676864) := groupStats_142_62_31
private def ivs_g9_1_49 : List AQInterval := [⟨0, 162, 1, 6401896, 6950000, 0, 0, 0⟩]
private def mask_g9_1_49 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114688, 9833216, 4547328, 972676864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_49 : checkProfileCanon true 49 9 1 ivs_g9_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_49) (mask := mask_g9_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_49_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_50_0 : statsWU 141 62 31 = (113664, 9687808, 4505168, 952028928) := groupStats_141_62_31
private def ivs_g9_1_50 : List AQInterval := [⟨0, 162, 1, 6532967, 6950000, 0, 0, 0⟩]
private def mask_g9_1_50 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113664, 9687808, 4505168, 952028928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_50 : checkProfileCanon true 50 9 1 ivs_g9_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_50) (mask := mask_g9_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_50_0.symm)
    (by decide +kernel)

theorem groupHi_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g9_1_8, hpr_g9_1_8⟩
  | 9 => exact ⟨ivs_g9_1_9, hpr_g9_1_9⟩
  | 10 => exact ⟨ivs_g9_1_10, hpr_g9_1_10⟩
  | 11 => exact ⟨ivs_g9_1_11, hpr_g9_1_11⟩
  | 12 => exact ⟨ivs_g9_1_12, hpr_g9_1_12⟩
  | 13 => exact ⟨ivs_g9_1_13, hpr_g9_1_13⟩
  | 14 => exact ⟨ivs_g9_1_14, hpr_g9_1_14⟩
  | 15 => exact ⟨ivs_g9_1_15, hpr_g9_1_15⟩
  | 16 => exact ⟨ivs_g9_1_16, hpr_g9_1_16⟩
  | 17 => exact ⟨ivs_g9_1_17, hpr_g9_1_17⟩
  | 18 => exact ⟨ivs_g9_1_18, hpr_g9_1_18⟩
  | 19 => exact ⟨ivs_g9_1_19, hpr_g9_1_19⟩
  | 20 => exact ⟨ivs_g9_1_20, hpr_g9_1_20⟩
  | 21 => exact ⟨ivs_g9_1_21, hpr_g9_1_21⟩
  | 22 => exact ⟨ivs_g9_1_22, hpr_g9_1_22⟩
  | 23 => exact ⟨ivs_g9_1_23, hpr_g9_1_23⟩
  | 24 => exact ⟨ivs_g9_1_24, hpr_g9_1_24⟩
  | 25 => exact ⟨ivs_g9_1_25, hpr_g9_1_25⟩
  | 26 => exact ⟨ivs_g9_1_26, hpr_g9_1_26⟩
  | 27 => exact ⟨ivs_g9_1_27, hpr_g9_1_27⟩
  | 28 => exact ⟨ivs_g9_1_28, hpr_g9_1_28⟩
  | 29 => exact ⟨ivs_g9_1_29, hpr_g9_1_29⟩
  | 30 => exact ⟨ivs_g9_1_30, hpr_g9_1_30⟩
  | 31 => exact ⟨ivs_g9_1_31, hpr_g9_1_31⟩
  | 32 => exact ⟨ivs_g9_1_32, hpr_g9_1_32⟩
  | 33 => exact ⟨ivs_g9_1_33, hpr_g9_1_33⟩
  | 34 => exact ⟨ivs_g9_1_34, hpr_g9_1_34⟩
  | 35 => exact ⟨ivs_g9_1_35, hpr_g9_1_35⟩
  | 36 => exact ⟨ivs_g9_1_36, hpr_g9_1_36⟩
  | 37 => exact ⟨ivs_g9_1_37, hpr_g9_1_37⟩
  | 38 => exact ⟨ivs_g9_1_38, hpr_g9_1_38⟩
  | 39 => exact ⟨ivs_g9_1_39, hpr_g9_1_39⟩
  | 40 => exact ⟨ivs_g9_1_40, hpr_g9_1_40⟩
  | 41 => exact ⟨ivs_g9_1_41, hpr_g9_1_41⟩
  | 42 => exact ⟨ivs_g9_1_42, hpr_g9_1_42⟩
  | 43 => exact ⟨ivs_g9_1_43, hpr_g9_1_43⟩
  | 44 => exact ⟨ivs_g9_1_44, hpr_g9_1_44⟩
  | 45 => exact ⟨ivs_g9_1_45, hpr_g9_1_45⟩
  | 46 => exact ⟨ivs_g9_1_46, hpr_g9_1_46⟩
  | 47 => exact ⟨ivs_g9_1_47, hpr_g9_1_47⟩
  | 48 => exact ⟨ivs_g9_1_48, hpr_g9_1_48⟩
  | 49 => exact ⟨ivs_g9_1_49, hpr_g9_1_49⟩
  | 50 => exact ⟨ivs_g9_1_50, hpr_g9_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
