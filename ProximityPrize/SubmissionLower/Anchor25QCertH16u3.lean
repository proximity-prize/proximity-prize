import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g16_3_5 := baseRank_72_40
private abbrev pT_g16_3_5 := tailRank_72_40
private theorem hpT_g16_3_5 : buildWUTables 72 40 = (pB_g16_3_5, pT_g16_3_5) := rank_eq_72_40
private abbrev pB_g16_3_7 := baseRank_52_28
private abbrev pT_g16_3_7 := tailRank_52_28
private theorem hpT_g16_3_7 : buildWUTables 52 28 = (pB_g16_3_7, pT_g16_3_7) := rank_eq_52_28
private abbrev pB_g16_3_14 := baseRank_63_33
private abbrev pT_g16_3_14 := tailRank_63_33
private theorem hpT_g16_3_14 : buildWUTables 63 33 = (pB_g16_3_14, pT_g16_3_14) := rank_eq_63_33
private abbrev pB_g16_3_15 := baseRank_49_26
private abbrev pT_g16_3_15 := tailRank_49_26
private theorem hpT_g16_3_15 : buildWUTables 49 26 = (pB_g16_3_15, pT_g16_3_15) := rank_eq_49_26
private abbrev pB_g16_3_17 := baseRank_53_28
private abbrev pT_g16_3_17 := tailRank_53_28
private theorem hpT_g16_3_17 : buildWUTables 53 28 = (pB_g16_3_17, pT_g16_3_17) := rank_eq_53_28
private abbrev pB_g16_3_36 := baseRank_84_44
private abbrev pT_g16_3_36 := tailRank_84_44
private theorem hpT_g16_3_36 : buildWUTables 84 44 = (pB_g16_3_36, pT_g16_3_36) := rank_eq_84_44
private abbrev pB_g16_3_39 := baseRank_47_25
private abbrev pT_g16_3_39 := tailRank_47_25
private theorem hpT_g16_3_39 : buildWUTables 47 25 = (pB_g16_3_39, pT_g16_3_39) := rank_eq_47_25
private abbrev pB_g16_3_51 := baseRank_77_40
private abbrev pT_g16_3_51 := tailRank_77_40
private theorem hpT_g16_3_51 : buildWUTables 77 40 = (pB_g16_3_51, pT_g16_3_51) := rank_eq_77_40
private abbrev pB_g16_3_55 := baseRank_55_28
private abbrev pT_g16_3_55 := tailRank_55_28
private theorem hpT_g16_3_55 : buildWUTables 55 28 = (pB_g16_3_55, pT_g16_3_55) := rank_eq_55_28
private abbrev pB_g16_3_56 := baseRank_42_22
private abbrev pT_g16_3_56 := tailRank_42_22
private theorem hpT_g16_3_56 : buildWUTables 42 22 = (pB_g16_3_56, pT_g16_3_56) := rank_eq_42_22
private abbrev pB_g16_3_61 := baseRank_106_52
private abbrev pT_g16_3_61 := tailRank_106_52
private theorem hpT_g16_3_61 : buildWUTables 106 52 = (pB_g16_3_61, pT_g16_3_61) := rank_eq_106_52
private abbrev pB_g16_3_85 := baseRank_59_31
private abbrev pT_g16_3_85 := tailRank_59_31
private theorem hpT_g16_3_85 : buildWUTables 59 31 = (pB_g16_3_85, pT_g16_3_85) := rank_eq_59_31
private def pTbl_g16_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g16_3_5, pT_g16_3_5)
  | 7 => (pB_g16_3_7, pT_g16_3_7)
  | 14 => (pB_g16_3_14, pT_g16_3_14)
  | 15 => (pB_g16_3_15, pT_g16_3_15)
  | 17 => (pB_g16_3_17, pT_g16_3_17)
  | 36 => (pB_g16_3_36, pT_g16_3_36)
  | 39 => (pB_g16_3_39, pT_g16_3_39)
  | 51 => (pB_g16_3_51, pT_g16_3_51)
  | 55 => (pB_g16_3_55, pT_g16_3_55)
  | 56 => (pB_g16_3_56, pT_g16_3_56)
  | 61 => (pB_g16_3_61, pT_g16_3_61)
  | 85 => (pB_g16_3_85, pT_g16_3_85)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g16_3_13_51 : statsWU 287 77 40 = (389220, 63142820, 19509620, 12313135640) := groupStats_287_77_40
private def ivs_g16_3_13 : List AQInterval := [⟨51, 251, 2, 1659330, 4388284, 19380320221, 18775822808, 0⟩, ⟨51, 221, 1, 4388285, 6950000, 117802361141, 117631016066, 0⟩]
private def mask_g16_3_13 (i : Nat) : Bool := (i == 51)
private def pSt_g16_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389220, 63142820, 19509620, 12313135640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_13 : checkProfileCanon true 13 16 3 ivs_g16_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_13) (mask := mask_g16_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_51.symm)
    (by intro i hi; unfold mask_g16_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_13_51.symm)
    (by decide +kernel)

private theorem hst_g16_3_14_56 : statsWU 166 42 22 = (70664, 6587603, 1928388, 742480563) := groupStats_166_42_22
private def ivs_g16_3_14 : List AQInterval := [⟨56, 145, 1, 1790401, 3261839, 14857499046, 14671682355, 0⟩, ⟨56, 154, 1, 3261840, 5032904, 0, 0, 0⟩, ⟨56, 118, 0, 5032905, 6950000, 72339004965, 72361425056, 0⟩]
private def mask_g16_3_14 (i : Nat) : Bool := (i == 56)
private def pSt_g16_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70664, 6587603, 1928388, 742480563)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_14 : checkProfileCanon true 14 16 3 ivs_g16_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_14) (mask := mask_g16_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_56.symm)
    (by intro i hi; unfold mask_g16_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_14_56.symm)
    (by decide +kernel)

private theorem hst_g16_3_15_56 : statsWU 165 42 22 = (70180, 6507259, 1914913, 729143459) := groupStats_165_42_22
private def ivs_g16_3_15 : List AQInterval := [⟨56, 146, 1, 1921472, 3595328, 11123453616, 10979014471, 0⟩, ⟨56, 155, 1, 3595329, 5005586, 0, 0, 0⟩, ⟨56, 120, 0, 5005587, 6950000, 79126924817, 79136864052, 0⟩]
private def mask_g16_3_15 (i : Nat) : Bool := (i == 56)
private def pSt_g16_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70180, 6507259, 1914913, 729143459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_15 : checkProfileCanon true 15 16 3 ivs_g16_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_15) (mask := mask_g16_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_56.symm)
    (by intro i hi; unfold mask_g16_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_15_56.symm)
    (by decide +kernel)

private theorem hst_g16_3_16_56 : statsWU 164 42 22 = (69696, 6427399, 1901438, 715966559) := groupStats_164_42_22
private def ivs_g16_3_16 : List AQInterval := [⟨56, 147, 1, 2052543, 3800684, 8422450145, 8332845982, 0⟩, ⟨56, 156, 1, 3800685, 4945501, 0, 0, 0⟩, ⟨56, 126, 0, 4945502, 6950000, 86097650399, 86087523086, 0⟩]
private def mask_g16_3_16 (i : Nat) : Bool := (i == 56)
private def pSt_g16_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (69696, 6427399, 1901438, 715966559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_16 : checkProfileCanon true 16 16 3 ivs_g16_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_16) (mask := mask_g16_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_56.symm)
    (by intro i hi; unfold mask_g16_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_16_56.symm)
    (by decide +kernel)

private theorem hst_g16_3_17_51 : statsWU 283 77 40 = (382980, 61361300, 19190340, 11804503880) := groupStats_283_77_40
private def ivs_g16_3_17 : List AQInterval := [⟨51, 260, 2, 2183614, 4718542, 0, 0, 0⟩, ⟨51, 224, 1, 4718543, 6950000, 128112558100, 127898808584, 0⟩]
private def mask_g16_3_17 (i : Nat) : Bool := (i == 51)
private def pSt_g16_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382980, 61361300, 19190340, 11804503880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_17 : checkProfileCanon true 17 16 3 ivs_g16_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_17) (mask := mask_g16_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_51.symm)
    (by intro i hi; unfold mask_g16_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_17_51.symm)
    (by decide +kernel)

private theorem hst_g16_3_18_51 : statsWU 282 77 40 = (381420, 60919820, 19110520, 11679565040) := groupStats_282_77_40
private def ivs_g16_3_18 : List AQInterval := [⟨51, 262, 2, 2314685, 4635542, 0, 0, 0⟩, ⟨51, 225, 1, 4635543, 6950000, 157937025411, 157641808912, 0⟩]
private def mask_g16_3_18 (i : Nat) : Bool := (i == 51)
private def pSt_g16_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381420, 60919820, 19110520, 11679565040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_18 : checkProfileCanon true 18 16 3 ivs_g16_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_18) (mask := mask_g16_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_51.symm)
    (by intro i hi; unfold mask_g16_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_18_51.symm)
    (by decide +kernel)

private theorem hst_g16_3_19_51 : statsWU 281 77 40 = (379860, 60479900, 19030700, 11555507600) := groupStats_281_77_40
private def ivs_g16_3_19 : List AQInterval := [⟨51, 260, 2, 2445756, 4478373, 0, 0, 0⟩, ⟨51, 230, 1, 4478374, 6950000, 188453434535, 187921283447, 0⟩]
private def mask_g16_3_19 (i : Nat) : Bool := (i == 51)
private def pSt_g16_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (379860, 60479900, 19030700, 11555507600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_19 : checkProfileCanon true 19 16 3 ivs_g16_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_19) (mask := mask_g16_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_51.symm)
    (by intro i hi; unfold mask_g16_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_19_51.symm)
    (by decide +kernel)

private theorem hst_g16_3_20_36 : statsWU 285 84 44 = (451156, 73479260, 24621800, 14275078768) := groupStats_285_84_44
private def ivs_g16_3_20 : List AQInterval := [⟨36, 262, 2, 2576827, 4886522, 30505306354, 29781415080, 0⟩, ⟨36, 232, 1, 4886523, 6950000, 205356625264, 204949869538, 0⟩]
private def mask_g16_3_20 (i : Nat) : Bool := (i == 36)
private def pSt_g16_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451156, 73479260, 24621800, 14275078768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_20 : checkProfileCanon true 20 16 3 ivs_g16_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_20) (mask := mask_g16_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_36.symm)
    (by intro i hi; unfold mask_g16_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_20_36.symm)
    (by decide +kernel)

private theorem hst_g16_3_21_36 : statsWU 284 84 44 = (449307, 72952295, 24518557, 14124893743) := groupStats_284_84_44
private def ivs_g16_3_21 : List AQInterval := [⟨36, 264, 2, 2707898, 5030135, 19353752992, 18545195495, 0⟩, ⟨36, 232, 1, 5030136, 6950000, 202396550694, 201928497564, 0⟩]
private def mask_g16_3_21 (i : Nat) : Bool := (i == 36)
private def pSt_g16_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449307, 72952295, 24518557, 14124893743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_21 : checkProfileCanon true 21 16 3 ivs_g16_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_21) (mask := mask_g16_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_36.symm)
    (by intro i hi; unfold mask_g16_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_21_36.symm)
    (by decide +kernel)

private theorem hst_g16_3_22_36 : statsWU 283 84 44 = (447458, 72427179, 24415314, 13975760799) := groupStats_283_84_44
private def ivs_g16_3_22 : List AQInterval := [⟨36, 266, 2, 2838969, 5158276, 9222427906, 8494947541, 0⟩, ⟨36, 233, 1, 5158277, 6950000, 185389013623, 185006807577, 0⟩]
private def mask_g16_3_22 (i : Nat) : Bool := (i == 36)
private def pSt_g16_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447458, 72427179, 24415314, 13975760799)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_22 : checkProfileCanon true 22 16 3 ivs_g16_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_22) (mask := mask_g16_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_36.symm)
    (by intro i hi; unfold mask_g16_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_22_36.symm)
    (by decide +kernel)

private theorem hst_g16_3_23_36 : statsWU 282 84 44 = (445609, 71903912, 24312071, 13827676238) := groupStats_282_84_44
private def ivs_g16_3_23 : List AQInterval := [⟨36, 268, 2, 2970040, 5263891, 0, 0, 0⟩, ⟨36, 233, 1, 5263892, 6950000, 196816809069, 196276939956, 0⟩]
private def mask_g16_3_23 (i : Nat) : Bool := (i == 36)
private def pSt_g16_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445609, 71903912, 24312071, 13827676238)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_23 : checkProfileCanon true 23 16 3 ivs_g16_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_23) (mask := mask_g16_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_36.symm)
    (by intro i hi; unfold mask_g16_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_23_36.symm)
    (by decide +kernel)

private theorem hst_g16_3_24_36 : statsWU 281 84 44 = (443760, 71382494, 24208828, 13680636362) := groupStats_281_84_44
private def ivs_g16_3_24 : List AQInterval := [⟨36, 271, 2, 3101111, 5277173, 0, 0, 0⟩, ⟨36, 235, 1, 5277174, 6950000, 206327508558, 205662388227, 0⟩]
private def mask_g16_3_24 (i : Nat) : Bool := (i == 36)
private def pSt_g16_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_24 : checkProfileCanon true 24 16 3 ivs_g16_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_24) (mask := mask_g16_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_36.symm)
    (by intro i hi; unfold mask_g16_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_24_36.symm)
    (by decide +kernel)

private theorem hst_g16_3_25_5 : statsWU 259 72 40 = (306656, 45075694, 14357628, 7942809314) := groupStats_259_72_40
private theorem hst_g16_3_25_36 : statsWU 280 84 44 = (441911, 70862925, 24105585, 13534637473) := groupStats_280_84_44
private def ivs_g16_3_25 : List AQInterval := [⟨36, 271, 2, 3232182, 5103457, 0, 0, 0⟩, ⟨5, 216, 1, 5103458, 6950000, 95765727812, 95268405866, 0⟩]
private def mask_g16_3_25 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g16_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (306656, 45075694, 14357628, 7942809314)
  | 36 => (441911, 70862925, 24105585, 13534637473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_25 : checkProfileCanon true 25 16 3 ivs_g16_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_25) (mask := mask_g16_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_3_5.symm | inr hi => subst hi; exact hpT_g16_3_36.symm)
    (by intro i hi; unfold mask_g16_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_3_25_5.symm | inr hi => subst hi; exact hst_g16_3_25_36.symm)
    (by decide +kernel)

private theorem hst_g16_3_26_36 : statsWU 279 84 44 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_44
private theorem hst_g16_3_26_55 : statsWU 184 55 28 = (127890, 13469456, 4558162, 1691598594) := groupStats_184_55_28
private def ivs_g16_3_26 : List AQInterval := [⟨36, 267, 2, 3363253, 4759472, 0, 0, 0⟩, ⟨55, 179, 1, 4759473, 6950000, 0, 0, 0⟩]
private def mask_g16_3_26 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g16_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440062, 70345205, 24002342, 13389675873)
  | 55 => (127890, 13469456, 4558162, 1691598594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_26 : checkProfileCanon true 26 16 3 ivs_g16_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_26) (mask := mask_g16_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_3_36.symm | inr hi => subst hi; exact hpT_g16_3_55.symm)
    (by intro i hi; unfold mask_g16_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_3_26_36.symm | inr hi => subst hi; exact hst_g16_3_26_55.symm)
    (by decide +kernel)

private theorem hst_g16_3_27_39 : statsWU 190 47 25 = (100500, 10698400, 3072300, 1378837900) := groupStats_190_47_25
private def ivs_g16_3_27 : List AQInterval := [⟨39, 176, 1, 3494324, 6950000, 5606668067, 5493587087, 0⟩]
private def mask_g16_3_27 (i : Nat) : Bool := (i == 39)
private def pSt_g16_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (100500, 10698400, 3072300, 1378837900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_27 : checkProfileCanon true 27 16 3 ivs_g16_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_27) (mask := mask_g16_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_39.symm)
    (by intro i hi; unfold mask_g16_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_27_39.symm)
    (by decide +kernel)

private theorem hst_g16_3_28_39 : statsWU 189 47 25 = (99900, 10584400, 3053600, 1357177900) := groupStats_189_47_25
private def ivs_g16_3_28 : List AQInterval := [⟨39, 176, 1, 3625395, 6950000, 4639583248, 4519706626, 0⟩]
private def mask_g16_3_28 (i : Nat) : Bool := (i == 39)
private def pSt_g16_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99900, 10584400, 3053600, 1357177900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_28 : checkProfileCanon true 28 16 3 ivs_g16_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_28) (mask := mask_g16_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_39.symm)
    (by intro i hi; unfold mask_g16_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_28_39.symm)
    (by decide +kernel)

private theorem hst_g16_3_29_39 : statsWU 188 47 25 = (99300, 10471000, 3034900, 1335745300) := groupStats_188_47_25
private def ivs_g16_3_29 : List AQInterval := [⟨39, 177, 1, 3756466, 6950000, 1757162381, 1655328124, 0⟩]
private def mask_g16_3_29 (i : Nat) : Bool := (i == 39)
private def pSt_g16_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99300, 10471000, 3034900, 1335745300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_29 : checkProfileCanon true 29 16 3 ivs_g16_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_29) (mask := mask_g16_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_39.symm)
    (by intro i hi; unfold mask_g16_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_29_39.symm)
    (by decide +kernel)

private theorem hst_g16_3_30_39 : statsWU 187 47 25 = (98700, 10358200, 3016200, 1314538900) := groupStats_187_47_25
private def ivs_g16_3_30 : List AQInterval := [⟨39, 177, 1, 3887537, 6950000, 1971897194, 1866449376, 0⟩]
private def mask_g16_3_30 (i : Nat) : Bool := (i == 39)
private def pSt_g16_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98700, 10358200, 3016200, 1314538900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_30 : checkProfileCanon true 30 16 3 ivs_g16_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_30) (mask := mask_g16_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_39.symm)
    (by intro i hi; unfold mask_g16_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_30_39.symm)
    (by decide +kernel)

private theorem hst_g16_3_31_39 : statsWU 186 47 25 = (98100, 10246000, 2997500, 1293557500) := groupStats_186_47_25
private def ivs_g16_3_31 : List AQInterval := [⟨39, 178, 1, 4018608, 6950000, 0, 0, 0⟩]
private def mask_g16_3_31 (i : Nat) : Bool := (i == 39)
private def pSt_g16_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98100, 10246000, 2997500, 1293557500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_31 : checkProfileCanon true 31 16 3 ivs_g16_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_31) (mask := mask_g16_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_39.symm)
    (by intro i hi; unfold mask_g16_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_31_39.symm)
    (by decide +kernel)

private theorem hst_g16_3_32_39 : statsWU 185 47 25 = (97500, 10134400, 2978800, 1272799900) := groupStats_185_47_25
private def ivs_g16_3_32 : List AQInterval := [⟨39, 180, 1, 4149679, 6950000, 0, 0, 0⟩]
private def mask_g16_3_32 (i : Nat) : Bool := (i == 39)
private def pSt_g16_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (97500, 10134400, 2978800, 1272799900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_32 : checkProfileCanon true 32 16 3 ivs_g16_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_32) (mask := mask_g16_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_39.symm)
    (by intro i hi; unfold mask_g16_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_32_39.symm)
    (by decide +kernel)

private theorem hst_g16_3_33_15 : statsWU 190 49 26 = (108225, 11571950, 3446950, 1493187150) := groupStats_190_49_26
private def ivs_g16_3_33 : List AQInterval := [⟨15, 184, 1, 4280750, 6950000, 5195285390, 5074308130, 0⟩]
private def mask_g16_3_33 (i : Nat) : Bool := (i == 15)
private def pSt_g16_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (108225, 11571950, 3446950, 1493187150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_33 : checkProfileCanon true 33 16 3 ivs_g16_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_33) (mask := mask_g16_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_15.symm)
    (by intro i hi; unfold mask_g16_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_33_15.symm)
    (by decide +kernel)

private theorem hst_g16_3_34_15 : statsWU 189 49 26 = (107575, 11448450, 3425825, 1469722150) := groupStats_189_49_26
private def ivs_g16_3_34 : List AQInterval := [⟨15, 185, 1, 4411821, 6950000, 1790061168, 1696490151, 0⟩]
private def mask_g16_3_34 (i : Nat) : Bool := (i == 15)
private def pSt_g16_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (107575, 11448450, 3425825, 1469722150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_34 : checkProfileCanon true 34 16 3 ivs_g16_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_34) (mask := mask_g16_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_15.symm)
    (by intro i hi; unfold mask_g16_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_34_15.symm)
    (by decide +kernel)

private theorem hst_g16_3_35_15 : statsWU 188 49 26 = (106925, 11325600, 3404700, 1446503500) := groupStats_188_49_26
private def ivs_g16_3_35 : List AQInterval := [⟨15, 186, 1, 4542892, 6950000, 0, 0, 0⟩]
private def mask_g16_3_35 (i : Nat) : Bool := (i == 15)
private def pSt_g16_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (106925, 11325600, 3404700, 1446503500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_35 : checkProfileCanon true 35 16 3 ivs_g16_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_35) (mask := mask_g16_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_15.symm)
    (by intro i hi; unfold mask_g16_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_35_15.symm)
    (by decide +kernel)

private theorem hst_g16_3_36_15 : statsWU 187 49 26 = (106275, 11203400, 3383575, 1423529900) := groupStats_187_49_26
private def ivs_g16_3_36 : List AQInterval := [⟨15, 187, 1, 4673963, 6950000, 0, 0, 0⟩]
private def mask_g16_3_36 (i : Nat) : Bool := (i == 15)
private def pSt_g16_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (106275, 11203400, 3383575, 1423529900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_36 : checkProfileCanon true 36 16 3 ivs_g16_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_36) (mask := mask_g16_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_15.symm)
    (by intro i hi; unfold mask_g16_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_36_15.symm)
    (by decide +kernel)

private theorem hst_g16_3_37_7 : statsWU 180 52 28 = (112995, 11594259, 3810573, 1422724419) := groupStats_180_52_28
private def ivs_g16_3_37 : List AQInterval := [⟨7, 185, 1, 4805034, 6950000, 2250188371, 2145072546, 0⟩]
private def mask_g16_3_37 (i : Nat) : Bool := (i == 7)
private def pSt_g16_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (112995, 11594259, 3810573, 1422724419)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_37 : checkProfileCanon true 37 16 3 ivs_g16_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_37) (mask := mask_g16_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_7.symm)
    (by intro i hi; unfold mask_g16_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_37_7.symm)
    (by decide +kernel)

private theorem hst_g16_3_38_7 : statsWU 179 52 28 = (112266, 11463039, 3785418, 1399104819) := groupStats_179_52_28
private def ivs_g16_3_38 : List AQInterval := [⟨7, 186, 1, 4936105, 6950000, 0, 0, 0⟩]
private def mask_g16_3_38 (i : Nat) : Bool := (i == 7)
private def pSt_g16_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (112266, 11463039, 3785418, 1399104819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_38 : checkProfileCanon true 38 16 3 ivs_g16_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_38) (mask := mask_g16_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_7.symm)
    (by intro i hi; unfold mask_g16_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_38_7.symm)
    (by decide +kernel)

private theorem hst_g16_3_39_17 : statsWU 200 53 28 = (131922, 14892570, 4544064, 2024242668) := groupStats_200_53_28
private def ivs_g16_3_39 : List AQInterval := [⟨17, 203, 1, 5067176, 6950000, 14095202916, 13811249439, 0⟩]
private def mask_g16_3_39 (i : Nat) : Bool := (i == 17)
private def pSt_g16_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (131922, 14892570, 4544064, 2024242668)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_39 : checkProfileCanon true 39 16 3 ivs_g16_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_39) (mask := mask_g16_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_17.symm)
    (by intro i hi; unfold mask_g16_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_39_17.symm)
    (by decide +kernel)

private theorem hst_g16_3_40_17 : statsWU 199 53 28 = (131166, 14741370, 4517478, 1994002668) := groupStats_199_53_28
private def ivs_g16_3_40 : List AQInterval := [⟨17, 204, 1, 5198247, 6950000, 9764344143, 9565182842, 0⟩]
private def mask_g16_3_40 (i : Nat) : Bool := (i == 17)
private def pSt_g16_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (131166, 14741370, 4517478, 1994002668)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_40 : checkProfileCanon true 40 16 3 ivs_g16_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_40) (mask := mask_g16_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_17.symm)
    (by intro i hi; unfold mask_g16_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_40_17.symm)
    (by decide +kernel)

private theorem hst_g16_3_41_17 : statsWU 198 53 28 = (130410, 14590926, 4490892, 1964064312) := groupStats_198_53_28
private def ivs_g16_3_41 : List AQInterval := [⟨17, 204, 1, 5329318, 6950000, 6533374840, 6383286929, 0⟩]
private def mask_g16_3_41 (i : Nat) : Bool := (i == 17)
private def pSt_g16_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (130410, 14590926, 4490892, 1964064312)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_41 : checkProfileCanon true 41 16 3 ivs_g16_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_41) (mask := mask_g16_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_17.symm)
    (by intro i hi; unfold mask_g16_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_41_17.symm)
    (by decide +kernel)

private theorem hst_g16_3_42_17 : statsWU 197 53 28 = (129654, 14441238, 4464306, 1934426088) := groupStats_197_53_28
private def ivs_g16_3_42 : List AQInterval := [⟨17, 205, 1, 5460389, 6950000, 4552379041, 4366278888, 0⟩]
private def mask_g16_3_42 (i : Nat) : Bool := (i == 17)
private def pSt_g16_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (129654, 14441238, 4464306, 1934426088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_42 : checkProfileCanon true 42 16 3 ivs_g16_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_42) (mask := mask_g16_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_17.symm)
    (by intro i hi; unfold mask_g16_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_42_17.symm)
    (by decide +kernel)

private theorem hst_g16_3_43_17 : statsWU 196 53 28 = (128898, 14292306, 4437720, 1905086484) := groupStats_196_53_28
private def ivs_g16_3_43 : List AQInterval := [⟨17, 206, 1, 5591460, 6950000, 2893917274, 2780785727, 0⟩]
private def mask_g16_3_43 (i : Nat) : Bool := (i == 17)
private def pSt_g16_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (128898, 14292306, 4437720, 1905086484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_43 : checkProfileCanon true 43 16 3 ivs_g16_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_43) (mask := mask_g16_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_17.symm)
    (by intro i hi; unfold mask_g16_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_43_17.symm)
    (by decide +kernel)

private theorem hst_g16_3_44_61 : statsWU 292 106 52 = (699600, 119972655, 47898750, 24101117975) := groupStats_292_106_52
private def ivs_g16_3_44 : List AQInterval := [⟨61, 313, 2, 5722531, 6950000, 0, 0, 0⟩]
private def mask_g16_3_44 (i : Nat) : Bool := (i == 61)
private def pSt_g16_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (699600, 119972655, 47898750, 24101117975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_44 : checkProfileCanon true 44 16 3 ivs_g16_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_44) (mask := mask_g16_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_61.symm)
    (by intro i hi; unfold mask_g16_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_44_61.symm)
    (by decide +kernel)

private theorem hst_g16_3_45_14 : statsWU 229 63 33 = (209616, 27209600, 8583168, 4238650768) := groupStats_229_63_33
private theorem hst_g16_3_45_61 : statsWU 291 106 52 = (696685, 119121475, 47693269, 23852573415) := groupStats_291_106_52
private def ivs_g16_3_45 : List AQInterval := [⟨61, 317, 2, 5853602, 6436023, 0, 0, 0⟩, ⟨14, 229, 1, 6436024, 6950000, 33618859065, 32741486868, 0⟩]
private def mask_g16_3_45 (i : Nat) : Bool := (i == 14) || ((i == 61))
private def pSt_g16_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (209616, 27209600, 8583168, 4238650768)
  | 61 => (696685, 119121475, 47693269, 23852573415)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_45 : checkProfileCanon true 45 16 3 ivs_g16_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_45) (mask := mask_g16_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_3_14.symm | inr hi => subst hi; exact hpT_g16_3_61.symm)
    (by intro i hi; unfold mask_g16_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_3_45_14.symm | inr hi => subst hi; exact hst_g16_3_45_61.symm)
    (by decide +kernel)

private theorem hst_g16_3_46_85 : statsWU 193 59 31 = (152985, 16947545, 5847840, 2234221925) := groupStats_193_59_31
private def ivs_g16_3_46 : List AQInterval := [⟨85, 208, 1, 5984673, 6950000, 13597390708, 13289731478, 0⟩]
private def mask_g16_3_46 (i : Nat) : Bool := (i == 85)
private def pSt_g16_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (152985, 16947545, 5847840, 2234221925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_46 : checkProfileCanon true 46 16 3 ivs_g16_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_46) (mask := mask_g16_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_85.symm)
    (by intro i hi; unfold mask_g16_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_46_85.symm)
    (by decide +kernel)

private theorem hst_g16_3_47_85 : statsWU 192 59 31 = (152055, 16768055, 5811415, 2199580355) := groupStats_192_59_31
private def ivs_g16_3_47 : List AQInterval := [⟨85, 208, 1, 6115744, 6950000, 7571331410, 7372749820, 0⟩]
private def mask_g16_3_47 (i : Nat) : Bool := (i == 85)
private def pSt_g16_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (152055, 16768055, 5811415, 2199580355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_47 : checkProfileCanon true 47 16 3 ivs_g16_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_47) (mask := mask_g16_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_85.symm)
    (by intro i hi; unfold mask_g16_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_47_85.symm)
    (by decide +kernel)

private theorem hst_g16_3_48_85 : statsWU 191 59 31 = (151125, 16589495, 5774990, 2165296835) := groupStats_191_59_31
private def ivs_g16_3_48 : List AQInterval := [⟨85, 208, 1, 6246815, 6950000, 4007902849, 3866206203, 0⟩]
private def mask_g16_3_48 (i : Nat) : Bool := (i == 85)
private def pSt_g16_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (151125, 16589495, 5774990, 2165296835)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_48 : checkProfileCanon true 48 16 3 ivs_g16_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_48) (mask := mask_g16_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_85.symm)
    (by intro i hi; unfold mask_g16_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_48_85.symm)
    (by decide +kernel)

private theorem hst_g16_3_49_85 : statsWU 190 59 31 = (150195, 16411865, 5738565, 2131369505) := groupStats_190_59_31
private def ivs_g16_3_49 : List AQInterval := [⟨85, 209, 1, 6377886, 6950000, 0, 0, 0⟩]
private def mask_g16_3_49 (i : Nat) : Bool := (i == 85)
private def pSt_g16_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (150195, 16411865, 5738565, 2131369505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_49 : checkProfileCanon true 49 16 3 ivs_g16_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_49) (mask := mask_g16_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_85.symm)
    (by intro i hi; unfold mask_g16_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_49_85.symm)
    (by decide +kernel)

private theorem hst_g16_3_50_85 : statsWU 189 59 31 = (149265, 16235165, 5702140, 2097796505) := groupStats_189_59_31
private def ivs_g16_3_50 : List AQInterval := [⟨85, 209, 1, 6508957, 6950000, 0, 0, 0⟩]
private def mask_g16_3_50 (i : Nat) : Bool := (i == 85)
private def pSt_g16_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (149265, 16235165, 5702140, 2097796505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_3_50 : checkProfileCanon true 50 16 3 ivs_g16_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_3) (ySt := yStLit) (pSt := pSt_g16_3_50) (mask := mask_g16_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_3_85.symm)
    (by intro i hi; unfold mask_g16_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_3_50_85.symm)
    (by decide +kernel)

theorem groupHi_16_3_ok (d : Nat) (hd1 : 13 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 16 3 ivs = true := by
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
  | 12 => omega
  | 13 => exact ⟨ivs_g16_3_13, hpr_g16_3_13⟩
  | 14 => exact ⟨ivs_g16_3_14, hpr_g16_3_14⟩
  | 15 => exact ⟨ivs_g16_3_15, hpr_g16_3_15⟩
  | 16 => exact ⟨ivs_g16_3_16, hpr_g16_3_16⟩
  | 17 => exact ⟨ivs_g16_3_17, hpr_g16_3_17⟩
  | 18 => exact ⟨ivs_g16_3_18, hpr_g16_3_18⟩
  | 19 => exact ⟨ivs_g16_3_19, hpr_g16_3_19⟩
  | 20 => exact ⟨ivs_g16_3_20, hpr_g16_3_20⟩
  | 21 => exact ⟨ivs_g16_3_21, hpr_g16_3_21⟩
  | 22 => exact ⟨ivs_g16_3_22, hpr_g16_3_22⟩
  | 23 => exact ⟨ivs_g16_3_23, hpr_g16_3_23⟩
  | 24 => exact ⟨ivs_g16_3_24, hpr_g16_3_24⟩
  | 25 => exact ⟨ivs_g16_3_25, hpr_g16_3_25⟩
  | 26 => exact ⟨ivs_g16_3_26, hpr_g16_3_26⟩
  | 27 => exact ⟨ivs_g16_3_27, hpr_g16_3_27⟩
  | 28 => exact ⟨ivs_g16_3_28, hpr_g16_3_28⟩
  | 29 => exact ⟨ivs_g16_3_29, hpr_g16_3_29⟩
  | 30 => exact ⟨ivs_g16_3_30, hpr_g16_3_30⟩
  | 31 => exact ⟨ivs_g16_3_31, hpr_g16_3_31⟩
  | 32 => exact ⟨ivs_g16_3_32, hpr_g16_3_32⟩
  | 33 => exact ⟨ivs_g16_3_33, hpr_g16_3_33⟩
  | 34 => exact ⟨ivs_g16_3_34, hpr_g16_3_34⟩
  | 35 => exact ⟨ivs_g16_3_35, hpr_g16_3_35⟩
  | 36 => exact ⟨ivs_g16_3_36, hpr_g16_3_36⟩
  | 37 => exact ⟨ivs_g16_3_37, hpr_g16_3_37⟩
  | 38 => exact ⟨ivs_g16_3_38, hpr_g16_3_38⟩
  | 39 => exact ⟨ivs_g16_3_39, hpr_g16_3_39⟩
  | 40 => exact ⟨ivs_g16_3_40, hpr_g16_3_40⟩
  | 41 => exact ⟨ivs_g16_3_41, hpr_g16_3_41⟩
  | 42 => exact ⟨ivs_g16_3_42, hpr_g16_3_42⟩
  | 43 => exact ⟨ivs_g16_3_43, hpr_g16_3_43⟩
  | 44 => exact ⟨ivs_g16_3_44, hpr_g16_3_44⟩
  | 45 => exact ⟨ivs_g16_3_45, hpr_g16_3_45⟩
  | 46 => exact ⟨ivs_g16_3_46, hpr_g16_3_46⟩
  | 47 => exact ⟨ivs_g16_3_47, hpr_g16_3_47⟩
  | 48 => exact ⟨ivs_g16_3_48, hpr_g16_3_48⟩
  | 49 => exact ⟨ivs_g16_3_49, hpr_g16_3_49⟩
  | 50 => exact ⟨ivs_g16_3_50, hpr_g16_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
