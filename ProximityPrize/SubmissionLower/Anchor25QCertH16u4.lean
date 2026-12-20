import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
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

private abbrev pB_g16_4_5 := baseRank_72_39
private abbrev pT_g16_4_5 := tailRank_72_39
private theorem hpT_g16_4_5 : buildWUTables 72 39 = (pB_g16_4_5, pT_g16_4_5) := rank_eq_72_39
private abbrev pB_g16_4_7 := baseRank_52_27
private abbrev pT_g16_4_7 := tailRank_52_27
private theorem hpT_g16_4_7 : buildWUTables 52 27 = (pB_g16_4_7, pT_g16_4_7) := rank_eq_52_27
private abbrev pB_g16_4_15 := baseRank_49_25
private abbrev pT_g16_4_15 := tailRank_49_25
private theorem hpT_g16_4_15 : buildWUTables 49 25 = (pB_g16_4_15, pT_g16_4_15) := rank_eq_49_25
private abbrev pB_g16_4_17 := baseRank_53_27
private abbrev pT_g16_4_17 := tailRank_53_27
private theorem hpT_g16_4_17 : buildWUTables 53 27 = (pB_g16_4_17, pT_g16_4_17) := rank_eq_53_27
private abbrev pB_g16_4_36 := baseRank_84_43
private abbrev pT_g16_4_36 := tailRank_84_43
private theorem hpT_g16_4_36 : buildWUTables 84 43 = (pB_g16_4_36, pT_g16_4_36) := rank_eq_84_43
private abbrev pB_g16_4_39 := baseRank_47_24
private abbrev pT_g16_4_39 := tailRank_47_24
private theorem hpT_g16_4_39 : buildWUTables 47 24 = (pB_g16_4_39, pT_g16_4_39) := rank_eq_47_24
private abbrev pB_g16_4_51 := baseRank_77_39
private abbrev pT_g16_4_51 := tailRank_77_39
private theorem hpT_g16_4_51 : buildWUTables 77 39 = (pB_g16_4_51, pT_g16_4_51) := rank_eq_77_39
private abbrev pB_g16_4_55 := baseRank_55_27
private abbrev pT_g16_4_55 := tailRank_55_27
private theorem hpT_g16_4_55 : buildWUTables 55 27 = (pB_g16_4_55, pT_g16_4_55) := rank_eq_55_27
private abbrev pB_g16_4_56 := baseRank_42_21
private abbrev pT_g16_4_56 := tailRank_42_21
private theorem hpT_g16_4_56 : buildWUTables 42 21 = (pB_g16_4_56, pT_g16_4_56) := rank_eq_42_21
private abbrev pB_g16_4_61 := baseRank_106_51
private abbrev pT_g16_4_61 := tailRank_106_51
private theorem hpT_g16_4_61 : buildWUTables 106 51 = (pB_g16_4_61, pT_g16_4_61) := rank_eq_106_51
private abbrev pB_g16_4_70 := baseRank_106_52
private abbrev pT_g16_4_70 := tailRank_106_52
private theorem hpT_g16_4_70 : buildWUTables 106 52 = (pB_g16_4_70, pT_g16_4_70) := rank_eq_106_52
private abbrev pB_g16_4_85 := baseRank_59_30
private abbrev pT_g16_4_85 := tailRank_59_30
private theorem hpT_g16_4_85 : buildWUTables 59 30 = (pB_g16_4_85, pT_g16_4_85) := rank_eq_59_30
private def pTbl_g16_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g16_4_5, pT_g16_4_5)
  | 7 => (pB_g16_4_7, pT_g16_4_7)
  | 15 => (pB_g16_4_15, pT_g16_4_15)
  | 17 => (pB_g16_4_17, pT_g16_4_17)
  | 36 => (pB_g16_4_36, pT_g16_4_36)
  | 39 => (pB_g16_4_39, pT_g16_4_39)
  | 51 => (pB_g16_4_51, pT_g16_4_51)
  | 55 => (pB_g16_4_55, pT_g16_4_55)
  | 56 => (pB_g16_4_56, pT_g16_4_56)
  | 61 => (pB_g16_4_61, pT_g16_4_61)
  | 70 => (pB_g16_4_70, pT_g16_4_70)
  | 85 => (pB_g16_4_85, pT_g16_4_85)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g16_4_12_51 : statsWU 288 77 39 = (390780, 63592100, 19589440, 12442528280) := groupStats_288_77_39
private def ivs_g16_4_12 : List AQInterval := [⟨51, 250, 2, 1528259, 4261010, 32455563705, 31806943716, 0⟩, ⟨51, 220, 1, 4261011, 6950000, 124057646273, 123894118410, 0⟩]
private def mask_g16_4_12 (i : Nat) : Bool := (i == 51)
private def pSt_g16_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (390780, 63592100, 19589440, 12442528280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_12 : checkProfileCanon true 12 16 4 ivs_g16_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_12) (mask := mask_g16_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_51.symm)
    (by intro i hi; unfold mask_g16_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_12_51.symm)
    (by decide +kernel)

private theorem hst_g16_4_13_51 : statsWU 287 77 39 = (389220, 63142820, 19509620, 12313135640) := groupStats_287_77_39
private def ivs_g16_4_13 : List AQInterval := [⟨51, 251, 2, 1659330, 4388284, 19380320221, 18775822808, 0⟩, ⟨51, 221, 1, 4388285, 6950000, 117802361141, 117631016066, 0⟩]
private def mask_g16_4_13 (i : Nat) : Bool := (i == 51)
private def pSt_g16_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389220, 63142820, 19509620, 12313135640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_13 : checkProfileCanon true 13 16 4 ivs_g16_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_13) (mask := mask_g16_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_51.symm)
    (by intro i hi; unfold mask_g16_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_13_51.symm)
    (by decide +kernel)

private theorem hst_g16_4_14_56 : statsWU 166 42 21 = (70664, 6587603, 1928388, 742480563) := groupStats_166_42_21
private def ivs_g16_4_14 : List AQInterval := [⟨56, 145, 1, 1790401, 3261839, 14857499046, 14671682355, 0⟩, ⟨56, 154, 1, 3261840, 5032904, 0, 0, 0⟩, ⟨56, 118, 0, 5032905, 6950000, 72339004965, 72361425056, 0⟩]
private def mask_g16_4_14 (i : Nat) : Bool := (i == 56)
private def pSt_g16_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70664, 6587603, 1928388, 742480563)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_14 : checkProfileCanon true 14 16 4 ivs_g16_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_14) (mask := mask_g16_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_56.symm)
    (by intro i hi; unfold mask_g16_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_14_56.symm)
    (by decide +kernel)

private theorem hst_g16_4_15_56 : statsWU 165 42 21 = (70180, 6507259, 1914913, 729143459) := groupStats_165_42_21
private def ivs_g16_4_15 : List AQInterval := [⟨56, 146, 1, 1921472, 3595328, 11123453616, 10979014471, 0⟩, ⟨56, 155, 1, 3595329, 5005586, 0, 0, 0⟩, ⟨56, 120, 0, 5005587, 6950000, 79126924817, 79136864052, 0⟩]
private def mask_g16_4_15 (i : Nat) : Bool := (i == 56)
private def pSt_g16_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70180, 6507259, 1914913, 729143459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_15 : checkProfileCanon true 15 16 4 ivs_g16_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_15) (mask := mask_g16_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_56.symm)
    (by intro i hi; unfold mask_g16_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_15_56.symm)
    (by decide +kernel)

private theorem hst_g16_4_16_56 : statsWU 164 42 21 = (69696, 6427399, 1901438, 715966559) := groupStats_164_42_21
private def ivs_g16_4_16 : List AQInterval := [⟨56, 147, 1, 2052543, 3800684, 8422450145, 8332845982, 0⟩, ⟨56, 156, 1, 3800685, 4945501, 0, 0, 0⟩, ⟨56, 126, 0, 4945502, 6950000, 86097650399, 86087523086, 0⟩]
private def mask_g16_4_16 (i : Nat) : Bool := (i == 56)
private def pSt_g16_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (69696, 6427399, 1901438, 715966559)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_16 : checkProfileCanon true 16 16 4 ivs_g16_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_16) (mask := mask_g16_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_56.symm)
    (by intro i hi; unfold mask_g16_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_16_56.symm)
    (by decide +kernel)

private theorem hst_g16_4_17_51 : statsWU 283 77 39 = (382980, 61361300, 19190340, 11804503880) := groupStats_283_77_39
private def ivs_g16_4_17 : List AQInterval := [⟨51, 260, 2, 2183614, 4718542, 0, 0, 0⟩, ⟨51, 224, 1, 4718543, 6950000, 128112558100, 127898808584, 0⟩]
private def mask_g16_4_17 (i : Nat) : Bool := (i == 51)
private def pSt_g16_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382980, 61361300, 19190340, 11804503880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_17 : checkProfileCanon true 17 16 4 ivs_g16_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_17) (mask := mask_g16_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_51.symm)
    (by intro i hi; unfold mask_g16_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_17_51.symm)
    (by decide +kernel)

private theorem hst_g16_4_18_51 : statsWU 282 77 39 = (381420, 60919820, 19110520, 11679565040) := groupStats_282_77_39
private def ivs_g16_4_18 : List AQInterval := [⟨51, 262, 2, 2314685, 4635542, 0, 0, 0⟩, ⟨51, 225, 1, 4635543, 6950000, 157937025411, 157641808912, 0⟩]
private def mask_g16_4_18 (i : Nat) : Bool := (i == 51)
private def pSt_g16_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381420, 60919820, 19110520, 11679565040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_18 : checkProfileCanon true 18 16 4 ivs_g16_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_18) (mask := mask_g16_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_51.symm)
    (by intro i hi; unfold mask_g16_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_18_51.symm)
    (by decide +kernel)

private theorem hst_g16_4_19_51 : statsWU 281 77 39 = (379860, 60479900, 19030700, 11555507600) := groupStats_281_77_39
private def ivs_g16_4_19 : List AQInterval := [⟨51, 260, 2, 2445756, 4478373, 0, 0, 0⟩, ⟨51, 230, 1, 4478374, 6950000, 188453434535, 187921283447, 0⟩]
private def mask_g16_4_19 (i : Nat) : Bool := (i == 51)
private def pSt_g16_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (379860, 60479900, 19030700, 11555507600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_19 : checkProfileCanon true 19 16 4 ivs_g16_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_19) (mask := mask_g16_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_51.symm)
    (by intro i hi; unfold mask_g16_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_19_51.symm)
    (by decide +kernel)

private theorem hst_g16_4_20_36 : statsWU 285 84 43 = (451156, 73479260, 24621800, 14275078768) := groupStats_285_84_43
private def ivs_g16_4_20 : List AQInterval := [⟨36, 262, 2, 2576827, 4886522, 30505306354, 29781415080, 0⟩, ⟨36, 232, 1, 4886523, 6950000, 205356625264, 204949869538, 0⟩]
private def mask_g16_4_20 (i : Nat) : Bool := (i == 36)
private def pSt_g16_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451156, 73479260, 24621800, 14275078768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_20 : checkProfileCanon true 20 16 4 ivs_g16_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_20) (mask := mask_g16_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_36.symm)
    (by intro i hi; unfold mask_g16_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_20_36.symm)
    (by decide +kernel)

private theorem hst_g16_4_21_36 : statsWU 284 84 43 = (449307, 72952295, 24518557, 14124893743) := groupStats_284_84_43
private def ivs_g16_4_21 : List AQInterval := [⟨36, 264, 2, 2707898, 5030135, 19353752992, 18545195495, 0⟩, ⟨36, 232, 1, 5030136, 6950000, 202396550694, 201928497564, 0⟩]
private def mask_g16_4_21 (i : Nat) : Bool := (i == 36)
private def pSt_g16_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449307, 72952295, 24518557, 14124893743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_21 : checkProfileCanon true 21 16 4 ivs_g16_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_21) (mask := mask_g16_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_36.symm)
    (by intro i hi; unfold mask_g16_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_21_36.symm)
    (by decide +kernel)

private theorem hst_g16_4_22_36 : statsWU 283 84 43 = (447458, 72427179, 24415314, 13975760799) := groupStats_283_84_43
private def ivs_g16_4_22 : List AQInterval := [⟨36, 266, 2, 2838969, 5158276, 9222427906, 8494947541, 0⟩, ⟨36, 233, 1, 5158277, 6950000, 185389013623, 185006807577, 0⟩]
private def mask_g16_4_22 (i : Nat) : Bool := (i == 36)
private def pSt_g16_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447458, 72427179, 24415314, 13975760799)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_22 : checkProfileCanon true 22 16 4 ivs_g16_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_22) (mask := mask_g16_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_36.symm)
    (by intro i hi; unfold mask_g16_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_22_36.symm)
    (by decide +kernel)

private theorem hst_g16_4_23_36 : statsWU 282 84 43 = (445609, 71903912, 24312071, 13827676238) := groupStats_282_84_43
private def ivs_g16_4_23 : List AQInterval := [⟨36, 268, 2, 2970040, 5263891, 0, 0, 0⟩, ⟨36, 233, 1, 5263892, 6950000, 196816809069, 196276939956, 0⟩]
private def mask_g16_4_23 (i : Nat) : Bool := (i == 36)
private def pSt_g16_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445609, 71903912, 24312071, 13827676238)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_23 : checkProfileCanon true 23 16 4 ivs_g16_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_23) (mask := mask_g16_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_36.symm)
    (by intro i hi; unfold mask_g16_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_23_36.symm)
    (by decide +kernel)

private theorem hst_g16_4_24_36 : statsWU 281 84 43 = (443760, 71382494, 24208828, 13680636362) := groupStats_281_84_43
private def ivs_g16_4_24 : List AQInterval := [⟨36, 271, 2, 3101111, 5277173, 0, 0, 0⟩, ⟨36, 235, 1, 5277174, 6950000, 206327508558, 205662388227, 0⟩]
private def mask_g16_4_24 (i : Nat) : Bool := (i == 36)
private def pSt_g16_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_24 : checkProfileCanon true 24 16 4 ivs_g16_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_24) (mask := mask_g16_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_36.symm)
    (by intro i hi; unfold mask_g16_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_24_36.symm)
    (by decide +kernel)

private theorem hst_g16_4_25_5 : statsWU 259 72 39 = (306656, 45075694, 14357628, 7942809314) := groupStats_259_72_39
private theorem hst_g16_4_25_36 : statsWU 280 84 43 = (441911, 70862925, 24105585, 13534637473) := groupStats_280_84_43
private def ivs_g16_4_25 : List AQInterval := [⟨36, 271, 2, 3232182, 5103457, 0, 0, 0⟩, ⟨5, 216, 1, 5103458, 6950000, 95765727812, 95268405866, 0⟩]
private def mask_g16_4_25 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g16_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (306656, 45075694, 14357628, 7942809314)
  | 36 => (441911, 70862925, 24105585, 13534637473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_25 : checkProfileCanon true 25 16 4 ivs_g16_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_25) (mask := mask_g16_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_4_5.symm | inr hi => subst hi; exact hpT_g16_4_36.symm)
    (by intro i hi; unfold mask_g16_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_4_25_5.symm | inr hi => subst hi; exact hst_g16_4_25_36.symm)
    (by decide +kernel)

private theorem hst_g16_4_26_36 : statsWU 279 84 43 = (440062, 70345205, 24002342, 13389675873) := groupStats_279_84_43
private theorem hst_g16_4_26_55 : statsWU 184 55 27 = (127890, 13469456, 4558162, 1691598594) := groupStats_184_55_27
private def ivs_g16_4_26 : List AQInterval := [⟨36, 267, 2, 3363253, 4759472, 0, 0, 0⟩, ⟨55, 179, 1, 4759473, 6950000, 0, 0, 0⟩]
private def mask_g16_4_26 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g16_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440062, 70345205, 24002342, 13389675873)
  | 55 => (127890, 13469456, 4558162, 1691598594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_26 : checkProfileCanon true 26 16 4 ivs_g16_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_26) (mask := mask_g16_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_4_36.symm | inr hi => subst hi; exact hpT_g16_4_55.symm)
    (by intro i hi; unfold mask_g16_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_4_26_36.symm | inr hi => subst hi; exact hst_g16_4_26_55.symm)
    (by decide +kernel)

private theorem hst_g16_4_27_39 : statsWU 190 47 24 = (100500, 10698400, 3072300, 1378837900) := groupStats_190_47_24
private def ivs_g16_4_27 : List AQInterval := [⟨39, 176, 1, 3494324, 6950000, 5606668067, 5493587087, 0⟩]
private def mask_g16_4_27 (i : Nat) : Bool := (i == 39)
private def pSt_g16_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (100500, 10698400, 3072300, 1378837900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_27 : checkProfileCanon true 27 16 4 ivs_g16_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_27) (mask := mask_g16_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_39.symm)
    (by intro i hi; unfold mask_g16_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_27_39.symm)
    (by decide +kernel)

private theorem hst_g16_4_28_39 : statsWU 189 47 24 = (99900, 10584400, 3053600, 1357177900) := groupStats_189_47_24
private def ivs_g16_4_28 : List AQInterval := [⟨39, 176, 1, 3625395, 6950000, 4639583248, 4519706626, 0⟩]
private def mask_g16_4_28 (i : Nat) : Bool := (i == 39)
private def pSt_g16_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99900, 10584400, 3053600, 1357177900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_28 : checkProfileCanon true 28 16 4 ivs_g16_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_28) (mask := mask_g16_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_39.symm)
    (by intro i hi; unfold mask_g16_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_28_39.symm)
    (by decide +kernel)

private theorem hst_g16_4_29_39 : statsWU 188 47 24 = (99300, 10471000, 3034900, 1335745300) := groupStats_188_47_24
private def ivs_g16_4_29 : List AQInterval := [⟨39, 177, 1, 3756466, 6950000, 1757162381, 1655328124, 0⟩]
private def mask_g16_4_29 (i : Nat) : Bool := (i == 39)
private def pSt_g16_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99300, 10471000, 3034900, 1335745300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_29 : checkProfileCanon true 29 16 4 ivs_g16_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_29) (mask := mask_g16_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_39.symm)
    (by intro i hi; unfold mask_g16_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_29_39.symm)
    (by decide +kernel)

private theorem hst_g16_4_30_39 : statsWU 187 47 24 = (98700, 10358200, 3016200, 1314538900) := groupStats_187_47_24
private def ivs_g16_4_30 : List AQInterval := [⟨39, 177, 1, 3887537, 6950000, 1971897194, 1866449376, 0⟩]
private def mask_g16_4_30 (i : Nat) : Bool := (i == 39)
private def pSt_g16_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98700, 10358200, 3016200, 1314538900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_30 : checkProfileCanon true 30 16 4 ivs_g16_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_30) (mask := mask_g16_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_39.symm)
    (by intro i hi; unfold mask_g16_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_30_39.symm)
    (by decide +kernel)

private theorem hst_g16_4_31_39 : statsWU 186 47 24 = (98100, 10246000, 2997500, 1293557500) := groupStats_186_47_24
private def ivs_g16_4_31 : List AQInterval := [⟨39, 178, 1, 4018608, 6950000, 0, 0, 0⟩]
private def mask_g16_4_31 (i : Nat) : Bool := (i == 39)
private def pSt_g16_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98100, 10246000, 2997500, 1293557500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_31 : checkProfileCanon true 31 16 4 ivs_g16_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_31) (mask := mask_g16_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_39.symm)
    (by intro i hi; unfold mask_g16_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_31_39.symm)
    (by decide +kernel)

private theorem hst_g16_4_32_39 : statsWU 185 47 24 = (97500, 10134400, 2978800, 1272799900) := groupStats_185_47_24
private def ivs_g16_4_32 : List AQInterval := [⟨39, 180, 1, 4149679, 6950000, 0, 0, 0⟩]
private def mask_g16_4_32 (i : Nat) : Bool := (i == 39)
private def pSt_g16_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (97500, 10134400, 2978800, 1272799900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_32 : checkProfileCanon true 32 16 4 ivs_g16_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_32) (mask := mask_g16_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_39.symm)
    (by intro i hi; unfold mask_g16_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_32_39.symm)
    (by decide +kernel)

private theorem hst_g16_4_33_15 : statsWU 190 49 25 = (108225, 11571950, 3446950, 1493187150) := groupStats_190_49_25
private def ivs_g16_4_33 : List AQInterval := [⟨15, 184, 1, 4280750, 6950000, 5195285390, 5074308130, 0⟩]
private def mask_g16_4_33 (i : Nat) : Bool := (i == 15)
private def pSt_g16_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (108225, 11571950, 3446950, 1493187150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_33 : checkProfileCanon true 33 16 4 ivs_g16_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_33) (mask := mask_g16_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_15.symm)
    (by intro i hi; unfold mask_g16_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_33_15.symm)
    (by decide +kernel)

private theorem hst_g16_4_34_15 : statsWU 189 49 25 = (107575, 11448450, 3425825, 1469722150) := groupStats_189_49_25
private def ivs_g16_4_34 : List AQInterval := [⟨15, 185, 1, 4411821, 6950000, 1790061168, 1696490151, 0⟩]
private def mask_g16_4_34 (i : Nat) : Bool := (i == 15)
private def pSt_g16_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (107575, 11448450, 3425825, 1469722150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_34 : checkProfileCanon true 34 16 4 ivs_g16_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_34) (mask := mask_g16_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_15.symm)
    (by intro i hi; unfold mask_g16_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_34_15.symm)
    (by decide +kernel)

private theorem hst_g16_4_35_15 : statsWU 188 49 25 = (106925, 11325600, 3404700, 1446503500) := groupStats_188_49_25
private def ivs_g16_4_35 : List AQInterval := [⟨15, 186, 1, 4542892, 6950000, 0, 0, 0⟩]
private def mask_g16_4_35 (i : Nat) : Bool := (i == 15)
private def pSt_g16_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (106925, 11325600, 3404700, 1446503500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_35 : checkProfileCanon true 35 16 4 ivs_g16_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_35) (mask := mask_g16_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_15.symm)
    (by intro i hi; unfold mask_g16_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_35_15.symm)
    (by decide +kernel)

private theorem hst_g16_4_36_15 : statsWU 187 49 25 = (106275, 11203400, 3383575, 1423529900) := groupStats_187_49_25
private def ivs_g16_4_36 : List AQInterval := [⟨15, 187, 1, 4673963, 6950000, 0, 0, 0⟩]
private def mask_g16_4_36 (i : Nat) : Bool := (i == 15)
private def pSt_g16_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (106275, 11203400, 3383575, 1423529900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_36 : checkProfileCanon true 36 16 4 ivs_g16_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_36) (mask := mask_g16_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_15.symm)
    (by intro i hi; unfold mask_g16_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_36_15.symm)
    (by decide +kernel)

private theorem hst_g16_4_37_7 : statsWU 180 52 27 = (112995, 11594259, 3810573, 1422724419) := groupStats_180_52_27
private def ivs_g16_4_37 : List AQInterval := [⟨7, 185, 1, 4805034, 6950000, 2250188371, 2145072546, 0⟩]
private def mask_g16_4_37 (i : Nat) : Bool := (i == 7)
private def pSt_g16_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (112995, 11594259, 3810573, 1422724419)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_37 : checkProfileCanon true 37 16 4 ivs_g16_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_37) (mask := mask_g16_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_7.symm)
    (by intro i hi; unfold mask_g16_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_37_7.symm)
    (by decide +kernel)

private theorem hst_g16_4_38_7 : statsWU 179 52 27 = (112266, 11463039, 3785418, 1399104819) := groupStats_179_52_27
private def ivs_g16_4_38 : List AQInterval := [⟨7, 186, 1, 4936105, 6950000, 0, 0, 0⟩]
private def mask_g16_4_38 (i : Nat) : Bool := (i == 7)
private def pSt_g16_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (112266, 11463039, 3785418, 1399104819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_38 : checkProfileCanon true 38 16 4 ivs_g16_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_38) (mask := mask_g16_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_7.symm)
    (by intro i hi; unfold mask_g16_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_38_7.symm)
    (by decide +kernel)

private theorem hst_g16_4_39_17 : statsWU 200 53 27 = (131922, 14892570, 4544064, 2024242668) := groupStats_200_53_27
private def ivs_g16_4_39 : List AQInterval := [⟨17, 203, 1, 5067176, 6950000, 14095202916, 13811249439, 0⟩]
private def mask_g16_4_39 (i : Nat) : Bool := (i == 17)
private def pSt_g16_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (131922, 14892570, 4544064, 2024242668)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_39 : checkProfileCanon true 39 16 4 ivs_g16_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_39) (mask := mask_g16_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_17.symm)
    (by intro i hi; unfold mask_g16_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_39_17.symm)
    (by decide +kernel)

private theorem hst_g16_4_40_17 : statsWU 199 53 27 = (131166, 14741370, 4517478, 1994002668) := groupStats_199_53_27
private def ivs_g16_4_40 : List AQInterval := [⟨17, 204, 1, 5198247, 6950000, 9764344143, 9565182842, 0⟩]
private def mask_g16_4_40 (i : Nat) : Bool := (i == 17)
private def pSt_g16_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (131166, 14741370, 4517478, 1994002668)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_40 : checkProfileCanon true 40 16 4 ivs_g16_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_40) (mask := mask_g16_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_17.symm)
    (by intro i hi; unfold mask_g16_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_40_17.symm)
    (by decide +kernel)

private theorem hst_g16_4_41_17 : statsWU 198 53 27 = (130410, 14590926, 4490892, 1964064312) := groupStats_198_53_27
private def ivs_g16_4_41 : List AQInterval := [⟨17, 204, 1, 5329318, 6950000, 6533374840, 6383286929, 0⟩]
private def mask_g16_4_41 (i : Nat) : Bool := (i == 17)
private def pSt_g16_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (130410, 14590926, 4490892, 1964064312)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_41 : checkProfileCanon true 41 16 4 ivs_g16_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_41) (mask := mask_g16_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_17.symm)
    (by intro i hi; unfold mask_g16_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_41_17.symm)
    (by decide +kernel)

private theorem hst_g16_4_42_17 : statsWU 197 53 27 = (129654, 14441238, 4464306, 1934426088) := groupStats_197_53_27
private def ivs_g16_4_42 : List AQInterval := [⟨17, 205, 1, 5460389, 6950000, 4552379041, 4366278888, 0⟩]
private def mask_g16_4_42 (i : Nat) : Bool := (i == 17)
private def pSt_g16_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (129654, 14441238, 4464306, 1934426088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_42 : checkProfileCanon true 42 16 4 ivs_g16_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_42) (mask := mask_g16_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_17.symm)
    (by intro i hi; unfold mask_g16_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_42_17.symm)
    (by decide +kernel)

private theorem hst_g16_4_43_17 : statsWU 196 53 27 = (128898, 14292306, 4437720, 1905086484) := groupStats_196_53_27
private def ivs_g16_4_43 : List AQInterval := [⟨17, 206, 1, 5591460, 6950000, 2893917274, 2780785727, 0⟩]
private def mask_g16_4_43 (i : Nat) : Bool := (i == 17)
private def pSt_g16_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (128898, 14292306, 4437720, 1905086484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_43 : checkProfileCanon true 43 16 4 ivs_g16_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_43) (mask := mask_g16_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_17.symm)
    (by intro i hi; unfold mask_g16_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_43_17.symm)
    (by decide +kernel)

private theorem hst_g16_4_44_5 : statsWU 240 72 39 = (280645, 38572944, 13113318, 6316341484) := groupStats_240_72_39
private theorem hst_g16_4_44_61 : statsWU 292 106 51 = (698880, 119848456, 47823152, 24076237640) := groupStats_292_106_51
private def ivs_g16_4_44 : List AQInterval := [⟨61, 316, 2, 5722531, 6762185, 0, 0, 0⟩, ⟨5, 227, 1, 6762186, 6950000, 34648687661, 34423273548, 0⟩]
private def mask_g16_4_44 (i : Nat) : Bool := (i == 5) || ((i == 61))
private def pSt_g16_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (280645, 38572944, 13113318, 6316341484)
  | 61 => (698880, 119848456, 47823152, 24076237640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_44 : checkProfileCanon true 44 16 4 ivs_g16_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_44) (mask := mask_g16_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_4_5.symm | inr hi => subst hi; exact hpT_g16_4_61.symm)
    (by intro i hi; unfold mask_g16_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_4_44_5.symm | inr hi => subst hi; exact hst_g16_4_44_61.symm)
    (by decide +kernel)

private theorem hst_g16_4_45_70 : statsWU 376 106 52 = (944460, 201878325, 65159154, 51642521865) := groupStats_376_106_52
private def ivs_g16_4_45 : List AQInterval := [⟨70, 364, 2, 5853602, 6950000, 77350999956, 75105262975, 0⟩]
private def mask_g16_4_45 (i : Nat) : Bool := (i == 70)
private def pSt_g16_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 70 => (944460, 201878325, 65159154, 51642521865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_45 : checkProfileCanon true 45 16 4 ivs_g16_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_45) (mask := mask_g16_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_70.symm)
    (by intro i hi; unfold mask_g16_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_45_70.symm)
    (by decide +kernel)

private theorem hst_g16_4_46_85 : statsWU 193 59 30 = (152985, 16947545, 5847840, 2234221925) := groupStats_193_59_30
private def ivs_g16_4_46 : List AQInterval := [⟨85, 208, 1, 5984673, 6950000, 13597390708, 13289731478, 0⟩]
private def mask_g16_4_46 (i : Nat) : Bool := (i == 85)
private def pSt_g16_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (152985, 16947545, 5847840, 2234221925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_46 : checkProfileCanon true 46 16 4 ivs_g16_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_46) (mask := mask_g16_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_85.symm)
    (by intro i hi; unfold mask_g16_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_46_85.symm)
    (by decide +kernel)

private theorem hst_g16_4_47_85 : statsWU 192 59 30 = (152055, 16768055, 5811415, 2199580355) := groupStats_192_59_30
private def ivs_g16_4_47 : List AQInterval := [⟨85, 208, 1, 6115744, 6950000, 7571331410, 7372749820, 0⟩]
private def mask_g16_4_47 (i : Nat) : Bool := (i == 85)
private def pSt_g16_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (152055, 16768055, 5811415, 2199580355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_47 : checkProfileCanon true 47 16 4 ivs_g16_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_47) (mask := mask_g16_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_85.symm)
    (by intro i hi; unfold mask_g16_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_47_85.symm)
    (by decide +kernel)

private theorem hst_g16_4_48_85 : statsWU 191 59 30 = (151125, 16589495, 5774990, 2165296835) := groupStats_191_59_30
private def ivs_g16_4_48 : List AQInterval := [⟨85, 208, 1, 6246815, 6950000, 4007902849, 3866206203, 0⟩]
private def mask_g16_4_48 (i : Nat) : Bool := (i == 85)
private def pSt_g16_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (151125, 16589495, 5774990, 2165296835)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_48 : checkProfileCanon true 48 16 4 ivs_g16_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_48) (mask := mask_g16_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_85.symm)
    (by intro i hi; unfold mask_g16_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_48_85.symm)
    (by decide +kernel)

private theorem hst_g16_4_49_85 : statsWU 190 59 30 = (150195, 16411865, 5738565, 2131369505) := groupStats_190_59_30
private def ivs_g16_4_49 : List AQInterval := [⟨85, 209, 1, 6377886, 6950000, 0, 0, 0⟩]
private def mask_g16_4_49 (i : Nat) : Bool := (i == 85)
private def pSt_g16_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (150195, 16411865, 5738565, 2131369505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_49 : checkProfileCanon true 49 16 4 ivs_g16_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_49) (mask := mask_g16_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_85.symm)
    (by intro i hi; unfold mask_g16_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_49_85.symm)
    (by decide +kernel)

private theorem hst_g16_4_50_85 : statsWU 189 59 30 = (149265, 16235165, 5702140, 2097796505) := groupStats_189_59_30
private def ivs_g16_4_50 : List AQInterval := [⟨85, 209, 1, 6508957, 6950000, 0, 0, 0⟩]
private def mask_g16_4_50 (i : Nat) : Bool := (i == 85)
private def pSt_g16_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (149265, 16235165, 5702140, 2097796505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_4_50 : checkProfileCanon true 50 16 4 ivs_g16_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_4) (ySt := yStLit) (pSt := pSt_g16_4_50) (mask := mask_g16_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_4_85.symm)
    (by intro i hi; unfold mask_g16_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_4_50_85.symm)
    (by decide +kernel)

theorem groupHi_16_4_ok (d : Nat) (hd1 : 12 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 16 4 ivs = true := by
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
  | 12 => exact ⟨ivs_g16_4_12, hpr_g16_4_12⟩
  | 13 => exact ⟨ivs_g16_4_13, hpr_g16_4_13⟩
  | 14 => exact ⟨ivs_g16_4_14, hpr_g16_4_14⟩
  | 15 => exact ⟨ivs_g16_4_15, hpr_g16_4_15⟩
  | 16 => exact ⟨ivs_g16_4_16, hpr_g16_4_16⟩
  | 17 => exact ⟨ivs_g16_4_17, hpr_g16_4_17⟩
  | 18 => exact ⟨ivs_g16_4_18, hpr_g16_4_18⟩
  | 19 => exact ⟨ivs_g16_4_19, hpr_g16_4_19⟩
  | 20 => exact ⟨ivs_g16_4_20, hpr_g16_4_20⟩
  | 21 => exact ⟨ivs_g16_4_21, hpr_g16_4_21⟩
  | 22 => exact ⟨ivs_g16_4_22, hpr_g16_4_22⟩
  | 23 => exact ⟨ivs_g16_4_23, hpr_g16_4_23⟩
  | 24 => exact ⟨ivs_g16_4_24, hpr_g16_4_24⟩
  | 25 => exact ⟨ivs_g16_4_25, hpr_g16_4_25⟩
  | 26 => exact ⟨ivs_g16_4_26, hpr_g16_4_26⟩
  | 27 => exact ⟨ivs_g16_4_27, hpr_g16_4_27⟩
  | 28 => exact ⟨ivs_g16_4_28, hpr_g16_4_28⟩
  | 29 => exact ⟨ivs_g16_4_29, hpr_g16_4_29⟩
  | 30 => exact ⟨ivs_g16_4_30, hpr_g16_4_30⟩
  | 31 => exact ⟨ivs_g16_4_31, hpr_g16_4_31⟩
  | 32 => exact ⟨ivs_g16_4_32, hpr_g16_4_32⟩
  | 33 => exact ⟨ivs_g16_4_33, hpr_g16_4_33⟩
  | 34 => exact ⟨ivs_g16_4_34, hpr_g16_4_34⟩
  | 35 => exact ⟨ivs_g16_4_35, hpr_g16_4_35⟩
  | 36 => exact ⟨ivs_g16_4_36, hpr_g16_4_36⟩
  | 37 => exact ⟨ivs_g16_4_37, hpr_g16_4_37⟩
  | 38 => exact ⟨ivs_g16_4_38, hpr_g16_4_38⟩
  | 39 => exact ⟨ivs_g16_4_39, hpr_g16_4_39⟩
  | 40 => exact ⟨ivs_g16_4_40, hpr_g16_4_40⟩
  | 41 => exact ⟨ivs_g16_4_41, hpr_g16_4_41⟩
  | 42 => exact ⟨ivs_g16_4_42, hpr_g16_4_42⟩
  | 43 => exact ⟨ivs_g16_4_43, hpr_g16_4_43⟩
  | 44 => exact ⟨ivs_g16_4_44, hpr_g16_4_44⟩
  | 45 => exact ⟨ivs_g16_4_45, hpr_g16_4_45⟩
  | 46 => exact ⟨ivs_g16_4_46, hpr_g16_4_46⟩
  | 47 => exact ⟨ivs_g16_4_47, hpr_g16_4_47⟩
  | 48 => exact ⟨ivs_g16_4_48, hpr_g16_4_48⟩
  | 49 => exact ⟨ivs_g16_4_49, hpr_g16_4_49⟩
  | 50 => exact ⟨ivs_g16_4_50, hpr_g16_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
