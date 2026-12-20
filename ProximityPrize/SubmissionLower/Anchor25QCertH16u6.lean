import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g16_6_5 := baseRank_72_37
private abbrev pT_g16_6_5 := tailRank_72_37
private theorem hpT_g16_6_5 : buildWUTables 72 37 = (pB_g16_6_5, pT_g16_6_5) := rank_eq_72_37
private abbrev pB_g16_6_7 := baseRank_52_25
private abbrev pT_g16_6_7 := tailRank_52_25
private theorem hpT_g16_6_7 : buildWUTables 52 25 = (pB_g16_6_7, pT_g16_6_7) := rank_eq_52_25
private abbrev pB_g16_6_15 := baseRank_49_23
private abbrev pT_g16_6_15 := tailRank_49_23
private theorem hpT_g16_6_15 : buildWUTables 49 23 = (pB_g16_6_15, pT_g16_6_15) := rank_eq_49_23
private abbrev pB_g16_6_17 := baseRank_53_25
private abbrev pT_g16_6_17 := tailRank_53_25
private theorem hpT_g16_6_17 : buildWUTables 53 25 = (pB_g16_6_17, pT_g16_6_17) := rank_eq_53_25
private abbrev pB_g16_6_36 := baseRank_84_41
private abbrev pT_g16_6_36 := tailRank_84_41
private theorem hpT_g16_6_36 : buildWUTables 84 41 = (pB_g16_6_36, pT_g16_6_36) := rank_eq_84_41
private abbrev pB_g16_6_39 := baseRank_47_22
private abbrev pT_g16_6_39 := tailRank_47_22
private theorem hpT_g16_6_39 : buildWUTables 47 22 = (pB_g16_6_39, pT_g16_6_39) := rank_eq_47_22
private abbrev pB_g16_6_51 := baseRank_77_37
private abbrev pT_g16_6_51 := tailRank_77_37
private theorem hpT_g16_6_51 : buildWUTables 77 37 = (pB_g16_6_51, pT_g16_6_51) := rank_eq_77_37
private abbrev pB_g16_6_55 := baseRank_55_25
private abbrev pT_g16_6_55 := tailRank_55_25
private theorem hpT_g16_6_55 : buildWUTables 55 25 = (pB_g16_6_55, pT_g16_6_55) := rank_eq_55_25
private abbrev pB_g16_6_56 := baseRank_42_19
private abbrev pT_g16_6_56 := tailRank_42_19
private theorem hpT_g16_6_56 : buildWUTables 42 19 = (pB_g16_6_56, pT_g16_6_56) := rank_eq_42_19
private abbrev pB_g16_6_70 := baseRank_106_50
private abbrev pT_g16_6_70 := tailRank_106_50
private theorem hpT_g16_6_70 : buildWUTables 106 50 = (pB_g16_6_70, pT_g16_6_70) := rank_eq_106_50
private abbrev pB_g16_6_85 := baseRank_59_28
private abbrev pT_g16_6_85 := tailRank_59_28
private theorem hpT_g16_6_85 : buildWUTables 59 28 = (pB_g16_6_85, pT_g16_6_85) := rank_eq_59_28
private def pTbl_g16_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g16_6_5, pT_g16_6_5)
  | 7 => (pB_g16_6_7, pT_g16_6_7)
  | 15 => (pB_g16_6_15, pT_g16_6_15)
  | 17 => (pB_g16_6_17, pT_g16_6_17)
  | 36 => (pB_g16_6_36, pT_g16_6_36)
  | 39 => (pB_g16_6_39, pT_g16_6_39)
  | 51 => (pB_g16_6_51, pT_g16_6_51)
  | 55 => (pB_g16_6_55, pT_g16_6_55)
  | 56 => (pB_g16_6_56, pT_g16_6_56)
  | 70 => (pB_g16_6_70, pT_g16_6_70)
  | 85 => (pB_g16_6_85, pT_g16_6_85)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g16_6_10_51 : statsWU 290 77 37 = (393395, 64412394, 19710448, 12687710104) := groupStats_290_77_37
private def ivs_g16_6_10 : List AQInterval := [⟨51, 247, 2, 1266117, 3982898, 51697517880, 50945112784, 0⟩, ⟨51, 219, 1, 3982899, 6950000, 118796822160, 118639541931, 0⟩]
private def mask_g16_6_10 (i : Nat) : Bool := (i == 51)
private def pSt_g16_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393395, 64412394, 19710448, 12687710104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_10 : checkProfileCanon true 10 16 6 ivs_g16_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_10) (mask := mask_g16_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_51.symm)
    (by intro i hi; unfold mask_g16_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_10_51.symm)
    (by decide +kernel)

private theorem hst_g16_6_11_51 : statsWU 289 77 37 = (391837, 63960574, 19630781, 12556682304) := groupStats_289_77_37
private def ivs_g16_6_11 : List AQInterval := [⟨51, 248, 2, 1397188, 4130080, 37249181317, 36552226229, 0⟩, ⟨51, 220, 1, 4130081, 6950000, 109934893695, 109772818435, 0⟩]
private def mask_g16_6_11 (i : Nat) : Bool := (i == 51)
private def pSt_g16_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391837, 63960574, 19630781, 12556682304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_11 : checkProfileCanon true 11 16 6 ivs_g16_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_11) (mask := mask_g16_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_51.symm)
    (by intro i hi; unfold mask_g16_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_11_51.symm)
    (by decide +kernel)

private theorem hst_g16_6_12_56 : statsWU 168 42 19 = (71040, 6693800, 1930920, 763272040) := groupStats_168_42_19
private def ivs_g16_6_12 : List AQInterval := [⟨56, 143, 1, 1528259, 2836656, 17349503387, 16984789630, 0⟩, ⟨56, 152, 1, 2836657, 4876459, 0, 0, 0⟩, ⟨56, 117, 0, 4876460, 6950000, 42523979189, 42620548920, 0⟩]
private def mask_g16_6_12 (i : Nat) : Bool := (i == 56)
private def pSt_g16_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (71040, 6693800, 1930920, 763272040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_12 : checkProfileCanon true 12 16 6 ivs_g16_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_12) (mask := mask_g16_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_56.symm)
    (by intro i hi; unfold mask_g16_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_12_56.symm)
    (by decide +kernel)

private theorem hst_g16_6_13_56 : statsWU 167 42 19 = (70560, 6613160, 1917610, 749724520) := groupStats_167_42_19
private def ivs_g16_6_13 : List AQInterval := [⟨56, 145, 1, 1659330, 3360358, 13133460938, 13009109744, 0⟩, ⟨56, 155, 1, 3360359, 4958980, 0, 0, 0⟩, ⟨56, 117, 0, 4958981, 6950000, 73797185435, 73843467780, 0⟩]
private def mask_g16_6_13 (i : Nat) : Bool := (i == 56)
private def pSt_g16_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70560, 6613160, 1917610, 749724520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_13 : checkProfileCanon true 13 16 6 ivs_g16_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_13) (mask := mask_g16_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_56.symm)
    (by intro i hi; unfold mask_g16_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_13_56.symm)
    (by decide +kernel)

private theorem hst_g16_6_14_56 : statsWU 166 42 19 = (70080, 6533000, 1904300, 736337800) := groupStats_166_42_19
private def ivs_g16_6_14 : List AQInterval := [⟨56, 146, 1, 1790401, 3580717, 10327357305, 10221224808, 0⟩, ⟨56, 155, 1, 3580718, 4879765, 0, 0, 0⟩, ⟨56, 120, 0, 4879766, 6950000, 76354275410, 76358019273, 0⟩]
private def mask_g16_6_14 (i : Nat) : Bool := (i == 56)
private def pSt_g16_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (70080, 6533000, 1904300, 736337800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_14 : checkProfileCanon true 14 16 6 ivs_g16_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_14) (mask := mask_g16_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_56.symm)
    (by intro i hi; unfold mask_g16_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_14_56.symm)
    (by decide +kernel)

private theorem hst_g16_6_15_56 : statsWU 165 42 19 = (69600, 6453320, 1890990, 723110920) := groupStats_165_42_19
private def ivs_g16_6_15 : List AQInterval := [⟨56, 147, 1, 1921472, 3751074, 7971898394, 7879809935, 0⟩, ⟨56, 156, 1, 3751075, 4795867, 0, 0, 0⟩, ⟨56, 125, 0, 4795868, 6950000, 86036891151, 86037836911, 0⟩]
private def mask_g16_6_15 (i : Nat) : Bool := (i == 56)
private def pSt_g16_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 56 => (69600, 6453320, 1890990, 723110920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_15 : checkProfileCanon true 15 16 6 ivs_g16_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_15) (mask := mask_g16_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_56.symm)
    (by intro i hi; unfold mask_g16_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_15_56.symm)
    (by decide +kernel)

private theorem hst_g16_6_16_51 : statsWU 284 77 37 = (384047, 61724844, 19232446, 11915012214) := groupStats_284_77_37
private def ivs_g16_6_16 : List AQInterval := [⟨51, 258, 2, 2052543, 4680483, 1095567697, 543933330, 0⟩, ⟨51, 223, 1, 4680484, 6950000, 122788942117, 122593384826, 0⟩]
private def mask_g16_6_16 (i : Nat) : Bool := (i == 51)
private def pSt_g16_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384047, 61724844, 19232446, 11915012214)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_16 : checkProfileCanon true 16 16 6 ivs_g16_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_16) (mask := mask_g16_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_51.symm)
    (by intro i hi; unfold mask_g16_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_16_51.symm)
    (by decide +kernel)

private theorem hst_g16_6_17_51 : statsWU 283 77 37 = (382489, 61282372, 19152779, 11789350166) := groupStats_283_77_37
private def ivs_g16_6_17 : List AQInterval := [⟨51, 260, 2, 2183614, 4665401, 0, 0, 0⟩, ⟨51, 224, 1, 4665402, 6950000, 135284170128, 135058053888, 0⟩]
private def mask_g16_6_17 (i : Nat) : Bool := (i == 51)
private def pSt_g16_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382489, 61282372, 19152779, 11789350166)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_17 : checkProfileCanon true 17 16 6 ivs_g16_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_17) (mask := mask_g16_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_51.symm)
    (by intro i hi; unfold mask_g16_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_17_51.symm)
    (by decide +kernel)

private theorem hst_g16_6_18_51 : statsWU 282 77 37 = (380931, 60841458, 19073112, 11664571504) := groupStats_282_77_37
private def ivs_g16_6_18 : List AQInterval := [⟨51, 261, 2, 2314685, 4556831, 0, 0, 0⟩, ⟨51, 226, 1, 4556832, 6950000, 159289632689, 158980758287, 0⟩]
private def mask_g16_6_18 (i : Nat) : Bool := (i == 51)
private def pSt_g16_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (380931, 60841458, 19073112, 11664571504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_18 : checkProfileCanon true 18 16 6 ivs_g16_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_18) (mask := mask_g16_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_51.symm)
    (by intro i hi; unfold mask_g16_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_18_51.symm)
    (by decide +kernel)

private theorem hst_g16_6_19_36 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) := groupStats_286_84_41
private def ivs_g16_6_19 : List AQInterval := [⟨36, 261, 2, 2445756, 4724523, 46513234299, 45577660527, 0⟩, ⟨36, 232, 1, 4724524, 6950000, 216482600843, 216055204196, 0⟩]
private def mask_g16_6_19 (i : Nat) : Bool := (i == 36)
private def pSt_g16_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452760, 73967894, 24704463, 14418504562)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_19 : checkProfileCanon true 19 16 6 ivs_g16_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_19) (mask := mask_g16_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_36.symm)
    (by intro i hi; unfold mask_g16_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_19_36.symm)
    (by decide +kernel)

private theorem hst_g16_6_20_36 : statsWU 285 84 41 = (450912, 73439366, 24601304, 14267345554) := groupStats_285_84_41
private def ivs_g16_6_20 : List AQInterval := [⟨36, 262, 2, 2576827, 4888145, 28677777897, 27954267004, 0⟩, ⟨36, 232, 1, 4888146, 6950000, 203729991660, 203323441433, 0⟩]
private def mask_g16_6_20 (i : Nat) : Bool := (i == 36)
private def pSt_g16_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450912, 73439366, 24601304, 14267345554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_20 : checkProfileCanon true 20 16 6 ivs_g16_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_20) (mask := mask_g16_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_36.symm)
    (by intro i hi; unfold mask_g16_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_20_36.symm)
    (by decide +kernel)

private theorem hst_g16_6_21_36 : statsWU 284 84 41 = (449064, 72912686, 24498145, 14117241754) := groupStats_284_84_41
private def ivs_g16_6_21 : List AQInterval := [⟨36, 264, 2, 2707898, 5034857, 17319982442, 16511848266, 0⟩, ⟨36, 232, 1, 5034858, 6950000, 198923591219, 198536085331, 0⟩]
private def mask_g16_6_21 (i : Nat) : Bool := (i == 36)
private def pSt_g16_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449064, 72912686, 24498145, 14117241754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_21 : checkProfileCanon true 21 16 6 ivs_g16_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_21) (mask := mask_g16_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_36.symm)
    (by intro i hi; unfold mask_g16_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_21_36.symm)
    (by decide +kernel)

private theorem hst_g16_6_22_36 : statsWU 283 84 41 = (447216, 72387854, 24394986, 13968189466) := groupStats_283_84_41
private def ivs_g16_6_22 : List AQInterval := [⟨36, 266, 2, 2838969, 5160162, 7393614243, 6666514540, 0⟩, ⟨36, 233, 1, 5160163, 6950000, 183844566464, 183462618334, 0⟩]
private def mask_g16_6_22 (i : Nat) : Bool := (i == 36)
private def pSt_g16_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447216, 72387854, 24394986, 13968189466)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_22 : checkProfileCanon true 22 16 6 ivs_g16_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_22) (mask := mask_g16_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_36.symm)
    (by intro i hi; unfold mask_g16_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_22_36.symm)
    (by decide +kernel)

private theorem hst_g16_6_23_36 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) := groupStats_282_84_41
private def ivs_g16_6_23 : List AQInterval := [⟨36, 269, 2, 2970040, 5250285, 3844576107, 3187540569, 0⟩, ⟨36, 233, 1, 5250286, 6950000, 204291593888, 203315138250, 0⟩]
private def mask_g16_6_23 (i : Nat) : Bool := (i == 36)
private def pSt_g16_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445368, 71864870, 24291827, 13820184994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_23 : checkProfileCanon true 23 16 6 ivs_g16_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_23) (mask := mask_g16_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_36.symm)
    (by intro i hi; unfold mask_g16_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_23_36.symm)
    (by decide +kernel)

private theorem hst_g16_6_24_36 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) := groupStats_281_84_41
private def ivs_g16_6_24 : List AQInterval := [⟨36, 271, 2, 3101111, 5247900, 0, 0, 0⟩, ⟨36, 236, 1, 5247901, 6950000, 201379492327, 200719324839, 0⟩]
private def mask_g16_6_24 (i : Nat) : Bool := (i == 36)
private def pSt_g16_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443520, 71343734, 24188668, 13673224642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_24 : checkProfileCanon true 24 16 6 ivs_g16_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_24) (mask := mask_g16_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_36.symm)
    (by intro i hi; unfold mask_g16_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_24_36.symm)
    (by decide +kernel)

private theorem hst_g16_6_25_5 : statsWU 259 72 37 = (306656, 45075694, 14357628, 7942809314) := groupStats_259_72_37
private theorem hst_g16_6_25_36 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) := groupStats_280_84_41
private def ivs_g16_6_25 : List AQInterval := [⟨36, 270, 2, 3232182, 5052088, 0, 0, 0⟩, ⟨5, 217, 1, 5052089, 6950000, 90600930393, 90237194142, 0⟩]
private def mask_g16_6_25 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g16_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (306656, 45075694, 14357628, 7942809314)
  | 36 => (441672, 70824446, 24085509, 13527304714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_25 : checkProfileCanon true 25 16 6 ivs_g16_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_25) (mask := mask_g16_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_6_5.symm | inr hi => subst hi; exact hpT_g16_6_36.symm)
    (by intro i hi; unfold mask_g16_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_6_25_5.symm | inr hi => subst hi; exact hst_g16_6_25_36.symm)
    (by decide +kernel)

private theorem hst_g16_6_26_36 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) := groupStats_279_84_41
private theorem hst_g16_6_26_55 : statsWU 184 55 25 = (126945, 13369525, 4507295, 1679077335) := groupStats_184_55_25
private def ivs_g16_6_26 : List AQInterval := [⟨36, 266, 2, 3363253, 4669228, 0, 0, 0⟩, ⟨55, 180, 1, 4669229, 6950000, 0, 0, 0⟩]
private def mask_g16_6_26 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g16_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439824, 70307006, 23982350, 13382421514)
  | 55 => (126945, 13369525, 4507295, 1679077335)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_26 : checkProfileCanon true 26 16 6 ivs_g16_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_26) (mask := mask_g16_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_6_36.symm | inr hi => subst hi; exact hpT_g16_6_55.symm)
    (by intro i hi; unfold mask_g16_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_6_26_36.symm | inr hi => subst hi; exact hst_g16_6_26_55.symm)
    (by decide +kernel)

private theorem hst_g16_6_27_39 : statsWU 190 47 22 = (100165, 10662639, 3056723, 1374237189) := groupStats_190_47_22
private def ivs_g16_6_27 : List AQInterval := [⟨39, 176, 1, 3494324, 6950000, 3832382127, 3731286566, 0⟩]
private def mask_g16_6_27 (i : Nat) : Bool := (i == 39)
private def pSt_g16_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (100165, 10662639, 3056723, 1374237189)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_27 : checkProfileCanon true 27 16 6 ivs_g16_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_27) (mask := mask_g16_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_39.symm)
    (by intro i hi; unfold mask_g16_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_27_39.symm)
    (by decide +kernel)

private theorem hst_g16_6_28_39 : statsWU 189 47 22 = (99567, 10549019, 3038116, 1352649389) := groupStats_189_47_22
private def ivs_g16_6_28 : List AQInterval := [⟨39, 176, 1, 3625395, 6950000, 2856130024, 2767625382, 0⟩]
private def mask_g16_6_28 (i : Nat) : Bool := (i == 39)
private def pSt_g16_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (99567, 10549019, 3038116, 1352649389)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_28 : checkProfileCanon true 28 16 6 ivs_g16_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_28) (mask := mask_g16_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_39.symm)
    (by intro i hi; unfold mask_g16_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_28_39.symm)
    (by decide +kernel)

private theorem hst_g16_6_29_39 : statsWU 188 47 22 = (98969, 10435997, 3019509, 1331288231) := groupStats_188_47_22
private def ivs_g16_6_29 : List AQInterval := [⟨39, 177, 1, 3756466, 6950000, 153183583, 64593588, 0⟩]
private def mask_g16_6_29 (i : Nat) : Bool := (i == 39)
private def pSt_g16_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98969, 10435997, 3019509, 1331288231)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_29 : checkProfileCanon true 29 16 6 ivs_g16_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_29) (mask := mask_g16_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_39.symm)
    (by intro i hi; unfold mask_g16_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_29_39.symm)
    (by decide +kernel)

private theorem hst_g16_6_30_39 : statsWU 187 47 22 = (98371, 10323573, 3000902, 1310152519) := groupStats_187_47_22
private def ivs_g16_6_30 : List AQInterval := [⟨39, 177, 1, 3887537, 6950000, 294899764, 189801311, 0⟩]
private def mask_g16_6_30 (i : Nat) : Bool := (i == 39)
private def pSt_g16_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (98371, 10323573, 3000902, 1310152519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_30 : checkProfileCanon true 30 16 6 ivs_g16_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_30) (mask := mask_g16_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_39.symm)
    (by intro i hi; unfold mask_g16_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_30_39.symm)
    (by decide +kernel)

private theorem hst_g16_6_31_39 : statsWU 186 47 22 = (97773, 10211747, 2982295, 1289241057) := groupStats_186_47_22
private def ivs_g16_6_31 : List AQInterval := [⟨39, 179, 1, 4018608, 6950000, 0, 0, 0⟩]
private def mask_g16_6_31 (i : Nat) : Bool := (i == 39)
private def pSt_g16_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (97773, 10211747, 2982295, 1289241057)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_31 : checkProfileCanon true 31 16 6 ivs_g16_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_31) (mask := mask_g16_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_39.symm)
    (by intro i hi; unfold mask_g16_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_31_39.symm)
    (by decide +kernel)

private theorem hst_g16_6_32_39 : statsWU 185 47 22 = (97175, 10100519, 2963688, 1268552649) := groupStats_185_47_22
private def ivs_g16_6_32 : List AQInterval := [⟨39, 183, 1, 4149679, 6950000, 0, 0, 0⟩]
private def mask_g16_6_32 (i : Nat) : Bool := (i == 39)
private def pSt_g16_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 39 => (97175, 10100519, 2963688, 1268552649)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_32 : checkProfileCanon true 32 16 6 ivs_g16_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_32) (mask := mask_g16_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_39.symm)
    (by intro i hi; unfold mask_g16_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_32_39.symm)
    (by decide +kernel)

private theorem hst_g16_6_33_15 : statsWU 190 49 23 = (107892, 11536236, 3430800, 1488587544) := groupStats_190_49_23
private def ivs_g16_6_33 : List AQInterval := [⟨15, 184, 1, 4280750, 6950000, 3427723464, 3307114502, 0⟩]
private def mask_g16_6_33 (i : Nat) : Bool := (i == 15)
private def pSt_g16_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (107892, 11536236, 3430800, 1488587544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_33 : checkProfileCanon true 33 16 6 ivs_g16_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_33) (mask := mask_g16_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_15.symm)
    (by intro i hi; unfold mask_g16_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_33_15.symm)
    (by decide +kernel)

private theorem hst_g16_6_34_15 : statsWU 189 49 23 = (107244, 11413116, 3409772, 1465194744) := groupStats_189_49_23
private def ivs_g16_6_34 : List AQInterval := [⟨15, 185, 1, 4411821, 6950000, 423516137, 330229870, 0⟩]
private def mask_g16_6_34 (i : Nat) : Bool := (i == 15)
private def pSt_g16_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (107244, 11413116, 3409772, 1465194744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_34 : checkProfileCanon true 34 16 6 ivs_g16_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_34) (mask := mask_g16_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_15.symm)
    (by intro i hi; unfold mask_g16_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_34_15.symm)
    (by decide +kernel)

private theorem hst_g16_6_35_15 : statsWU 188 49 23 = (106596, 11290644, 3388744, 1442047536) := groupStats_188_49_23
private def ivs_g16_6_35 : List AQInterval := [⟨15, 186, 1, 4542892, 6950000, 0, 0, 0⟩]
private def mask_g16_6_35 (i : Nat) : Bool := (i == 15)
private def pSt_g16_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (106596, 11290644, 3388744, 1442047536)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_35 : checkProfileCanon true 35 16 6 ivs_g16_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_35) (mask := mask_g16_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_15.symm)
    (by intro i hi; unfold mask_g16_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_35_15.symm)
    (by decide +kernel)

private theorem hst_g16_6_36_5 : statsWU 248 72 37 = (291597, 41250708, 13637238, 6971112280) := groupStats_248_72_37
private theorem hst_g16_6_36_15 : statsWU 187 49 23 = (105948, 11168820, 3367716, 1419144624) := groupStats_187_49_23
private def ivs_g16_6_36 : List AQInterval := [⟨15, 190, 1, 4673963, 5883775, 0, 0, 0⟩, ⟨5, 224, 1, 5883776, 6950000, 73304389631, 72892935116, 0⟩]
private def mask_g16_6_36 (i : Nat) : Bool := (i == 5) || ((i == 15))
private def pSt_g16_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (291597, 41250708, 13637238, 6971112280)
  | 15 => (105948, 11168820, 3367716, 1419144624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_36 : checkProfileCanon true 36 16 6 ivs_g16_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_36) (mask := mask_g16_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g16_6_5.symm | inr hi => subst hi; exact hpT_g16_6_15.symm)
    (by intro i hi; unfold mask_g16_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g16_6_36_5.symm | inr hi => subst hi; exact hst_g16_6_36_15.symm)
    (by decide +kernel)

private theorem hst_g16_6_37_7 : statsWU 180 52 25 = (112840, 11578294, 3802513, 1420769714) := groupStats_180_52_25
private def ivs_g16_6_37 : List AQInterval := [⟨7, 185, 1, 4805034, 6950000, 1609708272, 1504725926, 0⟩]
private def mask_g16_6_37 (i : Nat) : Bool := (i == 7)
private def pSt_g16_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (112840, 11578294, 3802513, 1420769714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_37 : checkProfileCanon true 37 16 6 ivs_g16_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_37) (mask := mask_g16_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_7.symm)
    (by intro i hi; unfold mask_g16_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_37_7.symm)
    (by decide +kernel)

private theorem hst_g16_6_38_17 : statsWU 201 53 25 = (132327, 15004600, 4552223, 2049343348) := groupStats_201_53_25
private def ivs_g16_6_38 : List AQInterval := [⟨17, 202, 1, 4936105, 6950000, 15844556080, 15371461052, 0⟩]
private def mask_g16_6_38 (i : Nat) : Bool := (i == 17)
private def pSt_g16_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (132327, 15004600, 4552223, 2049343348)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_38 : checkProfileCanon true 38 16 6 ivs_g16_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_38) (mask := mask_g16_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_17.symm)
    (by intro i hi; unfold mask_g16_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_38_17.symm)
    (by decide +kernel)

private theorem hst_g16_6_39_17 : statsWU 200 53 25 = (131573, 14853046, 4525742, 2018880994) := groupStats_200_53_25
private def ivs_g16_6_39 : List AQInterval := [⟨17, 202, 1, 5067176, 6950000, 12003826681, 11722609545, 0⟩]
private def mask_g16_6_39 (i : Nat) : Bool := (i == 17)
private def pSt_g16_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (131573, 14853046, 4525742, 2018880994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_39 : checkProfileCanon true 39 16 6 ivs_g16_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_39) (mask := mask_g16_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_17.symm)
    (by intro i hi; unfold mask_g16_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_39_17.symm)
    (by decide +kernel)

private theorem hst_g16_6_40_17 : statsWU 199 53 25 = (130819, 14702246, 4499261, 1988720994) := groupStats_199_53_25
private def ivs_g16_6_40 : List AQInterval := [⟨17, 203, 1, 5198247, 6950000, 7768167488, 7570787056, 0⟩]
private def mask_g16_6_40 (i : Nat) : Bool := (i == 17)
private def pSt_g16_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (130819, 14702246, 4499261, 1988720994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_40 : checkProfileCanon true 40 16 6 ivs_g16_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_40) (mask := mask_g16_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_17.symm)
    (by intro i hi; unfold mask_g16_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_40_17.symm)
    (by decide +kernel)

private theorem hst_g16_6_41_17 : statsWU 198 53 25 = (130065, 14552200, 4472780, 1958861840) := groupStats_198_53_25
private def ivs_g16_6_41 : List AQInterval := [⟨17, 204, 1, 5329318, 6950000, 4657764115, 4508066965, 0⟩]
private def mask_g16_6_41 (i : Nat) : Bool := (i == 17)
private def pSt_g16_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (130065, 14552200, 4472780, 1958861840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_41 : checkProfileCanon true 41 16 6 ivs_g16_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_41) (mask := mask_g16_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_17.symm)
    (by intro i hi; unfold mask_g16_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_41_17.symm)
    (by decide +kernel)

private theorem hst_g16_6_42_17 : statsWU 197 53 25 = (129311, 14402908, 4446299, 1929302024) := groupStats_197_53_25
private def ivs_g16_6_42 : List AQInterval := [⟨17, 205, 1, 5460389, 6950000, 2266812513, 2081189112, 0⟩]
private def mask_g16_6_42 (i : Nat) : Bool := (i == 17)
private def pSt_g16_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (129311, 14402908, 4446299, 1929302024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_42 : checkProfileCanon true 42 16 6 ivs_g16_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_42) (mask := mask_g16_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_17.symm)
    (by intro i hi; unfold mask_g16_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_42_17.symm)
    (by decide +kernel)

private theorem hst_g16_6_43_17 : statsWU 196 53 25 = (128557, 14254370, 4419818, 1900040038) := groupStats_196_53_25
private def ivs_g16_6_43 : List AQInterval := [⟨17, 206, 1, 5591460, 6950000, 1507835429, 1394993049, 0⟩]
private def mask_g16_6_43 (i : Nat) : Bool := (i == 17)
private def pSt_g16_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (128557, 14254370, 4419818, 1900040038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_43 : checkProfileCanon true 43 16 6 ivs_g16_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_43) (mask := mask_g16_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_17.symm)
    (by intro i hi; unfold mask_g16_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_43_17.symm)
    (by decide +kernel)

private theorem hst_g16_6_44_70 : statsWU 377 106 50 = (944775, 202418286, 65093272, 51913758330) := groupStats_377_106_50
private def ivs_g16_6_44 : List AQInterval := [⟨70, 362, 2, 5722531, 6950000, 90063144179, 87586165426, 0⟩]
private def mask_g16_6_44 (i : Nat) : Bool := (i == 70)
private def pSt_g16_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 70 => (944775, 202418286, 65093272, 51913758330)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_44 : checkProfileCanon true 44 16 6 ivs_g16_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_44) (mask := mask_g16_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_70.symm)
    (by intro i hi; unfold mask_g16_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_44_70.symm)
    (by decide +kernel)

private theorem hst_g16_6_45_70 : statsWU 376 106 50 = (941868, 201322347, 64888626, 51500589327) := groupStats_376_106_50
private def ivs_g16_6_45 : List AQInterval := [⟨70, 363, 2, 5853602, 6950000, 67463191800, 65553878657, 0⟩]
private def mask_g16_6_45 (i : Nat) : Bool := (i == 70)
private def pSt_g16_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 70 => (941868, 201322347, 64888626, 51500589327)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_45 : checkProfileCanon true 45 16 6 ivs_g16_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_45) (mask := mask_g16_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_70.symm)
    (by intro i hi; unfold mask_g16_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_45_70.symm)
    (by decide +kernel)

private theorem hst_g16_6_46_85 : statsWU 193 59 28 = (152656, 16910944, 5828594, 2229408176) := groupStats_193_59_28
private def ivs_g16_6_46 : List AQInterval := [⟨85, 208, 1, 5984673, 6950000, 10539650223, 10232628216, 0⟩]
private def mask_g16_6_46 (i : Nat) : Bool := (i == 85)
private def pSt_g16_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (152656, 16910944, 5828594, 2229408176)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_46 : checkProfileCanon true 46 16 6 ivs_g16_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_46) (mask := mask_g16_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_85.symm)
    (by intro i hi; unfold mask_g16_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_46_85.symm)
    (by decide +kernel)

private theorem hst_g16_6_47_85 : statsWU 192 59 28 = (151728, 16731840, 5792286, 2194841104) := groupStats_192_59_28
private def ivs_g16_6_47 : List AQInterval := [⟨85, 208, 1, 6115744, 6950000, 5601713367, 5403542265, 0⟩]
private def mask_g16_6_47 (i : Nat) : Bool := (i == 85)
private def pSt_g16_6_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (151728, 16731840, 5792286, 2194841104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_47 : checkProfileCanon true 47 16 6 ivs_g16_6_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_47) (mask := mask_g16_6_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_85.symm)
    (by intro i hi; unfold mask_g16_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_47_85.symm)
    (by decide +kernel)

private theorem hst_g16_6_48_85 : statsWU 191 59 28 = (150800, 16553664, 5755978, 2160631312) := groupStats_191_59_28
private def ivs_g16_6_48 : List AQInterval := [⟨85, 208, 1, 6246815, 6950000, 2606054369, 2464649906, 0⟩]
private def mask_g16_6_48 (i : Nat) : Bool := (i == 85)
private def pSt_g16_6_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (150800, 16553664, 5755978, 2160631312)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_48 : checkProfileCanon true 48 16 6 ivs_g16_6_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_48) (mask := mask_g16_6_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_85.symm)
    (by intro i hi; unfold mask_g16_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_48_85.symm)
    (by decide +kernel)

private theorem hst_g16_6_49_85 : statsWU 190 59 28 = (149872, 16376416, 5719670, 2126776944) := groupStats_190_59_28
private def ivs_g16_6_49 : List AQInterval := [⟨85, 209, 1, 6377886, 6950000, 0, 0, 0⟩]
private def mask_g16_6_49 (i : Nat) : Bool := (i == 85)
private def pSt_g16_6_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (149872, 16376416, 5719670, 2126776944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_49 : checkProfileCanon true 49 16 6 ivs_g16_6_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_49) (mask := mask_g16_6_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_85.symm)
    (by intro i hi; unfold mask_g16_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_49_85.symm)
    (by decide +kernel)

private theorem hst_g16_6_50_85 : statsWU 189 59 28 = (148944, 16200096, 5683362, 2093276144) := groupStats_189_59_28
private def ivs_g16_6_50 : List AQInterval := [⟨85, 210, 1, 6508957, 6950000, 0, 0, 0⟩]
private def mask_g16_6_50 (i : Nat) : Bool := (i == 85)
private def pSt_g16_6_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 85 => (148944, 16200096, 5683362, 2093276144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g16_6_50 : checkProfileCanon true 50 16 6 ivs_g16_6_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g16_6) (ySt := yStLit) (pSt := pSt_g16_6_50) (mask := mask_g16_6_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g16_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g16_6_85.symm)
    (by intro i hi; unfold mask_g16_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g16_6_50_85.symm)
    (by decide +kernel)

theorem groupHi_16_6_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 16 6 ivs = true := by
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
  | 10 => exact ⟨ivs_g16_6_10, hpr_g16_6_10⟩
  | 11 => exact ⟨ivs_g16_6_11, hpr_g16_6_11⟩
  | 12 => exact ⟨ivs_g16_6_12, hpr_g16_6_12⟩
  | 13 => exact ⟨ivs_g16_6_13, hpr_g16_6_13⟩
  | 14 => exact ⟨ivs_g16_6_14, hpr_g16_6_14⟩
  | 15 => exact ⟨ivs_g16_6_15, hpr_g16_6_15⟩
  | 16 => exact ⟨ivs_g16_6_16, hpr_g16_6_16⟩
  | 17 => exact ⟨ivs_g16_6_17, hpr_g16_6_17⟩
  | 18 => exact ⟨ivs_g16_6_18, hpr_g16_6_18⟩
  | 19 => exact ⟨ivs_g16_6_19, hpr_g16_6_19⟩
  | 20 => exact ⟨ivs_g16_6_20, hpr_g16_6_20⟩
  | 21 => exact ⟨ivs_g16_6_21, hpr_g16_6_21⟩
  | 22 => exact ⟨ivs_g16_6_22, hpr_g16_6_22⟩
  | 23 => exact ⟨ivs_g16_6_23, hpr_g16_6_23⟩
  | 24 => exact ⟨ivs_g16_6_24, hpr_g16_6_24⟩
  | 25 => exact ⟨ivs_g16_6_25, hpr_g16_6_25⟩
  | 26 => exact ⟨ivs_g16_6_26, hpr_g16_6_26⟩
  | 27 => exact ⟨ivs_g16_6_27, hpr_g16_6_27⟩
  | 28 => exact ⟨ivs_g16_6_28, hpr_g16_6_28⟩
  | 29 => exact ⟨ivs_g16_6_29, hpr_g16_6_29⟩
  | 30 => exact ⟨ivs_g16_6_30, hpr_g16_6_30⟩
  | 31 => exact ⟨ivs_g16_6_31, hpr_g16_6_31⟩
  | 32 => exact ⟨ivs_g16_6_32, hpr_g16_6_32⟩
  | 33 => exact ⟨ivs_g16_6_33, hpr_g16_6_33⟩
  | 34 => exact ⟨ivs_g16_6_34, hpr_g16_6_34⟩
  | 35 => exact ⟨ivs_g16_6_35, hpr_g16_6_35⟩
  | 36 => exact ⟨ivs_g16_6_36, hpr_g16_6_36⟩
  | 37 => exact ⟨ivs_g16_6_37, hpr_g16_6_37⟩
  | 38 => exact ⟨ivs_g16_6_38, hpr_g16_6_38⟩
  | 39 => exact ⟨ivs_g16_6_39, hpr_g16_6_39⟩
  | 40 => exact ⟨ivs_g16_6_40, hpr_g16_6_40⟩
  | 41 => exact ⟨ivs_g16_6_41, hpr_g16_6_41⟩
  | 42 => exact ⟨ivs_g16_6_42, hpr_g16_6_42⟩
  | 43 => exact ⟨ivs_g16_6_43, hpr_g16_6_43⟩
  | 44 => exact ⟨ivs_g16_6_44, hpr_g16_6_44⟩
  | 45 => exact ⟨ivs_g16_6_45, hpr_g16_6_45⟩
  | 46 => exact ⟨ivs_g16_6_46, hpr_g16_6_46⟩
  | 47 => exact ⟨ivs_g16_6_47, hpr_g16_6_47⟩
  | 48 => exact ⟨ivs_g16_6_48, hpr_g16_6_48⟩
  | 49 => exact ⟨ivs_g16_6_49, hpr_g16_6_49⟩
  | 50 => exact ⟨ivs_g16_6_50, hpr_g16_6_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
