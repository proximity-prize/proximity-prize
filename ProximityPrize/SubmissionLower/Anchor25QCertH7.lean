import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g9_2_2 := baseRank_62_29
private abbrev pT_g9_2_2 := tailRank_62_29
private theorem hpT_g9_2_2 : buildWUTables 62 29 = (pB_g9_2_2, pT_g9_2_2) := rank_eq_62_29
private abbrev pB_g9_2_8 := baseRank_79_41
private abbrev pT_g9_2_8 := tailRank_79_41
private theorem hpT_g9_2_8 : buildWUTables 79 41 = (pB_g9_2_8, pT_g9_2_8) := rank_eq_79_41
private abbrev pB_g9_2_12 := baseRank_91_45
private abbrev pT_g9_2_12 := tailRank_91_45
private theorem hpT_g9_2_12 : buildWUTables 91 45 = (pB_g9_2_12, pT_g9_2_12) := rank_eq_91_45
private abbrev pB_g9_2_13 := baseRank_84_41
private abbrev pT_g9_2_13 := tailRank_84_41
private theorem hpT_g9_2_13 : buildWUTables 84 41 = (pB_g9_2_13, pT_g9_2_13) := rank_eq_84_41
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g9_2_2, pT_g9_2_2)
  | 8 => (pB_g9_2_8, pT_g9_2_8)
  | 12 => (pB_g9_2_12, pT_g9_2_12)
  | 13 => (pB_g9_2_13, pT_g9_2_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_8 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_41
private def ivs_g9_2_7 : List AQInterval := [⟨8, 246, 4, 895132, 2398925, 1473320629, 702233807, 0⟩, ⟨8, 192, 0, 2398926, 4490000, 451785135794, 451762590581, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon true 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_7_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_8 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_41
private def ivs_g9_2_8 : List AQInterval := [⟨8, 245, 4, 1026203, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4490000, 138949090074, 138546075515, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon true 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_8 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_41
private def ivs_g9_2_9 : List AQInterval := [⟨8, 239, 4, 1157274, 1951652, 0, 0, 0⟩, ⟨8, 241, 3, 1951653, 3658645, 46823198426, 45976811131, 0⟩, ⟨8, 174, 0, 3658646, 4490000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon true 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_9_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_8 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_41
private def ivs_g9_2_10 : List AQInterval := [⟨8, 242, 4, 1288345, 1736838, 0, 0, 0⟩, ⟨8, 232, 3, 1736839, 2933352, 81364178109, 77929967548, 0⟩, ⟨8, 188, 0, 2933353, 4490000, 419877260723, 419867659405, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon true 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_10_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_13 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) := groupStats_289_84_41
private def ivs_g9_2_11 : List AQInterval := [⟨13, 268, 4, 1419416, 2873646, 1006331983, 88805917, 0⟩, ⟨13, 233, 2, 2873647, 4490000, 227908625955, 227536222010, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon true 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_11_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_13 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) := groupStats_288_84_41
private def ivs_g9_2_12 : List AQInterval := [⟨13, 269, 4, 1550487, 2786610, 0, 0, 0⟩, ⟨13, 236, 2, 2786611, 4490000, 336861000229, 336301694386, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456456, 75030494, 24910781, 14724002986)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon true 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_12_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_13 : statsWU 287 84 41 = (454608, 74498270, 24807622, 14570722474) := groupStats_287_84_41
private def ivs_g9_2_13 : List AQInterval := [⟨13, 264, 4, 1681558, 2541160, 0, 0, 0⟩, ⟨13, 263, 3, 2541161, 4230731, 105017632174, 103965057505, 0⟩, ⟨13, 186, 0, 4230732, 4490000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454608, 74498270, 24807622, 14570722474)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon true 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_13_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_13 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) := groupStats_286_84_41
private def ivs_g9_2_14 : List AQInterval := [⟨13, 265, 4, 1812629, 2275192, 0, 0, 0⟩, ⟨13, 253, 3, 2275193, 3497427, 171045376397, 169734972463, 0⟩, ⟨13, 217, 1, 3497428, 4490000, 614619272206, 614445191757, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (452760, 73967894, 24704463, 14418504562)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon true 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_14_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_12 : statsWU 290 91 45 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_45
private def ivs_g9_2_15 : List AQInterval := [⟨12, 281, 4, 1943700, 3150888, 0, 0, 0⟩, ⟨12, 243, 2, 3150889, 4490000, 462920974638, 460606557991, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 12)
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon true 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_12.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_15_12.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_8 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_41
private def ivs_g9_2_16 : List AQInterval := [⟨8, 248, 3, 2074771, 3568302, 60335889345, 58299899179, 0⟩, ⟨8, 224, 2, 3568303, 4490000, 18811860347, 18547049941, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon true 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_16_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_8 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_41
private def ivs_g9_2_17 : List AQInterval := [⟨8, 252, 3, 2205842, 3815399, 45125853049, 44293098840, 0⟩, ⟨8, 208, 1, 3815400, 4490000, 227549530486, 227382595927, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon true 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_17_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_8 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_41
private def ivs_g9_2_18 : List AQInterval := [⟨8, 255, 3, 2336913, 4002633, 30669173130, 29872613203, 0⟩, ⟨8, 207, 1, 4002634, 4490000, 226538472103, 226404256019, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon true 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_18_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_8 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_41
private def ivs_g9_2_19 : List AQInterval := [⟨8, 258, 3, 2467984, 4163044, 18752603616, 18064992108, 0⟩, ⟨8, 208, 1, 4163045, 4490000, 206796439571, 206654068556, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon true 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_19_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_8 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_41
private def ivs_g9_2_20 : List AQInterval := [⟨8, 261, 3, 2599055, 4303772, 8613848479, 7883070990, 0⟩, ⟨8, 208, 1, 4303773, 4490000, 214120208653, 214009400019, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon true 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_20_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_8 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_41
private def ivs_g9_2_21 : List AQInterval := [⟨8, 264, 3, 2730126, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4490000, 198952914168, 198792871534, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon true 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_21_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_8 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_41
private def ivs_g9_2_22 : List AQInterval := [⟨8, 268, 3, 2861197, 4425425, 992569201, 408668527, 0⟩, ⟨8, 214, 1, 4425426, 4490000, 225870978847, 225578216907, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon true 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_22_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_8 : statsWU 261 79 41 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_41
private def ivs_g9_2_23 : List AQInterval := [⟨8, 265, 3, 2992268, 4167294, 0, 0, 0⟩, ⟨8, 229, 2, 4167295, 4490000, 12236204645, 11981478495, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 8)
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon true 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_8.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_23_8.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_13 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g9_2_24 : List AQInterval := [⟨13, 273, 3, 3123339, 4490000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon true 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_24_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_13 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private def ivs_g9_2_25 : List AQInterval := [⟨13, 274, 3, 3254410, 4490000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 13)
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon true 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_13.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_25_13.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_2 : statsWU 184 62 29 = (157080, 16798805, 6280320, 2120360105) := groupStats_184_62_29
private def ivs_g9_2_26 : List AQInterval := [⟨2, 194, 2, 3385481, 4477046, 24907731128, 24664381533, 0⟩, ⟨2, 192, 2, 4477047, 4490000, 0, 0, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (157080, 16798805, 6280320, 2120360105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon true 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_2 : statsWU 183 62 29 = (156060, 16611125, 6238405, 2085826985) := groupStats_183_62_29
private def ivs_g9_2_27 : List AQInterval := [⟨2, 193, 2, 3516552, 4490000, 3132826620, 2948761713, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156060, 16611125, 6238405, 2085826985)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon true 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_2 : statsWU 182 62 29 = (155040, 16424465, 6196490, 2051668205) := groupStats_182_62_29
private def ivs_g9_2_28 : List AQInterval := [⟨2, 194, 2, 3647623, 4490000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155040, 16424465, 6196490, 2051668205)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon true 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_28_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_29_2 : statsWU 181 62 29 = (154020, 16238825, 6154575, 2017881725) := groupStats_181_62_29
private def ivs_g9_2_29 : List AQInterval := [⟨2, 195, 2, 3778694, 4490000, 0, 0, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154020, 16238825, 6154575, 2017881725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_29 : checkProfileCanon true 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_29_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_30_2 : statsWU 180 62 29 = (153000, 16054205, 6112660, 1984465505) := groupStats_180_62_29
private def ivs_g9_2_30 : List AQInterval := [⟨2, 197, 2, 3909765, 4490000, 0, 0, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 2)
private def pSt_g9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (153000, 16054205, 6112660, 1984465505)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_30 : checkProfileCanon true 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_2.symm)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_30_2.symm)
    (by decide +kernel)

private theorem hst_g9_2_31_12 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_45
private def ivs_g9_2_31 : List AQInterval := [⟨12, 283, 3, 4040836, 4490000, 0, 0, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 12)
private def pSt_g9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_31 : checkProfileCanon true 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_12.symm)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_31_12.symm)
    (by decide +kernel)

private theorem hst_g9_2_32_12 : statsWU 273 91 45 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_45
private def ivs_g9_2_32 : List AQInterval := [⟨12, 288, 3, 4171907, 4490000, 0, 0, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 12)
private def pSt_g9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (494017, 78282777, 29109168, 14642937373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_32 : checkProfileCanon true 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_12.symm)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_32_12.symm)
    (by decide +kernel)

theorem groupHi_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g9_2_7, hpr_g9_2_7⟩
  | 8 => exact ⟨ivs_g9_2_8, hpr_g9_2_8⟩
  | 9 => exact ⟨ivs_g9_2_9, hpr_g9_2_9⟩
  | 10 => exact ⟨ivs_g9_2_10, hpr_g9_2_10⟩
  | 11 => exact ⟨ivs_g9_2_11, hpr_g9_2_11⟩
  | 12 => exact ⟨ivs_g9_2_12, hpr_g9_2_12⟩
  | 13 => exact ⟨ivs_g9_2_13, hpr_g9_2_13⟩
  | 14 => exact ⟨ivs_g9_2_14, hpr_g9_2_14⟩
  | 15 => exact ⟨ivs_g9_2_15, hpr_g9_2_15⟩
  | 16 => exact ⟨ivs_g9_2_16, hpr_g9_2_16⟩
  | 17 => exact ⟨ivs_g9_2_17, hpr_g9_2_17⟩
  | 18 => exact ⟨ivs_g9_2_18, hpr_g9_2_18⟩
  | 19 => exact ⟨ivs_g9_2_19, hpr_g9_2_19⟩
  | 20 => exact ⟨ivs_g9_2_20, hpr_g9_2_20⟩
  | 21 => exact ⟨ivs_g9_2_21, hpr_g9_2_21⟩
  | 22 => exact ⟨ivs_g9_2_22, hpr_g9_2_22⟩
  | 23 => exact ⟨ivs_g9_2_23, hpr_g9_2_23⟩
  | 24 => exact ⟨ivs_g9_2_24, hpr_g9_2_24⟩
  | 25 => exact ⟨ivs_g9_2_25, hpr_g9_2_25⟩
  | 26 => exact ⟨ivs_g9_2_26, hpr_g9_2_26⟩
  | 27 => exact ⟨ivs_g9_2_27, hpr_g9_2_27⟩
  | 28 => exact ⟨ivs_g9_2_28, hpr_g9_2_28⟩
  | 29 => exact ⟨ivs_g9_2_29, hpr_g9_2_29⟩
  | 30 => exact ⟨ivs_g9_2_30, hpr_g9_2_30⟩
  | 31 => exact ⟨ivs_g9_2_31, hpr_g9_2_31⟩
  | 32 => exact ⟨ivs_g9_2_32, hpr_g9_2_32⟩
  | _ + 33 => omega

private abbrev pB_g6_3_0 := baseRank_52_22
private abbrev pT_g6_3_0 := tailRank_52_22
private theorem hpT_g6_3_0 : buildWUTables 52 22 = (pB_g6_3_0, pT_g6_3_0) := rank_eq_52_22
private abbrev pB_g6_3_8 := baseRank_82_40
private abbrev pT_g6_3_8 := tailRank_82_40
private theorem hpT_g6_3_8 : buildWUTables 82 40 = (pB_g6_3_8, pT_g6_3_8) := rank_eq_82_40
private abbrev pB_g6_3_12 := baseRank_94_44
private abbrev pT_g6_3_12 := tailRank_94_44
private theorem hpT_g6_3_12 : buildWUTables 94 44 = (pB_g6_3_12, pT_g6_3_12) := rank_eq_94_44
private abbrev pB_g6_3_13 := baseRank_87_40
private abbrev pT_g6_3_13 := tailRank_87_40
private theorem hpT_g6_3_13 : buildWUTables 87 40 = (pB_g6_3_13, pT_g6_3_13) := rank_eq_87_40
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 8 => (pB_g6_3_8, pT_g6_3_8)
  | 12 => (pB_g6_3_12, pT_g6_3_12)
  | 13 => (pB_g6_3_13, pT_g6_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_8 : statsWU 281 82 40 = (424883, 68147002, 22632861, 13048833922) := groupStats_281_82_40
private def ivs_g6_3_3 : List AQInterval := [⟨8, 230, 7, 382029, 741697, 0, 0, 0⟩, ⟨8, 238, 6, 741698, 1589235, 29673126451, 28031870142, 0⟩, ⟨8, 180, 0, 1589236, 4490000, 192557572338, 195776145262, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (424883, 68147002, 22632861, 13048833922)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon true 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_3_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_8 : statsWU 280 82 40 = (423120, 67651599, 22536798, 12909625679) := groupStats_280_82_40
private def ivs_g6_3_4 : List AQInterval := [⟨8, 237, 6, 513100, 1419537, 58262518396, 56416735239, 0⟩, ⟨8, 211, 2, 1419538, 3873732, 305012941491, 304545598736, 0⟩, ⟨8, 174, 0, 3873733, 4490000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423120, 67651599, 22536798, 12909625679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon true 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_4_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_8 : statsWU 279 82 40 = (421357, 67157959, 22440735, 12771406479) := groupStats_279_82_40
private def ivs_g6_3_5 : List AQInterval := [⟨8, 243, 6, 644171, 1594828, 33593160039, 32135937317, 0⟩, ⟨8, 214, 2, 1594829, 4198469, 287687704813, 287294784468, 0⟩, ⟨8, 174, 0, 4198470, 4490000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421357, 67157959, 22440735, 12771406479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon true 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_5_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_8 : statsWU 278 82 40 = (419594, 66666082, 22344672, 12634172796) := groupStats_278_82_40
private def ivs_g6_3_6 : List AQInterval := [⟨8, 247, 6, 775242, 1733024, 5743622526, 4555252555, 0⟩, ⟨8, 215, 2, 1733025, 4231514, 281573343660, 281114338833, 0⟩, ⟨8, 174, 0, 4231515, 4490000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419594, 66666082, 22344672, 12634172796)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon true 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_8 : statsWU 277 82 40 = (417831, 66175968, 22248609, 12497921104) := groupStats_277_82_40
private def ivs_g6_3_7 : List AQInterval := [⟨8, 250, 6, 906313, 1700101, 0, 0, 0⟩, ⟨8, 242, 4, 1700102, 2901098, 83398278467, 82320300918, 0⟩, ⟨8, 174, 0, 2901099, 4490000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417831, 66175968, 22248609, 12497921104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon true 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_8 : statsWU 276 82 40 = (416068, 65687617, 22152546, 12362647877) := groupStats_276_82_40
private def ivs_g6_3_8 : List AQInterval := [⟨8, 248, 6, 1037384, 1312947, 0, 0, 0⟩, ⟨8, 246, 5, 1312948, 2197025, 54254783237, 52337881978, 0⟩, ⟨8, 187, 0, 2197026, 4490000, 457372984159, 457407715698, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416068, 65687617, 22152546, 12362647877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon true 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_13 : statsWU 291 87 40 = (489048, 81466672, 27548556, 16168448072) := groupStats_291_87_40
private def ivs_g6_3_9 : List AQInterval := [⟨13, 269, 6, 1168455, 1904250, 0, 0, 0⟩, ⟨13, 257, 4, 1904251, 2952875, 232870871356, 231385219549, 0⟩, ⟨13, 186, 0, 2952876, 4490000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 13)
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (489048, 81466672, 27548556, 16168448072)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon true 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_13.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_9_13.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_8 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) := groupStats_274_82_40
private def ivs_g6_3_10 : List AQInterval := [⟨8, 250, 5, 1299526, 2177610, 59889799768, 58044384873, 0⟩, ⟨8, 235, 3, 2177611, 3606828, 145580925905, 144842324992, 0⟩, ⟨8, 174, 0, 3606829, 4490000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412542, 64716204, 21960420, 12095022714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon true 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_8 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) := groupStats_273_82_40
private def ivs_g6_3_11 : List AQInterval := [⟨8, 256, 5, 1430597, 2399594, 36559473963, 35239807603, 0⟩, ⟨8, 219, 2, 2399595, 4243757, 256773299254, 256013351962, 0⟩, ⟨8, 174, 0, 4243758, 4490000, 0, 0, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410779, 64233142, 21864357, 11962663726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon true 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_11_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_8 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) := groupStats_272_82_40
private def ivs_g6_3_12 : List AQInterval := [⟨8, 261, 5, 1561668, 2566170, 16701236244, 15696677426, 0⟩, ⟨8, 220, 2, 2566171, 4490000, 213820892707, 213380133087, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (409016, 63751843, 21768294, 11831269099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon true 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_12_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_8 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) := groupStats_271_82_40
private def ivs_g6_3_13 : List AQInterval := [⟨8, 265, 5, 1692739, 2672669, 0, 0, 0⟩, ⟨8, 221, 2, 2672670, 4434225, 229737231032, 229167809493, 0⟩, ⟨8, 174, 0, 4434226, 4490000, 0, 0, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (407253, 63272307, 21672231, 11700835307)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon true 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_13_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_8 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private def ivs_g6_3_14 : List AQInterval := [⟨8, 262, 5, 1823810, 2266457, 0, 0, 0⟩, ⟨8, 258, 4, 2266458, 3438997, 44952514671, 43978747961, 0⟩, ⟨8, 177, 0, 3438998, 4490000, 409288070310, 409860804365, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (405490, 62794534, 21576168, 11571358824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon true 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_14_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_13 : statsWU 285 87 40 = (477240, 78060064, 26867628, 15185607224) := groupStats_285_87_40
private def ivs_g6_3_15 : List AQInterval := [⟨13, 284, 5, 1954881, 2921597, 3432034019, 2249932812, 0⟩, ⟨13, 262, 3, 2921598, 4461325, 261046783252, 260013152261, 0⟩, ⟨13, 186, 0, 4461326, 4490000, 0, 0, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 13)
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (477240, 78060064, 26867628, 15185607224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon true 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_13.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_15_13.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_13 : statsWU 284 87 40 = (475272, 77499184, 26754140, 15025756424) := groupStats_284_87_40
private def ivs_g6_3_16 : List AQInterval := [⟨13, 283, 5, 2085952, 2784419, 0, 0, 0⟩, ⟨13, 283, 4, 2784420, 4071133, 30524855014, 29394049626, 0⟩, ⟨13, 186, 0, 4071134, 4490000, 0, 0, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 13)
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (475272, 77499184, 26754140, 15025756424)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon true 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_13.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_16_13.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_12 : statsWU 288 94 44 = (555390, 92585655, 33764010, 18251480925) := groupStats_288_94_44
private def ivs_g6_3_17 : List AQInterval := [⟨12, 295, 5, 2217023, 3234078, 3484157039, 1769161233, 0⟩, ⟨12, 263, 3, 3234079, 4490000, 71246927991, 70574200475, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 12)
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (555390, 92585655, 33764010, 18251480925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon true 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_12.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_17_12.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_12 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) := groupStats_287_94_44
private def ivs_g6_3_18 : List AQInterval := [⟨12, 301, 5, 2348094, 3262002, 440919181, 0, 0⟩, ⟨12, 264, 3, 3262003, 4490000, 97455773078, 96732120471, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 12)
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (553095, 91924695, 33620835, 18061124445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon true 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_12.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_18_12.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_8 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) := groupStats_265_82_40
private def ivs_g6_3_19 : List AQInterval := [⟨8, 266, 4, 2479165, 3553597, 33902330245, 32877901262, 0⟩, ⟨8, 224, 2, 3553598, 4490000, 146615225407, 146161860775, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon true 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_19_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_8 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private def ivs_g6_3_20 : List AQInterval := [⟨8, 271, 4, 2610236, 3748704, 19867945142, 18419024116, 0⟩, ⟨8, 225, 2, 3748705, 4490000, 117195493897, 116861651822, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon true 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_20_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_8 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g6_3_21 : List AQInterval := [⟨8, 275, 4, 2741307, 3902647, 5373705232, 4470819262, 0⟩, ⟨8, 225, 2, 3902648, 4490000, 125489295167, 125129373019, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon true 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_21_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_8 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g6_3_22 : List AQInterval := [⟨8, 279, 4, 2872378, 3978446, 0, 0, 0⟩, ⟨8, 227, 2, 3978447, 4490000, 107457782599, 107084623248, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon true 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_22_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_8 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) := groupStats_261_82_40
private def ivs_g6_3_23 : List AQInterval := [⟨8, 277, 4, 3003449, 3760461, 0, 0, 0⟩, ⟨8, 252, 3, 3760462, 4490000, 0, 0, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389623, 58573912, 20711601, 10448567592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon true 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_23_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_13 : statsWU 276 87 40 = (459528, 73082992, 25846236, 13786931912) := groupStats_276_87_40
private def ivs_g6_3_24 : List AQInterval := [⟨13, 297, 4, 3134520, 4302101, 867223705, 0, 0⟩, ⟨13, 243, 2, 4302102, 4490000, 291276096790, 290802746464, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 13)
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (459528, 73082992, 25846236, 13786931912)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon true 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_13.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_24_13.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_13 : statsWU 275 87 40 = (457560, 72539824, 25732748, 13637017544) := groupStats_275_87_40
private def ivs_g6_3_25 : List AQInterval := [⟨13, 301, 4, 3265591, 4323279, 0, 0, 0⟩, ⟨13, 245, 2, 4323280, 4490000, 303333269581, 302755846830, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 13)
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457560, 72539824, 25732748, 13637017544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon true 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_13.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_25_13.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_0 : statsWU 154 52 22 = (91977, 8233724, 3053641, 870300634) := groupStats_154_52_22
private def ivs_g6_3_26 : List AQInterval := [⟨0, 170, 2, 3396662, 4413780, 9930556531, 9823311421, 0⟩, ⟨0, 144, 1, 4413781, 4490000, 58212499424, 58149102047, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91977, 8233724, 3053641, 870300634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon true 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_0 : statsWU 153 52 22 = (91264, 8123922, 3029284, 853391126) := groupStats_153_52_22
private def ivs_g6_3_27 : List AQInterval := [⟨0, 171, 2, 3527733, 4490000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (91264, 8123922, 3029284, 853391126)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon true 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_0 : statsWU 152 52 22 = (90551, 8014833, 3004927, 836700509) := groupStats_152_52_22
private def ivs_g6_3_28 : List AQInterval := [⟨0, 172, 2, 3658804, 4490000, 0, 0, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (90551, 8014833, 3004927, 836700509)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon true 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_29_8 : statsWU 255 82 40 = (379045, 55839499, 20135223, 9741690979) := groupStats_255_82_40
private def ivs_g6_3_29 : List AQInterval := [⟨8, 263, 3, 3789875, 4490000, 42276116194, 41322119671, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (379045, 55839499, 20135223, 9741690979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_29 : checkProfileCanon true 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_29_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_30_8 : statsWU 254 82 40 = (377282, 55389934, 20039160, 9627051904) := groupStats_254_82_40
private def ivs_g6_3_30 : List AQInterval := [⟨8, 262, 3, 3920946, 4490000, 20318087408, 19665297662, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (377282, 55389934, 20039160, 9627051904)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon true 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_30_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_8 : statsWU 253 82 40 = (375519, 54942132, 19943097, 9513310196) := groupStats_253_82_40
private def ivs_g6_3_31 : List AQInterval := [⟨8, 262, 3, 4052017, 4490000, 15336551344, 14555198822, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (375519, 54942132, 19943097, 9513310196)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_31 : checkProfileCanon true 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_31_8.symm)
    (by decide +kernel)

private theorem hst_g6_3_32_8 : statsWU 252 82 40 = (373756, 54496093, 19847034, 9400462329) := groupStats_252_82_40
private def ivs_g6_3_32 : List AQInterval := [⟨8, 263, 3, 4183088, 4490000, 1029884965, 644974391, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 8)
private def pSt_g6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373756, 54496093, 19847034, 9400462329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_32 : checkProfileCanon true 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_8.symm)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_32_8.symm)
    (by decide +kernel)

theorem groupHi_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, hpr_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, hpr_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, hpr_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, hpr_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, hpr_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, hpr_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, hpr_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, hpr_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, hpr_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, hpr_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, hpr_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, hpr_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, hpr_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, hpr_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, hpr_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, hpr_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, hpr_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, hpr_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, hpr_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, hpr_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, hpr_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, hpr_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, hpr_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, hpr_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, hpr_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, hpr_g6_3_28⟩
  | 29 => exact ⟨ivs_g6_3_29, hpr_g6_3_29⟩
  | 30 => exact ⟨ivs_g6_3_30, hpr_g6_3_30⟩
  | 31 => exact ⟨ivs_g6_3_31, hpr_g6_3_31⟩
  | 32 => exact ⟨ivs_g6_3_32, hpr_g6_3_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
