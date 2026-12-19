import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g9_4_0 := baseRank_49_21
private abbrev pT_g9_4_0 := tailRank_49_21
private theorem hpT_g9_4_0 : buildWUTables 49 21 = (pB_g9_4_0, pT_g9_4_0) := rank_eq_49_21
private abbrev pB_g9_4_2 := baseRank_62_27
private abbrev pT_g9_4_2 := tailRank_62_27
private theorem hpT_g9_4_2 : buildWUTables 62 27 = (pB_g9_4_2, pT_g9_4_2) := rank_eq_62_27
private abbrev pB_g9_4_8 := baseRank_79_39
private abbrev pT_g9_4_8 := tailRank_79_39
private theorem hpT_g9_4_8 : buildWUTables 79 39 = (pB_g9_4_8, pT_g9_4_8) := rank_eq_79_39
private abbrev pB_g9_4_12 := baseRank_91_43
private abbrev pT_g9_4_12 := tailRank_91_43
private theorem hpT_g9_4_12 : buildWUTables 91 43 = (pB_g9_4_12, pT_g9_4_12) := rank_eq_91_43
private abbrev pB_g9_4_13 := baseRank_84_39
private abbrev pT_g9_4_13 := tailRank_84_39
private theorem hpT_g9_4_13 : buildWUTables 84 39 = (pB_g9_4_13, pT_g9_4_13) := rank_eq_84_39
private def pTbl_g9_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_4_0, pT_g9_4_0)
  | 2 => (pB_g9_4_2, pT_g9_4_2)
  | 8 => (pB_g9_4_8, pT_g9_4_8)
  | 12 => (pB_g9_4_12, pT_g9_4_12)
  | 13 => (pB_g9_4_13, pT_g9_4_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_4_5_8 : statsWU 279 79 39 = (394420, 62587320, 20258920, 11886315740) := groupStats_279_79_39
private def ivs_g9_4_5 : List AQInterval := [⟨8, 238, 4, 632990, 2209628, 18968318282, 18077097601, 0⟩, ⟨8, 185, 0, 2209629, 4490000, 408594074325, 408675137105, 0⟩]
private def mask_g9_4_5 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (394420, 62587320, 20258920, 11886315740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_5 : checkProfileCanon true 5 9 4 ivs_g9_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_5) (mask := mask_g9_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_5_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_6_8 : statsWU 278 79 39 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_39
private def ivs_g9_4_6 : List AQInterval := [⟨8, 241, 4, 764061, 2336762, 3402093902, 2614478910, 0⟩, ⟨8, 186, 0, 2336763, 4490000, 419106307822, 419147580565, 0⟩]
private def mask_g9_4_6 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_6 : checkProfileCanon true 6 9 4 ivs_g9_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_6) (mask := mask_g9_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_6_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_7_8 : statsWU 277 79 39 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_39
private def ivs_g9_4_7 : List AQInterval := [⟨8, 246, 4, 895132, 2398925, 1473320629, 702233807, 0⟩, ⟨8, 192, 0, 2398926, 4490000, 451785135794, 451762590581, 0⟩]
private def mask_g9_4_7 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_7 : checkProfileCanon true 7 9 4 ivs_g9_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_7) (mask := mask_g9_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_7_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_8_8 : statsWU 276 79 39 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_39
private def ivs_g9_4_8 : List AQInterval := [⟨8, 245, 4, 1026203, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4490000, 138949090074, 138546075515, 0⟩]
private def mask_g9_4_8 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_8 : checkProfileCanon true 8 9 4 ivs_g9_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_8) (mask := mask_g9_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_8_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_9_8 : statsWU 275 79 39 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_39
private def ivs_g9_4_9 : List AQInterval := [⟨8, 239, 4, 1157274, 1951652, 0, 0, 0⟩, ⟨8, 241, 3, 1951653, 3658645, 46823198426, 45976811131, 0⟩, ⟨8, 174, 0, 3658646, 4490000, 0, 0, 0⟩]
private def mask_g9_4_9 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_9 : checkProfileCanon true 9 9 4 ivs_g9_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_9) (mask := mask_g9_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_9_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_10_8 : statsWU 274 79 39 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_39
private def ivs_g9_4_10 : List AQInterval := [⟨8, 242, 4, 1288345, 1736838, 0, 0, 0⟩, ⟨8, 232, 3, 1736839, 2933352, 81364178109, 77929967548, 0⟩, ⟨8, 188, 0, 2933353, 4490000, 419877260723, 419867659405, 0⟩]
private def mask_g9_4_10 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_10 : checkProfileCanon true 10 9 4 ivs_g9_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_10) (mask := mask_g9_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_10_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_11_13 : statsWU 289 84 39 = (456320, 75236220, 24850520, 14813839540) := groupStats_289_84_39
private def ivs_g9_4_11 : List AQInterval := [⟨13, 266, 4, 1419416, 2649353, 0, 0, 0⟩, ⟨13, 236, 2, 2649354, 4490000, 348293080361, 347788196491, 0⟩]
private def mask_g9_4_11 (i : Nat) : Bool := (i == 13)
private def pSt_g9_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456320, 75236220, 24850520, 14813839540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_11 : checkProfileCanon true 11 9 4 ivs_g9_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_11) (mask := mask_g9_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_13.symm)
    (by intro i hi; unfold mask_g9_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_11_13.symm)
    (by decide +kernel)

private theorem hst_g9_4_12_13 : statsWU 288 84 39 = (454480, 74704460, 24748020, 14660160900) := groupStats_288_84_39
private def ivs_g9_4_12 : List AQInterval := [⟨13, 260, 4, 1550487, 2396439, 0, 0, 0⟩, ⟨13, 260, 3, 2396440, 4077143, 94847037254, 93995543351, 0⟩, ⟨13, 186, 0, 4077144, 4490000, 0, 0, 0⟩]
private def mask_g9_4_12 (i : Nat) : Bool := (i == 13)
private def pSt_g9_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454480, 74704460, 24748020, 14660160900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_12 : checkProfileCanon true 12 9 4 ivs_g9_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_12) (mask := mask_g9_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_13.symm)
    (by intro i hi; unfold mask_g9_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_12_13.symm)
    (by decide +kernel)

private theorem hst_g9_4_13_13 : statsWU 287 84 39 = (452640, 74174540, 24645520, 14507543940) := groupStats_287_84_39
private def ivs_g9_4_13 : List AQInterval := [⟨13, 263, 4, 1681558, 2145008, 0, 0, 0⟩, ⟨13, 251, 3, 2145009, 3355952, 178731790454, 177080044836, 0⟩, ⟨13, 216, 1, 3355953, 4490000, 619420545831, 619256527215, 0⟩]
private def mask_g9_4_13 (i : Nat) : Bool := (i == 13)
private def pSt_g9_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (452640, 74174540, 24645520, 14507543940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_13 : checkProfileCanon true 13 9 4 ivs_g9_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_13) (mask := mask_g9_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_13.symm)
    (by intro i hi; unfold mask_g9_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_13_13.symm)
    (by decide +kernel)

private theorem hst_g9_4_14_0 : statsWU 166 49 21 = (90915, 8624484, 2859318, 976981522) := groupStats_166_49_21
private def ivs_g9_4_14 : List AQInterval := [⟨0, 156, 2, 1812629, 2735426, 14427421887, 14280237876, 0⟩, ⟨0, 163, 2, 2735427, 3379103, 0, 0, 0⟩, ⟨0, 138, 1, 3379104, 4490000, 49869989893, 49828838190, 0⟩]
private def mask_g9_4_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (90915, 8624484, 2859318, 976981522)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_14 : checkProfileCanon true 14 9 4 ivs_g9_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_14) (mask := mask_g9_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_15_0 : statsWU 165 49 21 = (90277, 8518576, 2838759, 959400794) := groupStats_165_49_21
private def ivs_g9_4_15 : List AQInterval := [⟨0, 157, 2, 1943700, 2926810, 4173127237, 4065120782, 0⟩, ⟨0, 163, 2, 2926811, 3253940, 0, 0, 0⟩, ⟨0, 141, 1, 3253941, 4490000, 68871777347, 68797154755, 0⟩]
private def mask_g9_4_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (90277, 8518576, 2838759, 959400794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_15 : checkProfileCanon true 15 9 4 ivs_g9_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_15) (mask := mask_g9_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_0.symm)
    (by intro i hi; unfold mask_g9_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_4_16_8 : statsWU 268 79 39 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_39
private def ivs_g9_4_16 : List AQInterval := [⟨8, 248, 3, 2074771, 3568302, 60335889345, 58299899179, 0⟩, ⟨8, 224, 2, 3568303, 4490000, 18811860347, 18547049941, 0⟩]
private def mask_g9_4_16 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_16 : checkProfileCanon true 16 9 4 ivs_g9_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_16) (mask := mask_g9_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_16_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_17_8 : statsWU 267 79 39 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_39
private def ivs_g9_4_17 : List AQInterval := [⟨8, 252, 3, 2205842, 3815399, 45125853049, 44293098840, 0⟩, ⟨8, 208, 1, 3815400, 4490000, 227549530486, 227382595927, 0⟩]
private def mask_g9_4_17 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_17 : checkProfileCanon true 17 9 4 ivs_g9_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_17) (mask := mask_g9_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_17_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_18_8 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_39
private def ivs_g9_4_18 : List AQInterval := [⟨8, 255, 3, 2336913, 4002633, 30669173130, 29872613203, 0⟩, ⟨8, 207, 1, 4002634, 4490000, 226538472103, 226404256019, 0⟩]
private def mask_g9_4_18 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_18 : checkProfileCanon true 18 9 4 ivs_g9_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_18) (mask := mask_g9_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_18_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_19_8 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_39
private def ivs_g9_4_19 : List AQInterval := [⟨8, 258, 3, 2467984, 4163044, 18752603616, 18064992108, 0⟩, ⟨8, 208, 1, 4163045, 4490000, 206796439571, 206654068556, 0⟩]
private def mask_g9_4_19 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_19 : checkProfileCanon true 19 9 4 ivs_g9_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_19) (mask := mask_g9_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_19_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_20_8 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_39
private def ivs_g9_4_20 : List AQInterval := [⟨8, 261, 3, 2599055, 4303772, 8613848479, 7883070990, 0⟩, ⟨8, 208, 1, 4303773, 4490000, 214120208653, 214009400019, 0⟩]
private def mask_g9_4_20 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_20 : checkProfileCanon true 20 9 4 ivs_g9_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_20) (mask := mask_g9_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_20_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_21_8 : statsWU 263 79 39 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_39
private def ivs_g9_4_21 : List AQInterval := [⟨8, 264, 3, 2730126, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4490000, 198952914168, 198792871534, 0⟩]
private def mask_g9_4_21 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_21 : checkProfileCanon true 21 9 4 ivs_g9_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_21) (mask := mask_g9_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_21_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_22_8 : statsWU 262 79 39 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_39
private def ivs_g9_4_22 : List AQInterval := [⟨8, 268, 3, 2861197, 4425425, 992569201, 408668527, 0⟩, ⟨8, 214, 1, 4425426, 4490000, 225870978847, 225578216907, 0⟩]
private def mask_g9_4_22 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_22 : checkProfileCanon true 22 9 4 ivs_g9_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_22) (mask := mask_g9_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_22_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_23_8 : statsWU 261 79 39 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_39
private def ivs_g9_4_23 : List AQInterval := [⟨8, 265, 3, 2992268, 4167294, 0, 0, 0⟩, ⟨8, 229, 2, 4167295, 4490000, 12236204645, 11981478495, 0⟩]
private def mask_g9_4_23 (i : Nat) : Bool := (i == 8)
private def pSt_g9_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_23 : checkProfileCanon true 23 9 4 ivs_g9_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_23) (mask := mask_g9_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_8.symm)
    (by intro i hi; unfold mask_g9_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_23_8.symm)
    (by decide +kernel)

private theorem hst_g9_4_24_13 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) := groupStats_276_84_39
private def ivs_g9_4_24 : List AQInterval := [⟨13, 275, 3, 3123339, 4490000, 0, 0, 0⟩]
private def mask_g9_4_24 (i : Nat) : Bool := (i == 13)
private def pSt_g9_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (432400, 68466860, 23518020, 12897775780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_24 : checkProfileCanon true 24 9 4 ivs_g9_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_24) (mask := mask_g9_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_13.symm)
    (by intro i hi; unfold mask_g9_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_24_13.symm)
    (by decide +kernel)

private theorem hst_g9_4_25_2 : statsWU 185 62 27 = (156240, 16786644, 6211758, 2129852004) := groupStats_185_62_27
private def ivs_g9_4_25 : List AQInterval := [⟨2, 194, 2, 3254410, 4410861, 17921808615, 17659067326, 0⟩, ⟨2, 193, 2, 4410862, 4490000, 0, 0, 0⟩]
private def mask_g9_4_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156240, 16786644, 6211758, 2129852004)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_25 : checkProfileCanon true 25 9 4 ivs_g9_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_25) (mask := mask_g9_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_26_2 : statsWU 184 62 27 = (155232, 16600164, 6170556, 2095353204) := groupStats_184_62_27
private def ivs_g9_4_26 : List AQInterval := [⟨2, 194, 2, 3385481, 4490000, 0, 0, 0⟩]
private def mask_g9_4_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155232, 16600164, 6170556, 2095353204)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_26 : checkProfileCanon true 26 9 4 ivs_g9_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_26) (mask := mask_g9_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_27_2 : statsWU 183 62 27 = (154224, 16414692, 6129354, 2061226356) := groupStats_183_62_27
private def ivs_g9_4_27 : List AQInterval := [⟨2, 195, 2, 3516552, 4490000, 0, 0, 0⟩]
private def mask_g9_4_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154224, 16414692, 6129354, 2061226356)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_27 : checkProfileCanon true 27 9 4 ivs_g9_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_27) (mask := mask_g9_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_28_2 : statsWU 182 62 27 = (153216, 16230228, 6088152, 2027469444) := groupStats_182_62_27
private def ivs_g9_4_28 : List AQInterval := [⟨2, 197, 2, 3647623, 4490000, 0, 0, 0⟩]
private def mask_g9_4_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (153216, 16230228, 6088152, 2027469444)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_28 : checkProfileCanon true 28 9 4 ivs_g9_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_28) (mask := mask_g9_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_2.symm)
    (by intro i hi; unfold mask_g9_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_28_2.symm)
    (by decide +kernel)

private theorem hst_g9_4_29_12 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) := groupStats_276_91_43
private def ivs_g9_4_29 : List AQInterval := [⟨12, 280, 3, 3778694, 4490000, 0, 0, 0⟩]
private def mask_g9_4_29 (i : Nat) : Bool := (i == 12)
private def pSt_g9_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (499114, 79843148, 29376798, 15091349966)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_29 : checkProfileCanon true 29 9 4 ivs_g9_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_29) (mask := mask_g9_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_12.symm)
    (by intro i hi; unfold mask_g9_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_29_12.symm)
    (by decide +kernel)

private theorem hst_g9_4_30_12 : statsWU 275 91 43 = (496958, 79248092, 29246536, 14927114510) := groupStats_275_91_43
private def ivs_g9_4_30 : List AQInterval := [⟨12, 282, 3, 3909765, 4490000, 0, 0, 0⟩]
private def mask_g9_4_30 (i : Nat) : Bool := (i == 12)
private def pSt_g9_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (496958, 79248092, 29246536, 14927114510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_30 : checkProfileCanon true 30 9 4 ivs_g9_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_30) (mask := mask_g9_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_12.symm)
    (by intro i hi; unfold mask_g9_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_30_12.symm)
    (by decide +kernel)

private theorem hst_g9_4_31_12 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) := groupStats_274_91_43
private def ivs_g9_4_31 : List AQInterval := [⟨12, 286, 3, 4040836, 4490000, 0, 0, 0⟩]
private def mask_g9_4_31 (i : Nat) : Bool := (i == 12)
private def pSt_g9_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (494802, 78655192, 29116274, 14764067010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_31 : checkProfileCanon true 31 9 4 ivs_g9_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_31) (mask := mask_g9_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_12.symm)
    (by intro i hi; unfold mask_g9_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_31_12.symm)
    (by decide +kernel)

private theorem hst_g9_4_32_12 : statsWU 273 91 43 = (492646, 78064448, 28986012, 14602203154) := groupStats_273_91_43
private def ivs_g9_4_32 : List AQInterval := [⟨12, 291, 3, 4171907, 4490000, 0, 0, 0⟩]
private def mask_g9_4_32 (i : Nat) : Bool := (i == 12)
private def pSt_g9_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (492646, 78064448, 28986012, 14602203154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_4_32 : checkProfileCanon true 32 9 4 ivs_g9_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_4) (ySt := yStLit) (pSt := pSt_g9_4_32) (mask := mask_g9_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_4_12.symm)
    (by intro i hi; unfold mask_g9_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_4_32_12.symm)
    (by decide +kernel)

theorem groupHi_9_4_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g9_4_5, hpr_g9_4_5⟩
  | 6 => exact ⟨ivs_g9_4_6, hpr_g9_4_6⟩
  | 7 => exact ⟨ivs_g9_4_7, hpr_g9_4_7⟩
  | 8 => exact ⟨ivs_g9_4_8, hpr_g9_4_8⟩
  | 9 => exact ⟨ivs_g9_4_9, hpr_g9_4_9⟩
  | 10 => exact ⟨ivs_g9_4_10, hpr_g9_4_10⟩
  | 11 => exact ⟨ivs_g9_4_11, hpr_g9_4_11⟩
  | 12 => exact ⟨ivs_g9_4_12, hpr_g9_4_12⟩
  | 13 => exact ⟨ivs_g9_4_13, hpr_g9_4_13⟩
  | 14 => exact ⟨ivs_g9_4_14, hpr_g9_4_14⟩
  | 15 => exact ⟨ivs_g9_4_15, hpr_g9_4_15⟩
  | 16 => exact ⟨ivs_g9_4_16, hpr_g9_4_16⟩
  | 17 => exact ⟨ivs_g9_4_17, hpr_g9_4_17⟩
  | 18 => exact ⟨ivs_g9_4_18, hpr_g9_4_18⟩
  | 19 => exact ⟨ivs_g9_4_19, hpr_g9_4_19⟩
  | 20 => exact ⟨ivs_g9_4_20, hpr_g9_4_20⟩
  | 21 => exact ⟨ivs_g9_4_21, hpr_g9_4_21⟩
  | 22 => exact ⟨ivs_g9_4_22, hpr_g9_4_22⟩
  | 23 => exact ⟨ivs_g9_4_23, hpr_g9_4_23⟩
  | 24 => exact ⟨ivs_g9_4_24, hpr_g9_4_24⟩
  | 25 => exact ⟨ivs_g9_4_25, hpr_g9_4_25⟩
  | 26 => exact ⟨ivs_g9_4_26, hpr_g9_4_26⟩
  | 27 => exact ⟨ivs_g9_4_27, hpr_g9_4_27⟩
  | 28 => exact ⟨ivs_g9_4_28, hpr_g9_4_28⟩
  | 29 => exact ⟨ivs_g9_4_29, hpr_g9_4_29⟩
  | 30 => exact ⟨ivs_g9_4_30, hpr_g9_4_30⟩
  | 31 => exact ⟨ivs_g9_4_31, hpr_g9_4_31⟩
  | 32 => exact ⟨ivs_g9_4_32, hpr_g9_4_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
