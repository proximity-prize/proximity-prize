import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g9_3_2 := baseRank_62_28
private abbrev pT_g9_3_2 := tailRank_62_28
private theorem hpT_g9_3_2 : buildWUTables 62 28 = (pB_g9_3_2, pT_g9_3_2) := rank_eq_62_28
private abbrev pB_g9_3_8 := baseRank_79_40
private abbrev pT_g9_3_8 := tailRank_79_40
private theorem hpT_g9_3_8 : buildWUTables 79 40 = (pB_g9_3_8, pT_g9_3_8) := rank_eq_79_40
private abbrev pB_g9_3_12 := baseRank_91_44
private abbrev pT_g9_3_12 := tailRank_91_44
private theorem hpT_g9_3_12 : buildWUTables 91 44 = (pB_g9_3_12, pT_g9_3_12) := rank_eq_91_44
private abbrev pB_g9_3_13 := baseRank_84_40
private abbrev pT_g9_3_13 := tailRank_84_40
private theorem hpT_g9_3_13 : buildWUTables 84 40 = (pB_g9_3_13, pT_g9_3_13) := rank_eq_84_40
private def pTbl_g9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g9_3_2, pT_g9_3_2)
  | 8 => (pB_g9_3_8, pT_g9_3_8)
  | 12 => (pB_g9_3_12, pT_g9_3_12)
  | 13 => (pB_g9_3_13, pT_g9_3_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_3_6_8 : statsWU 278 79 40 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_40
private def ivs_g9_3_6 : List AQInterval := [⟨8, 241, 4, 764061, 2336762, 3402093902, 2614478910, 0⟩, ⟨8, 186, 0, 2336763, 4490000, 419106307822, 419147580565, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (392780, 62129760, 20172820, 11758656500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_6 : checkProfileCanon true 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_6_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_7_8 : statsWU 277 79 40 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_40
private def ivs_g9_3_7 : List AQInterval := [⟨8, 246, 4, 895132, 2398925, 1473320629, 702233807, 0⟩, ⟨8, 192, 0, 2398926, 4490000, 451785135794, 451762590581, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_7 : checkProfileCanon true 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_7_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_8_8 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_40
private def ivs_g9_3_8 : List AQInterval := [⟨8, 245, 4, 1026203, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4490000, 138949090074, 138546075515, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_8 : checkProfileCanon true 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_8_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_9_8 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_40
private def ivs_g9_3_9 : List AQInterval := [⟨8, 239, 4, 1157274, 1951652, 0, 0, 0⟩, ⟨8, 241, 3, 1951653, 3658645, 46823198426, 45976811131, 0⟩, ⟨8, 174, 0, 3658646, 4490000, 0, 0, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_9 : checkProfileCanon true 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_9_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_10_8 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_40
private def ivs_g9_3_10 : List AQInterval := [⟨8, 242, 4, 1288345, 1736838, 0, 0, 0⟩, ⟨8, 232, 3, 1736839, 2933352, 81364178109, 77929967548, 0⟩, ⟨8, 188, 0, 2933353, 4490000, 419877260723, 419867659405, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_10 : checkProfileCanon true 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_10_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_11_13 : statsWU 289 84 40 = (457560, 75441435, 24952190, 14854158345) := groupStats_289_84_40
private def ivs_g9_3_11 : List AQInterval := [⟨13, 269, 4, 1419416, 2832025, 0, 0, 0⟩, ⟨13, 234, 2, 2832026, 4490000, 239183438528, 238795952729, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457560, 75441435, 24952190, 14854158345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_11 : checkProfileCanon true 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_11_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_12_13 : statsWU 288 84 40 = (455715, 74908230, 24849280, 14700062100) := groupStats_288_84_40
private def ivs_g9_3_12 : List AQInterval := [⟨13, 266, 4, 1550487, 2665945, 0, 0, 0⟩, ⟨13, 265, 3, 2665946, 4490000, 26271901514, 25520953542, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455715, 74908230, 24849280, 14700062100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_12 : checkProfileCanon true 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_12_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_13_13 : statsWU 287 84 40 = (453870, 74376870, 24746370, 14547030420) := groupStats_287_84_40
private def ivs_g9_3_13 : List AQInterval := [⟨13, 263, 4, 1681558, 2357172, 0, 0, 0⟩, ⟨13, 258, 3, 2357173, 3892573, 130523813464, 129486440898, 0⟩, ⟨13, 189, 0, 3892574, 4490000, 233185930617, 235220483364, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453870, 74376870, 24746370, 14547030420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_13 : checkProfileCanon true 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_13_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_14_12 : statsWU 291 91 44 = (532440, 89193600, 31418970, 17733272760) := groupStats_291_91_44
private def ivs_g9_3_14 : List AQInterval := [⟨12, 278, 4, 1812629, 3158294, 2438155185, 1351006065, 0⟩, ⟨12, 240, 2, 3158295, 4490000, 345212346262, 344700472547, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 12)
private def pSt_g9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (532440, 89193600, 31418970, 17733272760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_14 : checkProfileCanon true 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_12.symm)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_14_12.symm)
    (by decide +kernel)

private theorem hst_g9_3_15_12 : statsWU 290 91 44 = (530280, 88565040, 31288350, 17550361800) := groupStats_290_91_44
private def ivs_g9_3_15 : List AQInterval := [⟨12, 279, 4, 1943700, 3064461, 0, 0, 0⟩, ⟨12, 268, 3, 3064462, 4490000, 0, 0, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 12)
private def pSt_g9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (530280, 88565040, 31288350, 17550361800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_15 : checkProfileCanon true 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_12.symm)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_15_12.symm)
    (by decide +kernel)

private theorem hst_g9_3_16_8 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_40
private def ivs_g9_3_16 : List AQInterval := [⟨8, 248, 3, 2074771, 3568302, 60335889345, 58299899179, 0⟩, ⟨8, 224, 2, 3568303, 4490000, 18811860347, 18547049941, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_16 : checkProfileCanon true 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_16_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_17_8 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_40
private def ivs_g9_3_17 : List AQInterval := [⟨8, 252, 3, 2205842, 3815399, 45125853049, 44293098840, 0⟩, ⟨8, 208, 1, 3815400, 4490000, 227549530486, 227382595927, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_17 : checkProfileCanon true 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_17_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_18_8 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_40
private def ivs_g9_3_18 : List AQInterval := [⟨8, 255, 3, 2336913, 4002633, 30669173130, 29872613203, 0⟩, ⟨8, 207, 1, 4002634, 4490000, 226538472103, 226404256019, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_18 : checkProfileCanon true 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_18_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_19_8 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_40
private def ivs_g9_3_19 : List AQInterval := [⟨8, 258, 3, 2467984, 4163044, 18752603616, 18064992108, 0⟩, ⟨8, 208, 1, 4163045, 4490000, 206796439571, 206654068556, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_19 : checkProfileCanon true 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_19_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_20_8 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_40
private def ivs_g9_3_20 : List AQInterval := [⟨8, 261, 3, 2599055, 4303772, 8613848479, 7883070990, 0⟩, ⟨8, 208, 1, 4303773, 4490000, 214120208653, 214009400019, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_20 : checkProfileCanon true 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_20_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_21_8 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_40
private def ivs_g9_3_21 : List AQInterval := [⟨8, 264, 3, 2730126, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4490000, 198952914168, 198792871534, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_21 : checkProfileCanon true 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_21_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_22_8 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_40
private def ivs_g9_3_22 : List AQInterval := [⟨8, 268, 3, 2861197, 4425425, 992569201, 408668527, 0⟩, ⟨8, 214, 1, 4425426, 4490000, 225870978847, 225578216907, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_22 : checkProfileCanon true 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_22_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_23_8 : statsWU 261 79 40 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_40
private def ivs_g9_3_23 : List AQInterval := [⟨8, 265, 3, 2992268, 4167294, 0, 0, 0⟩, ⟨8, 229, 2, 4167295, 4490000, 12236204645, 11981478495, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 8)
private def pSt_g9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_23 : checkProfileCanon true 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_8.symm)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_23_8.symm)
    (by decide +kernel)

private theorem hst_g9_3_24_13 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) := groupStats_276_84_40
private def ivs_g9_3_24 : List AQInterval := [⟨13, 274, 3, 3123339, 4490000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (433575, 68653680, 23614360, 12932887890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_24 : checkProfileCanon true 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_24_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_25_13 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) := groupStats_275_84_40
private def ivs_g9_3_25 : List AQInterval := [⟨13, 275, 3, 3254410, 4490000, 0, 0, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 13)
private def pSt_g9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (431730, 68144460, 23511450, 12792343170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_25 : checkProfileCanon true 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_13.symm)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_25_13.symm)
    (by decide +kernel)

private theorem hst_g9_3_26_2 : statsWU 184 62 28 = (156310, 16716035, 6234130, 2109940385) := groupStats_184_62_28
private def ivs_g9_3_26 : List AQInterval := [⟨2, 194, 2, 3385481, 4490000, 12120908253, 11878827946, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156310, 16716035, 6234130, 2109940385)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_26 : checkProfileCanon true 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_27_2 : statsWU 183 62 28 = (155295, 16529275, 6192515, 2075576545) := groupStats_183_62_28
private def ivs_g9_3_27 : List AQInterval := [⟨2, 194, 2, 3516552, 4490000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155295, 16529275, 6192515, 2075576545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_27 : checkProfileCanon true 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_28_2 : statsWU 182 62 28 = (154280, 16343530, 6150900, 2041585210) := groupStats_182_62_28
private def ivs_g9_3_28 : List AQInterval := [⟨2, 195, 2, 3647623, 4490000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154280, 16343530, 6150900, 2041585210)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_28 : checkProfileCanon true 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_28_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_29_2 : statsWU 181 62 28 = (153265, 16158800, 6109285, 2007964350) := groupStats_181_62_28
private def ivs_g9_3_29 : List AQInterval := [⟨2, 197, 2, 3778694, 4490000, 0, 0, 0⟩]
private def mask_g9_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (153265, 16158800, 6109285, 2007964350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_29 : checkProfileCanon true 29 9 3 ivs_g9_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_29) (mask := mask_g9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_29_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_30_12 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) := groupStats_275_91_44
private def ivs_g9_3_30 : List AQInterval := [⟨12, 281, 3, 3909765, 4490000, 0, 0, 0⟩]
private def mask_g9_3_30 (i : Nat) : Bool := (i == 12)
private def pSt_g9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (497880, 79395840, 29329050, 14954873400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_30 : checkProfileCanon true 30 9 3 ivs_g9_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_30) (mask := mask_g9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_12.symm)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_30_12.symm)
    (by decide +kernel)

private theorem hst_g9_3_31_12 : statsWU 274 91 44 = (495720, 78801840, 29198430, 14791523400) := groupStats_274_91_44
private def ivs_g9_3_31 : List AQInterval := [⟨12, 284, 3, 4040836, 4490000, 0, 0, 0⟩]
private def mask_g9_3_31 (i : Nat) : Bool := (i == 12)
private def pSt_g9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (495720, 78801840, 29198430, 14791523400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_31 : checkProfileCanon true 31 9 3 ivs_g9_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_31) (mask := mask_g9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_12.symm)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_31_12.symm)
    (by decide +kernel)

private theorem hst_g9_3_32_12 : statsWU 273 91 44 = (493560, 78210000, 29067810, 14629359240) := groupStats_273_91_44
private def ivs_g9_3_32 : List AQInterval := [⟨12, 289, 3, 4171907, 4490000, 0, 0, 0⟩]
private def mask_g9_3_32 (i : Nat) : Bool := (i == 12)
private def pSt_g9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (493560, 78210000, 29067810, 14629359240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_32 : checkProfileCanon true 32 9 3 ivs_g9_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_32) (mask := mask_g9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_12.symm)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_32_12.symm)
    (by decide +kernel)

theorem groupHi_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g9_3_6, hpr_g9_3_6⟩
  | 7 => exact ⟨ivs_g9_3_7, hpr_g9_3_7⟩
  | 8 => exact ⟨ivs_g9_3_8, hpr_g9_3_8⟩
  | 9 => exact ⟨ivs_g9_3_9, hpr_g9_3_9⟩
  | 10 => exact ⟨ivs_g9_3_10, hpr_g9_3_10⟩
  | 11 => exact ⟨ivs_g9_3_11, hpr_g9_3_11⟩
  | 12 => exact ⟨ivs_g9_3_12, hpr_g9_3_12⟩
  | 13 => exact ⟨ivs_g9_3_13, hpr_g9_3_13⟩
  | 14 => exact ⟨ivs_g9_3_14, hpr_g9_3_14⟩
  | 15 => exact ⟨ivs_g9_3_15, hpr_g9_3_15⟩
  | 16 => exact ⟨ivs_g9_3_16, hpr_g9_3_16⟩
  | 17 => exact ⟨ivs_g9_3_17, hpr_g9_3_17⟩
  | 18 => exact ⟨ivs_g9_3_18, hpr_g9_3_18⟩
  | 19 => exact ⟨ivs_g9_3_19, hpr_g9_3_19⟩
  | 20 => exact ⟨ivs_g9_3_20, hpr_g9_3_20⟩
  | 21 => exact ⟨ivs_g9_3_21, hpr_g9_3_21⟩
  | 22 => exact ⟨ivs_g9_3_22, hpr_g9_3_22⟩
  | 23 => exact ⟨ivs_g9_3_23, hpr_g9_3_23⟩
  | 24 => exact ⟨ivs_g9_3_24, hpr_g9_3_24⟩
  | 25 => exact ⟨ivs_g9_3_25, hpr_g9_3_25⟩
  | 26 => exact ⟨ivs_g9_3_26, hpr_g9_3_26⟩
  | 27 => exact ⟨ivs_g9_3_27, hpr_g9_3_27⟩
  | 28 => exact ⟨ivs_g9_3_28, hpr_g9_3_28⟩
  | 29 => exact ⟨ivs_g9_3_29, hpr_g9_3_29⟩
  | 30 => exact ⟨ivs_g9_3_30, hpr_g9_3_30⟩
  | 31 => exact ⟨ivs_g9_3_31, hpr_g9_3_31⟩
  | 32 => exact ⟨ivs_g9_3_32, hpr_g9_3_32⟩
  | _ + 33 => omega

private abbrev pB_g8_4_2 := baseRank_63_27
private abbrev pT_g8_4_2 := tailRank_63_27
private theorem hpT_g8_4_2 : buildWUTables 63 27 = (pB_g8_4_2, pT_g8_4_2) := rank_eq_63_27
private abbrev pB_g8_4_8 := baseRank_80_39
private abbrev pT_g8_4_8 := tailRank_80_39
private theorem hpT_g8_4_8 : buildWUTables 80 39 = (pB_g8_4_8, pT_g8_4_8) := rank_eq_80_39
private abbrev pB_g8_4_12 := baseRank_92_43
private abbrev pT_g8_4_12 := tailRank_92_43
private theorem hpT_g8_4_12 : buildWUTables 92 43 = (pB_g8_4_12, pT_g8_4_12) := rank_eq_92_43
private abbrev pB_g8_4_13 := baseRank_85_39
private abbrev pT_g8_4_13 := tailRank_85_39
private theorem hpT_g8_4_13 : buildWUTables 85 39 = (pB_g8_4_13, pT_g8_4_13) := rank_eq_85_39
private def pTbl_g8_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g8_4_2, pT_g8_4_2)
  | 8 => (pB_g8_4_8, pT_g8_4_8)
  | 12 => (pB_g8_4_12, pT_g8_4_12)
  | 13 => (pB_g8_4_13, pT_g8_4_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_4_4_8 : statsWU 280 80 39 = (404880, 64545460, 21050620, 12305955340) := groupStats_280_80_39
private def ivs_g8_4_4 : List AQInterval := [⟨8, 232, 5, 505646, 1383112, 0, 0, 0⟩, ⟨8, 243, 4, 1383113, 2794735, 12771354633, 11770697203, 0⟩, ⟨8, 174, 0, 2794736, 4490000, 0, 0, 0⟩]
private def mask_g8_4_4 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (404880, 64545460, 21050620, 12305955340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_4 : checkProfileCanon true 4 8 4 ivs_g8_4_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_4) (mask := mask_g8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_4_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_5_8 : statsWU 279 80 39 = (403200, 64075060, 20961320, 12174243340) := groupStats_279_80_39
private def ivs_g8_4_5 : List AQInterval := [⟨8, 233, 5, 636717, 1104577, 0, 0, 0⟩, ⟨8, 235, 4, 1104578, 2366083, 37979178792, 36928063538, 0⟩, ⟨8, 176, 0, 2366084, 4490000, 0, 0, 0⟩]
private def mask_g8_4_5 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (403200, 64075060, 20961320, 12174243340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_5 : checkProfileCanon true 5 8 4 ivs_g8_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_5) (mask := mask_g8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_5_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_6_8 : statsWU 278 80 39 = (401520, 63606340, 20872020, 12043470460) := groupStats_278_80_39
private def ivs_g8_4_6 : List AQInterval := [⟨8, 236, 5, 767788, 1035011, 0, 0, 0⟩, ⟨8, 235, 4, 1035012, 2234524, 60077611501, 58494617094, 0⟩, ⟨8, 184, 0, 2234525, 4490000, 427826545246, 427936783219, 0⟩]
private def mask_g8_4_6 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401520, 63606340, 20872020, 12043470460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_6 : checkProfileCanon true 6 8 4 ivs_g8_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_6) (mask := mask_g8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_6_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_7_8 : statsWU 277 80 39 = (399840, 63139300, 20782720, 11913633340) := groupStats_277_80_39
private def ivs_g8_4_7 : List AQInterval := [⟨8, 235, 4, 898859, 2067772, 78510398970, 76710888858, 0⟩, ⟨8, 220, 2, 2067773, 4490000, 186200729659, 185819415891, 0⟩]
private def mask_g8_4_7 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (399840, 63139300, 20782720, 11913633340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_7 : checkProfileCanon true 7 8 4 ivs_g8_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_7) (mask := mask_g8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_7_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_8_8 : statsWU 276 80 39 = (398160, 62673940, 20693420, 11784728620) := groupStats_276_80_39
private def ivs_g8_4_8 : List AQInterval := [⟨8, 241, 4, 1029930, 2330439, 60720170222, 59323146297, 0⟩, ⟨8, 202, 1, 2330440, 4490000, 318343878402, 318174594548, 0⟩]
private def mask_g8_4_8 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (398160, 62673940, 20693420, 11784728620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_8 : checkProfileCanon true 8 8 4 ivs_g8_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_8) (mask := mask_g8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_8_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_9_8 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) := groupStats_275_80_39
private def ivs_g8_4_9 : List AQInterval := [⟨8, 245, 4, 1161001, 2523729, 41586025098, 40456853199, 0⟩, ⟨8, 201, 1, 2523730, 4490000, 301705195580, 301565482664, 0⟩]
private def mask_g8_4_9 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (396480, 62210260, 20604120, 11656752940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_9 : checkProfileCanon true 9 8 4 ivs_g8_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_9) (mask := mask_g8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_9_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_10_8 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private def ivs_g8_4_10 : List AQInterval := [⟨8, 249, 4, 1292072, 2684763, 26365136258, 25427065891, 0⟩, ⟨8, 202, 1, 2684764, 4490000, 286944926241, 286802429986, 0⟩]
private def mask_g8_4_10 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_10 : checkProfileCanon true 10 8 4 ivs_g8_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_10) (mask := mask_g8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_10_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_11_8 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) := groupStats_273_80_39
private def ivs_g8_4_11 : List AQInterval := [⟨8, 252, 4, 1423143, 2825042, 8826152176, 8031029481, 0⟩, ⟨8, 203, 1, 2825043, 4490000, 284623153608, 284470606817, 0⟩]
private def mask_g8_4_11 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393120, 61287940, 20425520, 11403575260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_11 : checkProfileCanon true 11 8 4 ivs_g8_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_11) (mask := mask_g8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_11_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_12_8 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private def ivs_g8_4_12 : List AQInterval := [⟨8, 256, 4, 1554214, 2921980, 0, 0, 0⟩, ⟨8, 206, 1, 2921981, 4490000, 295461544693, 295260650358, 0⟩]
private def mask_g8_4_12 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_12 : checkProfileCanon true 12 8 4 ivs_g8_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_12) (mask := mask_g8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_12_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_13_8 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private def ivs_g8_4_13 : List AQInterval := [⟨8, 257, 4, 1685285, 2804871, 0, 0, 0⟩, ⟨8, 223, 2, 2804872, 4490000, 133725142318, 133330015899, 0⟩]
private def mask_g8_4_13 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_13 : checkProfileCanon true 13 8 4 ivs_g8_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_13) (mask := mask_g8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_13_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_14_8 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private def ivs_g8_4_14 : List AQInterval := [⟨8, 253, 4, 1816356, 2368596, 0, 0, 0⟩, ⟨8, 244, 3, 2368597, 3816664, 60491551383, 59616278487, 0⟩, ⟨8, 177, 0, 3816665, 4490000, 300026762127, 300722647079, 0⟩]
private def mask_g8_4_14 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_14 : checkProfileCanon true 14 8 4 ivs_g8_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_14) (mask := mask_g8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_14_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_15_13 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) := groupStats_285_85_39
private def ivs_g8_4_15 : List AQInterval := [⟨13, 277, 4, 1947427, 3244213, 0, 0, 0⟩, ⟨13, 236, 2, 3244214, 4490000, 274003062228, 273606345559, 0⟩]
private def mask_g8_4_15 (i : Nat) : Bool := (i == 13)
private def pSt_g8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (457780, 74663260, 25190220, 14511753840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_15 : checkProfileCanon true 15 8 4 ivs_g8_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_15) (mask := mask_g8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_13.symm)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_15_13.symm)
    (by decide +kernel)

private theorem hst_g8_4_16_13 : statsWU 284 85 39 = (455900, 74127460, 25084320, 14359050840) := groupStats_284_85_39
private def ivs_g8_4_16 : List AQInterval := [⟨13, 275, 4, 2078498, 3068385, 0, 0, 0⟩, ⟨13, 264, 3, 3068386, 4490000, 0, 0, 0⟩]
private def mask_g8_4_16 (i : Nat) : Bool := (i == 13)
private def pSt_g8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (455900, 74127460, 25084320, 14359050840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_16 : checkProfileCanon true 16 8 4 ivs_g8_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_16) (mask := mask_g8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_13.symm)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_16_13.symm)
    (by decide +kernel)

private theorem hst_g8_4_17_13 : statsWU 283 85 39 = (454020, 73593540, 24978420, 14207417560) := groupStats_283_85_39
private def ivs_g8_4_17 : List AQInterval := [⟨13, 273, 4, 2209569, 2684001, 0, 0, 0⟩, ⟨13, 260, 3, 2684002, 3955239, 170266843707, 168771196508, 0⟩, ⟨13, 199, 0, 3955240, 4490000, 996230276632, 996207818114, 0⟩]
private def mask_g8_4_17 (i : Nat) : Bool := (i == 13)
private def pSt_g8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454020, 73593540, 24978420, 14207417560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_17 : checkProfileCanon true 17 8 4 ivs_g8_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_17) (mask := mask_g8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_13.symm)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_17_13.symm)
    (by decide +kernel)

private theorem hst_g8_4_18_12 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) := groupStats_287_92_43
private def ivs_g8_4_18 : List AQInterval := [⟨12, 288, 4, 2340640, 3623342, 0, 0, 0⟩, ⟨12, 242, 2, 3623343, 4490000, 351895485266, 351274198308, 0⟩]
private def mask_g8_4_18 (i : Nat) : Bool := (i == 12)
private def pSt_g8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (532400, 88238150, 31690120, 17320584050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_18 : checkProfileCanon true 18 8 4 ivs_g8_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_18) (mask := mask_g8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_12.symm)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_18_12.symm)
    (by decide +kernel)

private theorem hst_g8_4_19_12 : statsWU 286 92 43 = (530200, 87606750, 31555810, 17139372250) := groupStats_286_92_43
private def ivs_g8_4_19 : List AQInterval := [⟨12, 289, 4, 2471711, 3520912, 0, 0, 0⟩, ⟨12, 268, 3, 3520913, 4490000, 0, 0, 0⟩]
private def mask_g8_4_19 (i : Nat) : Bool := (i == 12)
private def pSt_g8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (530200, 87606750, 31555810, 17139372250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_19 : checkProfileCanon true 19 8 4 ivs_g8_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_19) (mask := mask_g8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_12.symm)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_19_12.symm)
    (by decide +kernel)

private theorem hst_g8_4_20_12 : statsWU 285 92 43 = (528000, 86977550, 31421500, 16959421050) := groupStats_285_92_43
private def ivs_g8_4_20 : List AQInterval := [⟨12, 286, 4, 2602782, 3072792, 0, 0, 0⟩, ⟨12, 270, 3, 3072793, 4412371, 164831105273, 163664759678, 0⟩, ⟨12, 203, 0, 4412372, 4490000, 1140270114326, 1140235543651, 0⟩]
private def mask_g8_4_20 (i : Nat) : Bool := (i == 12)
private def pSt_g8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (528000, 86977550, 31421500, 16959421050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_20 : checkProfileCanon true 20 8 4 ivs_g8_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_20) (mask := mask_g8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_12.symm)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_20_12.symm)
    (by decide +kernel)

private theorem hst_g8_4_21_8 : statsWU 263 80 39 = (376320, 56777140, 19532520, 10192286860) := groupStats_263_80_39
private def ivs_g8_4_21 : List AQInterval := [⟨8, 256, 3, 2733853, 4052943, 60783582295, 59404045556, 0⟩, ⟨8, 227, 2, 4052944, 4490000, 34303126288, 34002272408, 0⟩]
private def mask_g8_4_21 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376320, 56777140, 19532520, 10192286860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_21 : checkProfileCanon true 21 8 4 ivs_g8_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_21) (mask := mask_g8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_21_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_22_8 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) := groupStats_262_80_39
private def ivs_g8_4_22 : List AQInterval := [⟨8, 260, 3, 2864924, 4339476, 41080087898, 40085540092, 0⟩, ⟨8, 214, 1, 4339477, 4490000, 249171810722, 248805970664, 0⟩]
private def mask_g8_4_22 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374640, 56335300, 19443220, 10076082940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_22 : checkProfileCanon true 22 8 4 ivs_g8_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_22) (mask := mask_g8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_22_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_23_8 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) := groupStats_261_80_39
private def ivs_g8_4_23 : List AQInterval := [⟨8, 261, 3, 2995995, 4490000, 15793268298, 15031897883, 0⟩]
private def mask_g8_4_23 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (372960, 55895140, 19353920, 9960761020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_23 : checkProfileCanon true 23 8 4 ivs_g8_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_23) (mask := mask_g8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_23_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_24_8 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) := groupStats_260_80_39
private def ivs_g8_4_24 : List AQInterval := [⟨8, 261, 3, 3127066, 4490000, 0, 0, 0⟩]
private def mask_g8_4_24 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371280, 55456660, 19264620, 9846317740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_24 : checkProfileCanon true 24 8 4 ivs_g8_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_24) (mask := mask_g8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_24_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_25_8 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) := groupStats_259_80_39
private def ivs_g8_4_25 : List AQInterval := [⟨8, 262, 3, 3258137, 4490000, 0, 0, 0⟩]
private def mask_g8_4_25 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369600, 55019860, 19175320, 9732749740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_25 : checkProfileCanon true 25 8 4 ivs_g8_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_25) (mask := mask_g8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_25_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_26_8 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) := groupStats_258_80_39
private def ivs_g8_4_26 : List AQInterval := [⟨8, 263, 3, 3389208, 4490000, 0, 0, 0⟩]
private def mask_g8_4_26 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (367920, 54584740, 19086020, 9620053660)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_26 : checkProfileCanon true 26 8 4 ivs_g8_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_26) (mask := mask_g8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_26_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_27_8 : statsWU 257 80 39 = (366240, 54151300, 18996720, 9508226140) := groupStats_257_80_39
private def ivs_g8_4_27 : List AQInterval := [⟨8, 265, 3, 3520279, 4490000, 0, 0, 0⟩]
private def mask_g8_4_27 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366240, 54151300, 18996720, 9508226140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_27 : checkProfileCanon true 27 8 4 ivs_g8_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_27) (mask := mask_g8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_27_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_28_8 : statsWU 256 80 39 = (364560, 53719540, 18907420, 9397263820) := groupStats_256_80_39
private def ivs_g8_4_28 : List AQInterval := [⟨8, 270, 3, 3651350, 4490000, 0, 0, 0⟩]
private def mask_g8_4_28 (i : Nat) : Bool := (i == 8)
private def pSt_g8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364560, 53719540, 18907420, 9397263820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_28 : checkProfileCanon true 28 8 4 ivs_g8_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_28) (mask := mask_g8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_8.symm)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_28_8.symm)
    (by decide +kernel)

private theorem hst_g8_4_29_2 : statsWU 181 63 27 = (155918, 16473436, 6280680, 2048696734) := groupStats_181_63_27
private def ivs_g8_4_29 : List AQInterval := [⟨2, 192, 2, 3782421, 4490000, 0, 0, 0⟩]
private def mask_g8_4_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155918, 16473436, 6280680, 2048696734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_29 : checkProfileCanon true 29 8 4 ivs_g8_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_29) (mask := mask_g8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_30_2 : statsWU 180 63 27 = (154882, 16285920, 6237714, 2014756338) := groupStats_180_63_27
private def ivs_g8_4_30 : List AQInterval := [⟨2, 193, 2, 3913492, 4490000, 0, 0, 0⟩]
private def mask_g8_4_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154882, 16285920, 6237714, 2014756338)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_30 : checkProfileCanon true 30 8 4 ivs_g8_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_30) (mask := mask_g8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_31_2 : statsWU 179 63 27 = (153846, 16099440, 6194748, 1981189938) := groupStats_179_63_27
private def ivs_g8_4_31 : List AQInterval := [⟨2, 194, 2, 4044563, 4490000, 0, 0, 0⟩]
private def mask_g8_4_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (153846, 16099440, 6194748, 1981189938)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_31 : checkProfileCanon true 31 8 4 ivs_g8_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_31) (mask := mask_g8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_32_2 : statsWU 178 63 27 = (152810, 15913996, 6151782, 1947995462) := groupStats_178_63_27
private def ivs_g8_4_32 : List AQInterval := [⟨2, 196, 2, 4175634, 4490000, 0, 0, 0⟩]
private def mask_g8_4_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (152810, 15913996, 6151782, 1947995462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_32 : checkProfileCanon true 32 8 4 ivs_g8_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_32) (mask := mask_g8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_32_2.symm)
    (by decide +kernel)

theorem groupHi_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g8_4_4, hpr_g8_4_4⟩
  | 5 => exact ⟨ivs_g8_4_5, hpr_g8_4_5⟩
  | 6 => exact ⟨ivs_g8_4_6, hpr_g8_4_6⟩
  | 7 => exact ⟨ivs_g8_4_7, hpr_g8_4_7⟩
  | 8 => exact ⟨ivs_g8_4_8, hpr_g8_4_8⟩
  | 9 => exact ⟨ivs_g8_4_9, hpr_g8_4_9⟩
  | 10 => exact ⟨ivs_g8_4_10, hpr_g8_4_10⟩
  | 11 => exact ⟨ivs_g8_4_11, hpr_g8_4_11⟩
  | 12 => exact ⟨ivs_g8_4_12, hpr_g8_4_12⟩
  | 13 => exact ⟨ivs_g8_4_13, hpr_g8_4_13⟩
  | 14 => exact ⟨ivs_g8_4_14, hpr_g8_4_14⟩
  | 15 => exact ⟨ivs_g8_4_15, hpr_g8_4_15⟩
  | 16 => exact ⟨ivs_g8_4_16, hpr_g8_4_16⟩
  | 17 => exact ⟨ivs_g8_4_17, hpr_g8_4_17⟩
  | 18 => exact ⟨ivs_g8_4_18, hpr_g8_4_18⟩
  | 19 => exact ⟨ivs_g8_4_19, hpr_g8_4_19⟩
  | 20 => exact ⟨ivs_g8_4_20, hpr_g8_4_20⟩
  | 21 => exact ⟨ivs_g8_4_21, hpr_g8_4_21⟩
  | 22 => exact ⟨ivs_g8_4_22, hpr_g8_4_22⟩
  | 23 => exact ⟨ivs_g8_4_23, hpr_g8_4_23⟩
  | 24 => exact ⟨ivs_g8_4_24, hpr_g8_4_24⟩
  | 25 => exact ⟨ivs_g8_4_25, hpr_g8_4_25⟩
  | 26 => exact ⟨ivs_g8_4_26, hpr_g8_4_26⟩
  | 27 => exact ⟨ivs_g8_4_27, hpr_g8_4_27⟩
  | 28 => exact ⟨ivs_g8_4_28, hpr_g8_4_28⟩
  | 29 => exact ⟨ivs_g8_4_29, hpr_g8_4_29⟩
  | 30 => exact ⟨ivs_g8_4_30, hpr_g8_4_30⟩
  | 31 => exact ⟨ivs_g8_4_31, hpr_g8_4_31⟩
  | 32 => exact ⟨ivs_g8_4_32, hpr_g8_4_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
