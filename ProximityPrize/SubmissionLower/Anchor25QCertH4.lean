import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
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

private abbrev pB_g9_1_2 := baseRank_62_30
private abbrev pT_g9_1_2 := tailRank_62_30
private theorem hpT_g9_1_2 : buildWUTables 62 30 = (pB_g9_1_2, pT_g9_1_2) := rank_eq_62_30
private abbrev pB_g9_1_8 := baseRank_79_42
private abbrev pT_g9_1_8 := tailRank_79_42
private theorem hpT_g9_1_8 : buildWUTables 79 42 = (pB_g9_1_8, pT_g9_1_8) := rank_eq_79_42
private abbrev pB_g9_1_12 := baseRank_91_46
private abbrev pT_g9_1_12 := tailRank_91_46
private theorem hpT_g9_1_12 : buildWUTables 91 46 = (pB_g9_1_12, pT_g9_1_12) := rank_eq_91_46
private abbrev pB_g9_1_13 := baseRank_84_42
private abbrev pT_g9_1_13 := tailRank_84_42
private theorem hpT_g9_1_13 : buildWUTables 84 42 = (pB_g9_1_13, pT_g9_1_13) := rank_eq_84_42
private def pTbl_g9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g9_1_2, pT_g9_1_2)
  | 8 => (pB_g9_1_8, pT_g9_1_8)
  | 12 => (pB_g9_1_12, pT_g9_1_12)
  | 13 => (pB_g9_1_13, pT_g9_1_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_1_8_8 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_42
private def ivs_g9_1_8 : List AQInterval := [⟨8, 245, 4, 1026203, 2259093, 0, 0, 0⟩, ⟨8, 222, 2, 2259094, 4490000, 138949090074, 138546075515, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon true 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_8_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_8 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_42
private def ivs_g9_1_9 : List AQInterval := [⟨8, 239, 4, 1157274, 1951652, 0, 0, 0⟩, ⟨8, 241, 3, 1951653, 3658645, 46823198426, 45976811131, 0⟩, ⟨8, 174, 0, 3658646, 4490000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon true 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_9_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_8 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_42
private def ivs_g9_1_10 : List AQInterval := [⟨8, 242, 4, 1288345, 1736838, 0, 0, 0⟩, ⟨8, 232, 3, 1736839, 2933352, 81364178109, 77929967548, 0⟩, ⟨8, 188, 0, 2933353, 4490000, 419877260723, 419867659405, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon true 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_10_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_13 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) := groupStats_289_84_42
private def ivs_g9_1_11 : List AQInterval := [⟨13, 268, 4, 1419416, 2874133, 5849177953, 4931171141, 0⟩, ⟨13, 233, 2, 2874134, 4490000, 229570341292, 229197843579, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon true 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_11_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_13 : statsWU 288 84 42 = (456703, 75071249, 24931529, 14731983309) := groupStats_288_84_42
private def ivs_g9_1_12 : List AQInterval := [⟨13, 270, 4, 1550487, 2827145, 0, 0, 0⟩, ⟨13, 235, 2, 2827146, 4490000, 309530178708, 309056751931, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (456703, 75071249, 24931529, 14731983309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon true 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_12_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_13 : statsWU 287 84 42 = (454854, 74538737, 24828286, 14578619853) := groupStats_287_84_42
private def ivs_g9_1_13 : List AQInterval := [⟨13, 265, 4, 1681558, 2599214, 0, 0, 0⟩, ⟨13, 264, 3, 2599215, 4330799, 84701587860, 83837651979, 0⟩, ⟨13, 186, 0, 4330800, 4490000, 0, 0, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (454854, 74538737, 24828286, 14578619853)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon true 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_13_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_13 : statsWU 286 84 42 = (453005, 74008074, 24725043, 14426319572) := groupStats_286_84_42
private def ivs_g9_1_14 : List AQInterval := [⟨13, 265, 4, 1812629, 2305882, 0, 0, 0⟩, ⟨13, 255, 3, 2305883, 3603339, 178796974845, 177365680571, 0⟩, ⟨13, 200, 0, 3603340, 4490000, 1004301787986, 1004270249889, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (453005, 74008074, 24725043, 14426319572)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon true 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_14_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_12 : statsWU 290 91 46 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_46
private def ivs_g9_1_15 : List AQInterval := [⟨12, 281, 4, 1943700, 3150888, 0, 0, 0⟩, ⟨12, 243, 2, 3150889, 4490000, 462920974638, 460606557991, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 12)
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon true 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_12.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_15_12.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_8 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_42
private def ivs_g9_1_16 : List AQInterval := [⟨8, 248, 3, 2074771, 3568302, 60335889345, 58299899179, 0⟩, ⟨8, 224, 2, 3568303, 4490000, 18811860347, 18547049941, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon true 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_16_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_8 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_42
private def ivs_g9_1_17 : List AQInterval := [⟨8, 252, 3, 2205842, 3815399, 45125853049, 44293098840, 0⟩, ⟨8, 208, 1, 3815400, 4490000, 227549530486, 227382595927, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon true 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_17_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_8 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_42
private def ivs_g9_1_18 : List AQInterval := [⟨8, 255, 3, 2336913, 4002633, 30669173130, 29872613203, 0⟩, ⟨8, 207, 1, 4002634, 4490000, 226538472103, 226404256019, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon true 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_18_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_8 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_42
private def ivs_g9_1_19 : List AQInterval := [⟨8, 258, 3, 2467984, 4163044, 18752603616, 18064992108, 0⟩, ⟨8, 208, 1, 4163045, 4490000, 206796439571, 206654068556, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon true 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_19_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_8 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_42
private def ivs_g9_1_20 : List AQInterval := [⟨8, 261, 3, 2599055, 4303772, 8613848479, 7883070990, 0⟩, ⟨8, 208, 1, 4303773, 4490000, 214120208653, 214009400019, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon true 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_20_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_8 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_42
private def ivs_g9_1_21 : List AQInterval := [⟨8, 264, 3, 2730126, 4412832, 871393782, 271150635, 0⟩, ⟨8, 210, 1, 4412833, 4490000, 198952914168, 198792871534, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon true 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_21_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_8 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_42
private def ivs_g9_1_22 : List AQInterval := [⟨8, 268, 3, 2861197, 4425425, 992569201, 408668527, 0⟩, ⟨8, 214, 1, 4425426, 4490000, 225870978847, 225578216907, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon true 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_22_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_8 : statsWU 261 79 42 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_42
private def ivs_g9_1_23 : List AQInterval := [⟨8, 265, 3, 2992268, 4167294, 0, 0, 0⟩, ⟨8, 229, 2, 4167295, 4490000, 12236204645, 11981478495, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon true 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_23_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_13 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g9_1_24 : List AQInterval := [⟨13, 273, 3, 3123339, 4490000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon true 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_24_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_13 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private def ivs_g9_1_25 : List AQInterval := [⟨13, 274, 3, 3254410, 4490000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon true 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_25_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_13 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private def ivs_g9_1_26 : List AQInterval := [⟨13, 276, 3, 3385481, 4490000, 0, 0, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 13)
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon true 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_13.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_26_13.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_2 : statsWU 183 62 30 = (156519, 16660237, 6266402, 2091977371) := groupStats_183_62_30
private def ivs_g9_1_27 : List AQInterval := [⟨2, 193, 2, 3516552, 4490000, 8614786511, 8430177426, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (156519, 16660237, 6266402, 2091977371)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon true 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_2 : statsWU 182 62 30 = (155496, 16473028, 6224304, 2057718124) := groupStats_182_62_30
private def ivs_g9_1_28 : List AQInterval := [⟨2, 193, 2, 3647623, 4490000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (155496, 16473028, 6224304, 2057718124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon true 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_29_2 : statsWU 181 62 30 = (154473, 16286842, 6182206, 2023832272) := groupStats_181_62_30
private def ivs_g9_1_29 : List AQInterval := [⟨2, 194, 2, 3778694, 4490000, 0, 0, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (154473, 16286842, 6182206, 2023832272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_29 : checkProfileCanon true 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_30_2 : statsWU 180 62 30 = (153450, 16101679, 6140108, 1990317769) := groupStats_180_62_30
private def ivs_g9_1_30 : List AQInterval := [⟨2, 196, 2, 3909765, 4490000, 0, 0, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (153450, 16101679, 6140108, 1990317769)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_30 : checkProfileCanon true 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_31_12 : statsWU 274 91 46 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_46
private def ivs_g9_1_31 : List AQInterval := [⟨12, 283, 3, 4040836, 4490000, 0, 0, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 12)
private def pSt_g9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_31 : checkProfileCanon true 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_12.symm)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_31_12.symm)
    (by decide +kernel)

private theorem hst_g9_1_32_12 : statsWU 273 91 46 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_46
private def ivs_g9_1_32 : List AQInterval := [⟨12, 288, 3, 4171907, 4490000, 0, 0, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 12)
private def pSt_g9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (494017, 78282777, 29109168, 14642937373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_32 : checkProfileCanon true 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_12.symm)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_32_12.symm)
    (by decide +kernel)

theorem groupHi_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 32) :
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
  | _ + 33 => omega

private abbrev pB_g4_2_2 := baseRank_67_29
private abbrev pT_g4_2_2 := tailRank_67_29
private theorem hpT_g4_2_2 : buildWUTables 67 29 = (pB_g4_2_2, pT_g4_2_2) := rank_eq_67_29
private abbrev pB_g4_2_4 := baseRank_87_40
private abbrev pT_g4_2_4 := tailRank_87_40
private theorem hpT_g4_2_4 : buildWUTables 87 40 = (pB_g4_2_4, pT_g4_2_4) := rank_eq_87_40
private abbrev pB_g4_2_8 := baseRank_84_41
private abbrev pT_g4_2_8 := tailRank_84_41
private theorem hpT_g4_2_8 : buildWUTables 84 41 = (pB_g4_2_8, pT_g4_2_8) := rank_eq_84_41
private abbrev pB_g4_2_12 := baseRank_96_45
private abbrev pT_g4_2_12 := tailRank_96_45
private theorem hpT_g4_2_12 : buildWUTables 96 45 = (pB_g4_2_12, pT_g4_2_12) := rank_eq_96_45
private abbrev pB_g4_2_13 := baseRank_89_41
private abbrev pT_g4_2_13 := tailRank_89_41
private theorem hpT_g4_2_13 : buildWUTables 89 41 = (pB_g4_2_13, pT_g4_2_13) := rank_eq_89_41
private def pTbl_g4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g4_2_2, pT_g4_2_2)
  | 4 => (pB_g4_2_4, pT_g4_2_4)
  | 8 => (pB_g4_2_8, pT_g4_2_8)
  | 12 => (pB_g4_2_12, pT_g4_2_12)
  | 13 => (pB_g4_2_13, pT_g4_2_13)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_2_2_8 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) := groupStats_282_84_41
private def ivs_g4_2_2 : List AQInterval := [⟨8, 231, 10, 258412, 730826, 39066631901, 35961968151, 0⟩, ⟨8, 239, 8, 730827, 1303449, 48747925000, 46702801128, 0⟩, ⟨8, 174, 0, 1303450, 4490000, 0, 0, 0⟩]
private def mask_g4_2_2 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (445368, 71864870, 24291827, 13820184994)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_2 : checkProfileCanon true 2 4 2 ivs_g4_2_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_2) (mask := mask_g4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_2_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_3_8 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) := groupStats_281_84_41
private def ivs_g4_2_3 : List AQInterval := [⟨8, 241, 10, 389483, 880693, 1333508965, 0, 0⟩, ⟨8, 247, 8, 880694, 1486033, 14700258064, 13151277898, 0⟩, ⟨8, 174, 0, 1486034, 4490000, 0, 0, 0⟩]
private def mask_g4_2_3 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (443520, 71343734, 24188668, 13673224642)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_3 : checkProfileCanon true 3 4 2 ivs_g4_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_3) (mask := mask_g4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_3_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_4_13 : statsWU 296 89 41 = (519645, 88112584, 29946868, 17791370212) := groupStats_296_89_41
private def ivs_g4_2_4 : List AQInterval := [⟨13, 261, 10, 520554, 1036606, 11110990305, 8785974128, 0⟩, ⟨13, 266, 8, 1036607, 1626416, 41748986433, 39932690277, 0⟩, ⟨13, 186, 0, 1626417, 4490000, 0, 0, 0⟩]
private def mask_g4_2_4 (i : Nat) : Bool := (i == 13)
private def pSt_g4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (519645, 88112584, 29946868, 17791370212)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_4 : checkProfileCanon true 4 4 2 ivs_g4_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_4) (mask := mask_g4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_13.symm)
    (by intro i hi; unfold mask_g4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_4_13.symm)
    (by decide +kernel)

private theorem hst_g4_2_5_8 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) := groupStats_279_84_41
private def ivs_g4_2_5 : List AQInterval := [⟨8, 248, 9, 651625, 1156706, 11279743309, 9428016461, 0⟩, ⟨8, 252, 7, 1156707, 1834805, 45293940808, 43125622081, 0⟩, ⟨8, 174, 0, 1834806, 4490000, 0, 0, 0⟩]
private def mask_g4_2_5 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (439824, 70307006, 23982350, 13382421514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_5 : checkProfileCanon true 5 4 2 ivs_g4_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_5) (mask := mask_g4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_5_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_6_13 : statsWU 294 89 41 = (515529, 86896306, 29704010, 17431959034) := groupStats_294_89_41
private def ivs_g4_2_6 : List AQInterval := [⟨13, 267, 9, 782696, 1266647, 55203942899, 53062743162, 0⟩, ⟨13, 267, 7, 1266648, 1889811, 125869614005, 123757336350, 0⟩, ⟨13, 186, 0, 1889812, 4490000, 0, 0, 0⟩]
private def mask_g4_2_6 (i : Nat) : Bool := (i == 13)
private def pSt_g4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (515529, 86896306, 29704010, 17431959034)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_6 : checkProfileCanon true 6 4 2 ivs_g4_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_6) (mask := mask_g4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_13.symm)
    (by intro i hi; unfold mask_g4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_6_13.symm)
    (by decide +kernel)

private theorem hst_g4_2_7_13 : statsWU 293 89 41 = (513471, 86291254, 29582581, 17254073746) := groupStats_293_89_41
private def ivs_g4_2_7 : List AQInterval := [⟨13, 270, 9, 913767, 1089221, 0, 0, 0⟩, ⟨13, 267, 8, 1089222, 1561817, 46932923731, 45103287020, 0⟩, ⟨13, 255, 5, 1561818, 2343257, 351840213183, 350484631619, 0⟩, ⟨13, 186, 0, 2343258, 4490000, 0, 0, 0⟩]
private def mask_g4_2_7 (i : Nat) : Bool := (i == 13)
private def pSt_g4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (513471, 86291254, 29582581, 17254073746)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_7 : checkProfileCanon true 7 4 2 ivs_g4_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_7) (mask := mask_g4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_13.symm)
    (by intro i hi; unfold mask_g4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_7_13.symm)
    (by decide +kernel)

private theorem hst_g4_2_8_8 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g4_2_8 : List AQInterval := [⟨8, 259, 8, 1044838, 1553690, 6188767510, 4386073529, 0⟩, ⟨8, 257, 6, 1553691, 2329175, 48117831566, 46713912224, 0⟩, ⟨8, 174, 0, 2329176, 4490000, 0, 0, 0⟩]
private def mask_g4_2_8 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_8 : checkProfileCanon true 8 4 2 ivs_g4_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_8) (mask := mask_g4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_8_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_9_13 : statsWU 291 89 41 = (509355, 85087324, 29339723, 16901923192) := groupStats_291_89_41
private def ivs_g4_2_9 : List AQInterval := [⟨13, 277, 8, 1175909, 1661890, 50067385249, 48106576606, 0⟩, ⟨13, 272, 6, 1661891, 2357337, 191467948925, 188964606597, 0⟩, ⟨13, 189, 0, 2357338, 4490000, 0, 0, 0⟩]
private def mask_g4_2_9 (i : Nat) : Bool := (i == 13)
private def pSt_g4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (509355, 85087324, 29339723, 16901923192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_9 : checkProfileCanon true 9 4 2 ivs_g4_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_9) (mask := mask_g4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_13.symm)
    (by intro i hi; unfold mask_g4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_9_13.symm)
    (by decide +kernel)

private theorem hst_g4_2_10_13 : statsWU 290 89 41 = (507297, 84488446, 29218294, 16727649694) := groupStats_290_89_41
private def ivs_g4_2_10 : List AQInterval := [⟨13, 281, 8, 1306980, 1556747, 0, 0, 0⟩, ⟨13, 280, 7, 1556748, 2149319, 35483234438, 32152716437, 0⟩, ⟨13, 227, 2, 2149320, 4490000, 731776703946, 731362107343, 0⟩]
private def mask_g4_2_10 (i : Nat) : Bool := (i == 13)
private def pSt_g4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (507297, 84488446, 29218294, 16727649694)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_10 : checkProfileCanon true 10 4 2 ivs_g4_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_10) (mask := mask_g4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_13.symm)
    (by intro i hi; unfold mask_g4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_10_13.symm)
    (by decide +kernel)

private theorem hst_g4_2_11_12 : statsWU 294 96 45 = (590824, 100550710, 36687599, 20234415370) := groupStats_294_96_45
private def ivs_g4_2_11 : List AQInterval := [⟨12, 294, 8, 1438051, 1989018, 0, 0, 0⟩, ⟨12, 289, 6, 1989019, 2800042, 129127233350, 126965320079, 0⟩, ⟨12, 189, 0, 2800043, 4490000, 0, 0, 0⟩]
private def mask_g4_2_11 (i : Nat) : Bool := (i == 12)
private def pSt_g4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (590824, 100550710, 36687599, 20234415370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_11 : checkProfileCanon true 11 4 2 ivs_g4_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_11) (mask := mask_g4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_12.symm)
    (by intro i hi; unfold mask_g4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_11_12.symm)
    (by decide +kernel)

private theorem hst_g4_2_12_8 : statsWU 272 84 41 = (426888, 66736670, 23260237, 12396957034) := groupStats_272_84_41
private def ivs_g4_2_12 : List AQInterval := [⟨8, 271, 7, 1569122, 2031394, 0, 0, 0⟩, ⟨8, 259, 5, 2031395, 2895867, 65126778133, 63303852964, 0⟩, ⟨8, 174, 0, 2895868, 4490000, 0, 0, 0⟩]
private def mask_g4_2_12 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (426888, 66736670, 23260237, 12396957034)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_12 : checkProfileCanon true 12 4 2 ivs_g4_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_12) (mask := mask_g4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_12_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_13_13 : statsWU 287 89 41 = (501123, 82704160, 28854007, 16211986924) := groupStats_287_89_41
private def ivs_g4_2_13 : List AQInterval := [⟨13, 290, 7, 1700193, 2244725, 26542247001, 24829782300, 0⟩, ⟨13, 278, 5, 2244726, 3123223, 173908303810, 172337638793, 0⟩, ⟨13, 186, 0, 3123224, 4490000, 0, 0, 0⟩]
private def mask_g4_2_13 (i : Nat) : Bool := (i == 13)
private def pSt_g4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (501123, 82704160, 28854007, 16211986924)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_13 : checkProfileCanon true 13 4 2 ivs_g4_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_13) (mask := mask_g4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_13.symm)
    (by intro i hi; unfold mask_g4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_13_13.symm)
    (by decide +kernel)

private theorem hst_g4_2_14_12 : statsWU 291 96 45 = (583648, 98448142, 36230336, 19618358162) := groupStats_291_96_45
private def ivs_g4_2_14 : List AQInterval := [⟨12, 302, 7, 1831264, 2481071, 57268029529, 55311489297, 0⟩, ⟨12, 290, 5, 2481072, 3495079, 135768511458, 133760916190, 0⟩, ⟨12, 189, 0, 3495080, 4490000, 0, 0, 0⟩]
private def mask_g4_2_14 (i : Nat) : Bool := (i == 12)
private def pSt_g4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (583648, 98448142, 36230336, 19618358162)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_14 : checkProfileCanon true 14 4 2 ivs_g4_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_14) (mask := mask_g4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_12.symm)
    (by intro i hi; unfold mask_g4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_14_12.symm)
    (by decide +kernel)

private theorem hst_g4_2_15_4 : statsWU 259 87 40 = (426072, 64116784, 23916940, 11383185224) := groupStats_259_87_40
private def ivs_g4_2_15 : List AQInterval := [⟨4, 270, 6, 1962335, 2462307, 8862623673, 7649725014, 0⟩, ⟨4, 271, 5, 2462308, 3172286, 26401450477, 25396753474, 0⟩, ⟨4, 185, 0, 3172287, 4490000, 469328396352, 469336607790, 0⟩]
private def mask_g4_2_15 (i : Nat) : Bool := (i == 4)
private def pSt_g4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (426072, 64116784, 23916940, 11383185224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_15 : checkProfileCanon true 15 4 2 ivs_g4_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_15) (mask := mask_g4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_4.symm)
    (by intro i hi; unfold mask_g4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_15_4.symm)
    (by decide +kernel)

private theorem hst_g4_2_16_8 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) := groupStats_268_84_41
private def ivs_g4_2_16 : List AQInterval := [⟨8, 279, 6, 2093406, 2713856, 2900501263, 1593120487, 0⟩, ⟨8, 263, 4, 2713857, 3895036, 85183915126, 83422142222, 0⟩, ⟨8, 174, 0, 3895037, 4490000, 0, 0, 0⟩]
private def mask_g4_2_16 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419496, 64737134, 22847601, 11856073306)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_16 : checkProfileCanon true 16 4 2 ivs_g4_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_16) (mask := mask_g4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_16_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_17_2 : statsWU 193 67 29 = (187785, 21148725, 8056380, 2803765185) := groupStats_193_67_29
private def ivs_g4_2_17 : List AQInterval := [⟨2, 204, 4, 2224477, 2794495, 37551206035, 36984961538, 0⟩, ⟨2, 199, 3, 2794496, 3857134, 50560784724, 50176045026, 0⟩, ⟨2, 129, 0, 3857135, 4490000, 0, 0, 0⟩]
private def mask_g4_2_17 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187785, 21148725, 8056380, 2803765185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_17 : checkProfileCanon true 17 4 2 ivs_g4_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_17) (mask := mask_g4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_17_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_18_2 : statsWU 192 67 29 = (186615, 20922915, 8004715, 2760183855) := groupStats_192_67_29
private def ivs_g4_2_18 : List AQInterval := [⟨2, 210, 4, 2355548, 3044533, 17630403371, 17254560488, 0⟩, ⟨2, 205, 3, 3044534, 4239591, 19103287007, 18792584543, 0⟩, ⟨2, 124, 0, 4239592, 4490000, 0, 0, 0⟩]
private def mask_g4_2_18 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (186615, 20922915, 8004715, 2760183855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_18 : checkProfileCanon true 18 4 2 ivs_g4_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_18) (mask := mask_g4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_18_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_19_2 : statsWU 191 67 29 = (185445, 20698275, 7953050, 2717052975) := groupStats_191_67_29
private def ivs_g4_2_19 : List AQInterval := [⟨2, 214, 4, 2486619, 3198554, 0, 0, 0⟩, ⟨2, 182, 2, 3198555, 4439251, 150500571159, 150159782859, 0⟩, ⟨2, 123, 0, 4439252, 4490000, 0, 0, 0⟩]
private def mask_g4_2_19 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185445, 20698275, 7953050, 2717052975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_19 : checkProfileCanon true 19 4 2 ivs_g4_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_19) (mask := mask_g4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_19_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_20_8 : statsWU 264 84 41 = (412104, 62767166, 22434965, 11331067594) := groupStats_264_84_41
private def ivs_g4_2_20 : List AQInterval := [⟨8, 281, 5, 2617690, 3376214, 39227839165, 37374033189, 0⟩, ⟨8, 247, 3, 3376215, 4490000, 43618178351, 43110772892, 0⟩]
private def mask_g4_2_20 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (412104, 62767166, 22434965, 11331067594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_20 : checkProfileCanon true 20 4 2 ivs_g4_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_20) (mask := mask_g4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_20_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_21_8 : statsWU 263 84 41 = (410256, 62279294, 22331806, 11202269386) := groupStats_263_84_41
private def ivs_g4_2_21 : List AQInterval := [⟨8, 287, 5, 2748761, 3584465, 17844748605, 16803494986, 0⟩, ⟨8, 247, 3, 3584466, 4490000, 0, 0, 0⟩]
private def mask_g4_2_21 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (410256, 62279294, 22331806, 11202269386)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_21 : checkProfileCanon true 21 4 2 ivs_g4_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_21) (mask := mask_g4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_21_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_22_8 : statsWU 262 84 41 = (408408, 61793270, 22228647, 11074445074) := groupStats_262_84_41
private def ivs_g4_2_22 : List AQInterval := [⟨8, 292, 5, 2879832, 3736700, 0, 0, 0⟩, ⟨8, 228, 2, 3736701, 4490000, 206040105140, 205517149468, 0⟩]
private def mask_g4_2_22 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (408408, 61793270, 22228647, 11074445074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_22 : checkProfileCanon true 22 4 2 ivs_g4_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_22) (mask := mask_g4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_22_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_23_8 : statsWU 261 84 41 = (406560, 61309094, 22125488, 10947590962) := groupStats_261_84_41
private def ivs_g4_2_23 : List AQInterval := [⟨8, 296, 5, 3010903, 3699032, 0, 0, 0⟩, ⟨8, 248, 3, 3699033, 4490000, 1350618192, 926148857, 0⟩]
private def mask_g4_2_23 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (406560, 61309094, 22125488, 10947590962)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_23 : checkProfileCanon true 23 4 2 ivs_g4_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_23) (mask := mask_g4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_23_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_24_2 : statsWU 186 67 29 = (179595, 19592625, 7694725, 2508073425) := groupStats_186_67_29
private def ivs_g4_2_24 : List AQInterval := [⟨2, 208, 3, 3141974, 4153939, 36933490700, 36598078916, 0⟩, ⟨2, 166, 1, 4153940, 4490000, 239483828266, 239314032067, 0⟩]
private def mask_g4_2_24 (i : Nat) : Bool := (i == 2)
private def pSt_g4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (179595, 19592625, 7694725, 2508073425)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_24 : checkProfileCanon true 24 4 2 ivs_g4_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_24) (mask := mask_g4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_2.symm)
    (by intro i hi; unfold mask_g4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_24_2.symm)
    (by decide +kernel)

private theorem hst_g4_2_25_8 : statsWU 259 84 41 = (402864, 60346286, 21919170, 10696778554) := groupStats_259_84_41
private def ivs_g4_2_25 : List AQInterval := [⟨8, 274, 4, 3273045, 4107792, 51618837486, 50543780909, 0⟩, ⟨8, 231, 2, 4107793, 4490000, 173119735301, 172536251484, 0⟩]
private def mask_g4_2_25 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (402864, 60346286, 21919170, 10696778554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_25 : checkProfileCanon true 25 4 2 ivs_g4_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_25) (mask := mask_g4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_25_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_26_8 : statsWU 258 84 41 = (401016, 59867654, 21816011, 10572812866) := groupStats_258_84_41
private def ivs_g4_2_26 : List AQInterval := [⟨8, 281, 4, 3404116, 4412130, 37774952072, 36745388957, 0⟩, ⟨8, 229, 2, 4412131, 4490000, 134462311869, 134150736097, 0⟩]
private def mask_g4_2_26 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (401016, 59867654, 21816011, 10572812866)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_26 : checkProfileCanon true 26 4 2 ivs_g4_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_26) (mask := mask_g4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_26_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_27_8 : statsWU 257 84 41 = (399168, 59390870, 21712852, 10449802594) := groupStats_257_84_41
private def ivs_g4_2_27 : List AQInterval := [⟨8, 282, 4, 3535187, 4490000, 784895076, 21932862, 0⟩]
private def mask_g4_2_27 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (399168, 59390870, 21712852, 10449802594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_27 : checkProfileCanon true 27 4 2 ivs_g4_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_27) (mask := mask_g4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_27_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_28_8 : statsWU 256 84 41 = (397320, 58915934, 21609693, 10327744042) := groupStats_256_84_41
private def ivs_g4_2_28 : List AQInterval := [⟨8, 283, 4, 3666258, 4490000, 0, 0, 0⟩]
private def mask_g4_2_28 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (397320, 58915934, 21609693, 10327744042)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_28 : checkProfileCanon true 28 4 2 ivs_g4_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_28) (mask := mask_g4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_28_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_29_8 : statsWU 255 84 41 = (395472, 58442846, 21506534, 10206633514) := groupStats_255_84_41
private def ivs_g4_2_29 : List AQInterval := [⟨8, 284, 4, 3797329, 4490000, 0, 0, 0⟩]
private def mask_g4_2_29 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (395472, 58442846, 21506534, 10206633514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_29 : checkProfileCanon true 29 4 2 ivs_g4_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_29) (mask := mask_g4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_29_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_30_8 : statsWU 254 84 41 = (393624, 57971606, 21403375, 10086467314) := groupStats_254_84_41
private def ivs_g4_2_30 : List AQInterval := [⟨8, 286, 4, 3928400, 4490000, 0, 0, 0⟩]
private def mask_g4_2_30 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (393624, 57971606, 21403375, 10086467314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_30 : checkProfileCanon true 30 4 2 ivs_g4_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_30) (mask := mask_g4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_30_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_31_8 : statsWU 253 84 41 = (391776, 57502214, 21300216, 9967241746) := groupStats_253_84_41
private def ivs_g4_2_31 : List AQInterval := [⟨8, 287, 4, 4059471, 4490000, 0, 0, 0⟩]
private def mask_g4_2_31 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (391776, 57502214, 21300216, 9967241746)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_31 : checkProfileCanon true 31 4 2 ivs_g4_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_31) (mask := mask_g4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_31_8.symm)
    (by decide +kernel)

private theorem hst_g4_2_32_8 : statsWU 252 84 41 = (389928, 57034670, 21197057, 9848953114) := groupStats_252_84_41
private def ivs_g4_2_32 : List AQInterval := [⟨8, 291, 4, 4190542, 4490000, 0, 0, 0⟩]
private def mask_g4_2_32 (i : Nat) : Bool := (i == 8)
private def pSt_g4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (389928, 57034670, 21197057, 9848953114)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_2_32 : checkProfileCanon true 32 4 2 ivs_g4_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_2) (ySt := yStLit) (pSt := pSt_g4_2_32) (mask := mask_g4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_2_8.symm)
    (by intro i hi; unfold mask_g4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_2_32_8.symm)
    (by decide +kernel)

theorem groupHi_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g4_2_2, hpr_g4_2_2⟩
  | 3 => exact ⟨ivs_g4_2_3, hpr_g4_2_3⟩
  | 4 => exact ⟨ivs_g4_2_4, hpr_g4_2_4⟩
  | 5 => exact ⟨ivs_g4_2_5, hpr_g4_2_5⟩
  | 6 => exact ⟨ivs_g4_2_6, hpr_g4_2_6⟩
  | 7 => exact ⟨ivs_g4_2_7, hpr_g4_2_7⟩
  | 8 => exact ⟨ivs_g4_2_8, hpr_g4_2_8⟩
  | 9 => exact ⟨ivs_g4_2_9, hpr_g4_2_9⟩
  | 10 => exact ⟨ivs_g4_2_10, hpr_g4_2_10⟩
  | 11 => exact ⟨ivs_g4_2_11, hpr_g4_2_11⟩
  | 12 => exact ⟨ivs_g4_2_12, hpr_g4_2_12⟩
  | 13 => exact ⟨ivs_g4_2_13, hpr_g4_2_13⟩
  | 14 => exact ⟨ivs_g4_2_14, hpr_g4_2_14⟩
  | 15 => exact ⟨ivs_g4_2_15, hpr_g4_2_15⟩
  | 16 => exact ⟨ivs_g4_2_16, hpr_g4_2_16⟩
  | 17 => exact ⟨ivs_g4_2_17, hpr_g4_2_17⟩
  | 18 => exact ⟨ivs_g4_2_18, hpr_g4_2_18⟩
  | 19 => exact ⟨ivs_g4_2_19, hpr_g4_2_19⟩
  | 20 => exact ⟨ivs_g4_2_20, hpr_g4_2_20⟩
  | 21 => exact ⟨ivs_g4_2_21, hpr_g4_2_21⟩
  | 22 => exact ⟨ivs_g4_2_22, hpr_g4_2_22⟩
  | 23 => exact ⟨ivs_g4_2_23, hpr_g4_2_23⟩
  | 24 => exact ⟨ivs_g4_2_24, hpr_g4_2_24⟩
  | 25 => exact ⟨ivs_g4_2_25, hpr_g4_2_25⟩
  | 26 => exact ⟨ivs_g4_2_26, hpr_g4_2_26⟩
  | 27 => exact ⟨ivs_g4_2_27, hpr_g4_2_27⟩
  | 28 => exact ⟨ivs_g4_2_28, hpr_g4_2_28⟩
  | 29 => exact ⟨ivs_g4_2_29, hpr_g4_2_29⟩
  | 30 => exact ⟨ivs_g4_2_30, hpr_g4_2_30⟩
  | 31 => exact ⟨ivs_g4_2_31, hpr_g4_2_31⟩
  | 32 => exact ⟨ivs_g4_2_32, hpr_g4_2_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
