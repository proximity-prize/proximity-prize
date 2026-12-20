import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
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

private abbrev pB_g9_1_0 := baseRank_91_46
private abbrev pT_g9_1_0 := tailRank_91_46
private theorem hpT_g9_1_0 : buildWUTables 91 46 = (pB_g9_1_0, pT_g9_1_0) := rank_eq_91_46
private abbrev pB_g9_1_2 := baseRank_84_42
private abbrev pT_g9_1_2 := tailRank_84_42
private theorem hpT_g9_1_2 : buildWUTables 84 42 = (pB_g9_1_2, pT_g9_1_2) := rank_eq_84_42
private abbrev pB_g9_1_7 := baseRank_74_37
private abbrev pT_g9_1_7 := tailRank_74_37
private theorem hpT_g9_1_7 : buildWUTables 74 37 = (pB_g9_1_7, pT_g9_1_7) := rank_eq_74_37
private abbrev pB_g9_1_8 := baseRank_71_35
private abbrev pT_g9_1_8 := tailRank_71_35
private theorem hpT_g9_1_8 : buildWUTables 71 35 = (pB_g9_1_8, pT_g9_1_8) := rank_eq_71_35
private abbrev pB_g9_1_11 := baseRank_79_42
private abbrev pT_g9_1_11 := tailRank_79_42
private theorem hpT_g9_1_11 : buildWUTables 79 42 = (pB_g9_1_11, pT_g9_1_11) := rank_eq_79_42
private abbrev pB_g9_1_16 := baseRank_75_37
private abbrev pT_g9_1_16 := tailRank_75_37
private theorem hpT_g9_1_16 : buildWUTables 75 37 = (pB_g9_1_16, pT_g9_1_16) := rank_eq_75_37
private abbrev pB_g9_1_21 := baseRank_82_41
private abbrev pT_g9_1_21 := tailRank_82_41
private theorem hpT_g9_1_21 : buildWUTables 82 41 = (pB_g9_1_21, pT_g9_1_21) := rank_eq_82_41
private def pTbl_g9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_1_0, pT_g9_1_0)
  | 2 => (pB_g9_1_2, pT_g9_1_2)
  | 7 => (pB_g9_1_7, pT_g9_1_7)
  | 8 => (pB_g9_1_8, pT_g9_1_8)
  | 11 => (pB_g9_1_11, pT_g9_1_11)
  | 16 => (pB_g9_1_16, pT_g9_1_16)
  | 21 => (pB_g9_1_21, pT_g9_1_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_1_8_2 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) := groupStats_292_84_42
private def ivs_g9_1_8 : List AQInterval := [⟨2, 254, 4, 1028465, 2391781, 67537648312, 66480377459, 0⟩, ⟨2, 239, 2, 2391782, 4929330, 343856196841, 343337364062, 0⟩, ⟨2, 306, 3, 4929331, 6560000, 0, 0, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464099, 77219787, 25344501, 15356142843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon true 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_8_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_2 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) := groupStats_291_84_42
private def ivs_g9_1_9 : List AQInterval := [⟨2, 258, 4, 1159536, 2546039, 42856517083, 41554920678, 0⟩, ⟨2, 241, 2, 2546040, 5099096, 326362061765, 325846532141, 0⟩, ⟨2, 308, 3, 5099097, 6560000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462250, 76679879, 25241258, 15198489707)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon true 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_9_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_2 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) := groupStats_290_84_42
private def ivs_g9_1_10 : List AQInterval := [⟨2, 261, 4, 1290607, 2676214, 14134859130, 13052423571, 0⟩, ⟨2, 242, 2, 2676215, 5178804, 308477317904, 307971904881, 0⟩, ⟨2, 310, 3, 5178805, 6560000, 0, 0, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460401, 76141820, 25138015, 15041914538)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon true 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_10_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_2 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) := groupStats_289_84_42
private def ivs_g9_1_11 : List AQInterval := [⟨2, 266, 4, 1421678, 2785037, 5594970388, 4681599497, 0⟩, ⟨2, 243, 2, 2785038, 5182206, 309640154686, 309070353064, 0⟩, ⟨2, 313, 3, 5182207, 6560000, 0, 0, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458552, 75605610, 25034772, 14886413638)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon true 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_11_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_2 : statsWU 288 84 42 = (456703, 75071249, 24931529, 14731983309) := groupStats_288_84_42
private def ivs_g9_1_12 : List AQInterval := [⟨2, 268, 4, 1552749, 2735892, 0, 0, 0⟩, ⟨2, 267, 3, 2735893, 4546044, 46163001162, 45399914534, 0⟩, ⟨2, 247, 2, 4546045, 6560000, 0, 0, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456703, 75071249, 24931529, 14731983309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon true 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_12_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_2 : statsWU 287 84 42 = (454854, 74538737, 24828286, 14578619853) := groupStats_287_84_42
private def ivs_g9_1_13 : List AQInterval := [⟨2, 262, 4, 1683820, 2412696, 0, 0, 0⟩, ⟨2, 258, 3, 2412697, 3885858, 107321291477, 106101258536, 0⟩, ⟨2, 247, 2, 3885859, 6560000, 0, 0, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454854, 74538737, 24828286, 14578619853)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon true 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_0 : statsWU 291 91 46 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_46
private def ivs_g9_1_14 : List AQInterval := [⟨0, 275, 4, 1814891, 3024384, 11977606783, 10897269333, 0⟩, ⟨0, 275, 3, 3024385, 4839620, 59908857978, 58877196164, 0⟩, ⟨0, 312, 3, 4839621, 6560000, 0, 0, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532933, 89276547, 31463586, 17749724887)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon true 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_14_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_0 : statsWU 290 91 46 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_46
private def ivs_g9_1_15 : List AQInterval := [⟨0, 278, 4, 1945962, 3020622, 0, 0, 0⟩, ⟨0, 274, 3, 3020623, 4771039, 52102924929, 51080767605, 0⟩, ⟨0, 254, 2, 4771040, 6560000, 0, 0, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530771, 88647405, 31332785, 17566644565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon true 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_15_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_0 : statsWU 289 91 46 = (528609, 88020425, 31201984, 17384820365) := groupStats_289_91_46
private theorem hst_g9_1_16_11 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_42
private def ivs_g9_1_16 : List AQInterval := [⟨0, 275, 4, 2077033, 2492652, 0, 0, 0⟩, ⟨11, 252, 3, 2492653, 4036883, 17923248559, 17148694632, 0⟩, ⟨11, 241, 2, 4036884, 6560000, 0, 0, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528609, 88020425, 31201984, 17384820365)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon true 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_16_0.symm | inr hi => subst hi; exact hst_g9_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_11 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_42
private def ivs_g9_1_17 : List AQInterval := [⟨11, 248, 3, 2208104, 3467321, 57219073259, 55782145468, 0⟩, ⟨11, 240, 2, 3467322, 5889050, 87918330843, 87369019900, 0⟩, ⟨11, 251, 2, 5889051, 6560000, 0, 0, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon true 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_11 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_42
private def ivs_g9_1_18 : List AQInterval := [⟨11, 252, 3, 2339175, 3767603, 37420111869, 36416851977, 0⟩, ⟨11, 246, 2, 3767604, 6475275, 66575023055, 66133444846, 0⟩, ⟨11, 258, 2, 6475276, 6560000, 0, 0, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon true 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_11 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_42
private def ivs_g9_1_19 : List AQInterval := [⟨11, 255, 3, 2470246, 3962260, 22269369162, 21361442840, 0⟩, ⟨11, 244, 2, 3962261, 6560000, 10205172550, 9852217273, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon true 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_11 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_42
private def ivs_g9_1_20 : List AQInterval := [⟨11, 258, 3, 2601317, 4112181, 11218947513, 10494968569, 0⟩, ⟨11, 244, 2, 4112182, 6560000, 0, 0, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon true 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_11 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_42
private def ivs_g9_1_21 : List AQInterval := [⟨11, 261, 3, 2732388, 4241407, 1816053190, 1221620283, 0⟩, ⟨11, 245, 2, 4241408, 6560000, 0, 0, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon true 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_2 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) := groupStats_278_84_42
private def ivs_g9_1_22 : List AQInterval := [⟨2, 270, 3, 2863459, 4123045, 84265855293, 83122450868, 0⟩, ⟨2, 259, 2, 4123046, 6432996, 168027762960, 167360936286, 0⟩, ⟨2, 268, 2, 6432997, 6560000, 0, 0, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438213, 69829334, 23899099, 13245747864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon true 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_22_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_2 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private def ivs_g9_1_23 : List AQInterval := [⟨2, 275, 3, 2994530, 4373539, 65481419527, 64431746897, 0⟩, ⟨2, 257, 2, 4373540, 6560000, 33728637418, 33308227704, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436364, 69315312, 23795856, 13102849748)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon true 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_23_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_2 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private def ivs_g9_1_24 : List AQInterval := [⟨2, 278, 3, 3125601, 4554308, 40428575703, 39581602411, 0⟩, ⟨2, 256, 2, 4554309, 6560000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon true 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_24_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_2 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private def ivs_g9_1_25 : List AQInterval := [⟨2, 281, 3, 3256672, 4710789, 19506479132, 18804693103, 0⟩, ⟨2, 257, 2, 4710790, 6560000, 0, 0, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon true 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_25_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_2 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private def ivs_g9_1_26 : List AQInterval := [⟨2, 284, 3, 3387743, 4823989, 4846799327, 4143033467, 0⟩, ⟨2, 257, 2, 4823990, 6560000, 0, 0, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon true 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_26_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_2 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) := groupStats_273_84_42
private def ivs_g9_1_27 : List AQInterval := [⟨2, 287, 3, 3518814, 4841623, 0, 0, 0⟩, ⟨2, 258, 2, 4841624, 6560000, 0, 0, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428968, 67277714, 23382884, 12541482254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon true 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_27_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_2 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) := groupStats_272_84_42
private def ivs_g9_1_28 : List AQInterval := [⟨2, 283, 3, 3649885, 4407469, 0, 0, 0⟩, ⟨2, 259, 2, 4407470, 6173309, 160922133730, 159857661208, 0⟩, ⟨2, 265, 2, 6173310, 6560000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427119, 66772937, 23279641, 12403678133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon true 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_29_0 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_46
private def ivs_g9_1_29 : List AQInterval := [⟨0, 296, 3, 3780956, 5325308, 686911923, 0, 0⟩, ⟨0, 261, 2, 5325309, 6560000, 0, 0, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_29 : checkProfileCanon true 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_30_0 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_46
private def ivs_g9_1_30 : List AQInterval := [⟨0, 299, 3, 3912027, 5310014, 0, 0, 0⟩, ⟨0, 262, 2, 5310015, 6560000, 0, 0, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_30 : checkProfileCanon true 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_31_0 : statsWU 274 91 46 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_46
private def ivs_g9_1_31 : List AQInterval := [⟨0, 295, 3, 4043098, 4998845, 0, 0, 0⟩, ⟨0, 262, 2, 4998846, 6560000, 0, 0, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_31 : checkProfileCanon true 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_0.symm)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g9_1_32_0 : statsWU 273 91 46 = (494017, 78282777, 29109168, 14642937373) := groupStats_273_91_46
private theorem hst_g9_1_32_11 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_42
private def ivs_g9_1_32 : List AQInterval := [⟨0, 297, 3, 4174169, 4541596, 0, 0, 0⟩, ⟨11, 251, 2, 4541597, 6243881, 58501371956, 57430909240, 0⟩, ⟨11, 255, 2, 6243882, 6560000, 0, 0, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494017, 78282777, 29109168, 14642937373)
  | 11 => (350140, 50808840, 17934220, 8750553740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_32 : checkProfileCanon true 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_32_0.symm | inr hi => subst hi; exact hst_g9_1_32_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_33_8 : statsWU 184 71 35 = (199134, 21707160, 9096894, 2759110350) := groupStats_184_71_35
private def ivs_g9_1_33 : List AQInterval := [⟨8, 207, 2, 4305240, 6560000, 0, 0, 0⟩]
private def mask_g9_1_33 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199134, 21707160, 9096894, 2759110350)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_33 : checkProfileCanon true 33 9 1 ivs_g9_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_33) (mask := mask_g9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_33_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_34_8 : statsWU 183 71 35 = (197802, 21462072, 9034068, 2714014158) := groupStats_183_71_35
private def ivs_g9_1_34 : List AQInterval := [⟨8, 210, 2, 4436311, 6560000, 0, 0, 0⟩]
private def mask_g9_1_34 (i : Nat) : Bool := (i == 8)
private def pSt_g9_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197802, 21462072, 9034068, 2714014158)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_34 : checkProfileCanon true 34 9 1 ivs_g9_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_34) (mask := mask_g9_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_8.symm)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_34_8.symm)
    (by decide +kernel)

private theorem hst_g9_1_35_7 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) := groupStats_188_74_37
private def ivs_g9_1_35 : List AQInterval := [⟨7, 211, 2, 4567382, 6560000, 0, 0, 0⟩]
private def mask_g9_1_35 (i : Nat) : Bool := (i == 7)
private def pSt_g9_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219488, 24518759, 10445174, 3187788479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_35 : checkProfileCanon true 35 9 1 ivs_g9_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_35) (mask := mask_g9_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_7.symm)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_35_7.symm)
    (by decide +kernel)

private theorem hst_g9_1_36_7 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) := groupStats_187_74_37
private def ivs_g9_1_36 : List AQInterval := [⟨7, 215, 2, 4698453, 6560000, 0, 0, 0⟩]
private def mask_g9_1_36 (i : Nat) : Bool := (i == 7)
private def pSt_g9_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218044, 24247287, 10374171, 3136751743)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_36 : checkProfileCanon true 36 9 1 ivs_g9_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_36) (mask := mask_g9_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_7.symm)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_36_7.symm)
    (by decide +kernel)

private theorem hst_g9_1_37_16 : statsWU 230 75 37 = (286767, 38172121, 13924625, 6011196269) := groupStats_230_75_37
private def ivs_g9_1_37 : List AQInterval := [⟨16, 246, 2, 4829524, 6560000, 44903844341, 44378160520, 0⟩]
private def mask_g9_1_37 (i : Nat) : Bool := (i == 16)
private def pSt_g9_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (286767, 38172121, 13924625, 6011196269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_37 : checkProfileCanon true 37 9 1 ivs_g9_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_37) (mask := mask_g9_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_16.symm)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_37_16.symm)
    (by decide +kernel)

private theorem hst_g9_1_38_21 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) := groupStats_236_82_41
private def ivs_g9_1_38 : List AQInterval := [⟨21, 256, 2, 4960595, 6308493, 48452786000, 47763919539, 0⟩, ⟨21, 255, 2, 6308494, 6560000, 0, 0, 0⟩]
private def mask_g9_1_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345744, 47626383, 18326098, 7717968783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_38 : checkProfileCanon true 38 9 1 ivs_g9_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_38) (mask := mask_g9_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_21.symm)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_1_39_21 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) := groupStats_235_82_41
private def ivs_g9_1_39 : List AQInterval := [⟨21, 258, 2, 5091666, 6560000, 29374610199, 28813691129, 0⟩]
private def mask_g9_1_39 (i : Nat) : Bool := (i == 21)
private def pSt_g9_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (343980, 47210079, 18229953, 7619721039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_39 : checkProfileCanon true 39 9 1 ivs_g9_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_39) (mask := mask_g9_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_21.symm)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_39_21.symm)
    (by decide +kernel)

private theorem hst_g9_1_40_11 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_42
private def ivs_g9_1_40 : List AQInterval := [⟨11, 259, 2, 5222737, 6560000, 21381038414, 20743937298, 0⟩]
private def mask_g9_1_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_40 : checkProfileCanon true 40 9 1 ivs_g9_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_40) (mask := mask_g9_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_41_11 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_42
private def ivs_g9_1_41 : List AQInterval := [⟨11, 259, 2, 5353808, 6560000, 8899311810, 8450812753, 0⟩]
private def mask_g9_1_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_41 : checkProfileCanon true 41 9 1 ivs_g9_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_41) (mask := mask_g9_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_41_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_42_11 : statsWU 242 79 42 = (333740, 46749840, 17073220, 7745815940) := groupStats_242_79_42
private def ivs_g9_1_42 : List AQInterval := [⟨11, 259, 2, 5484879, 6560000, 545731249, 14024559, 0⟩]
private def mask_g9_1_42 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (333740, 46749840, 17073220, 7745815940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_42 : checkProfileCanon true 42 9 1 ivs_g9_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_42) (mask := mask_g9_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_42_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_43_2 : statsWU 257 84 42 = (399384, 59423162, 21730996, 10455470038) := groupStats_257_84_42
private def ivs_g9_1_43 : List AQInterval := [⟨2, 275, 2, 5615950, 6560000, 76621999937, 75552592575, 0⟩]
private def mask_g9_1_43 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (399384, 59423162, 21730996, 10455470038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_43 : checkProfileCanon true 43 9 1 ivs_g9_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_43) (mask := mask_g9_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_43_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_44_2 : statsWU 256 84 42 = (397535, 58947969, 21627753, 10333345437) := groupStats_256_84_42
private def ivs_g9_1_44 : List AQInterval := [⟨2, 273, 2, 5747021, 6560000, 47461868776, 46791850091, 0⟩]
private def mask_g9_1_44 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397535, 58947969, 21627753, 10333345437)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_44 : checkProfileCanon true 44 9 1 ivs_g9_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_44) (mask := mask_g9_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_44_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_45_2 : statsWU 255 84 42 = (395686, 58474625, 21524510, 10212169373) := groupStats_255_84_42
private def ivs_g9_1_45 : List AQInterval := [⟨2, 273, 2, 5878092, 6560000, 24009720168, 23534371866, 0⟩]
private def mask_g9_1_45 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395686, 58474625, 21524510, 10212169373)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_45 : checkProfileCanon true 45 9 1 ivs_g9_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_45) (mask := mask_g9_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_45_2.symm)
    (by decide +kernel)

private theorem hst_g9_1_46_2 : statsWU 254 84 42 = (393837, 58003130, 21421267, 10091938148) := groupStats_254_84_42
private def ivs_g9_1_46 : List AQInterval := [⟨2, 273, 2, 6009163, 6560000, 17222299689, 16716363923, 0⟩]
private def mask_g9_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g9_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393837, 58003130, 21421267, 10091938148)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_46 : checkProfileCanon true 46 9 1 ivs_g9_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_46) (mask := mask_g9_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_2.symm)
    (by intro i hi; unfold mask_g9_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 46) :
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
  | _ + 47 => omega

end Koala7000.Anchor25QCert
