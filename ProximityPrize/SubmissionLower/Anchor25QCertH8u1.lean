import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g8_1_0 := baseRank_92_46
private abbrev pT_g8_1_0 := tailRank_92_46
private theorem hpT_g8_1_0 : buildWUTables 92 46 = (pB_g8_1_0, pT_g8_1_0) := rank_eq_92_46
private abbrev pB_g8_1_1 := baseRank_63_30
private abbrev pT_g8_1_1 := tailRank_63_30
private theorem hpT_g8_1_1 : buildWUTables 63 30 = (pB_g8_1_1, pT_g8_1_1) := rank_eq_63_30
private abbrev pB_g8_1_2 := baseRank_85_42
private abbrev pT_g8_1_2 := tailRank_85_42
private theorem hpT_g8_1_2 : buildWUTables 85 42 = (pB_g8_1_2, pT_g8_1_2) := rank_eq_85_42
private abbrev pB_g8_1_8 := baseRank_72_35
private abbrev pT_g8_1_8 := tailRank_72_35
private theorem hpT_g8_1_8 : buildWUTables 72 35 = (pB_g8_1_8, pT_g8_1_8) := rank_eq_72_35
private abbrev pB_g8_1_11 := baseRank_80_42
private abbrev pT_g8_1_11 := tailRank_80_42
private theorem hpT_g8_1_11 : buildWUTables 80 42 = (pB_g8_1_11, pT_g8_1_11) := rank_eq_80_42
private abbrev pB_g8_1_21 := baseRank_83_41
private abbrev pT_g8_1_21 := tailRank_83_41
private theorem hpT_g8_1_21 : buildWUTables 83 41 = (pB_g8_1_21, pT_g8_1_21) := rank_eq_83_41
private abbrev pB_g8_1_14 := baseRank_71_35
private abbrev pT_g8_1_14 := tailRank_71_35
private theorem hpT_g8_1_14 : buildWUTables 71 35 = (pB_g8_1_14, pT_g8_1_14) := rank_eq_71_35
private abbrev pB_g8_1_16 := baseRank_76_37
private abbrev pT_g8_1_16 := tailRank_76_37
private theorem hpT_g8_1_16 : buildWUTables 76 37 = (pB_g8_1_16, pT_g8_1_16) := rank_eq_76_37
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 14 => (pB_g8_1_14, pT_g8_1_14)
  | 16 => (pB_g8_1_16, pT_g8_1_16)
  | 0 => (pB_g8_1_0, pT_g8_1_0)
  | 1 => (pB_g8_1_1, pT_g8_1_1)
  | 2 => (pB_g8_1_2, pT_g8_1_2)
  | 8 => (pB_g8_1_8, pT_g8_1_8)
  | 11 => (pB_g8_1_11, pT_g8_1_11)
  | 21 => (pB_g8_1_21, pT_g8_1_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_2 : statsWU 293 85 42 = (475838, 79523598, 26288394, 15873172392) := groupStats_293_85_42
private def ivs_g8_1_7 : List AQInterval := [⟨2, 261, 5, 900879, 1953360, 0, 0, 0⟩, ⟨2, 246, 3, 1953361, 3404334, 228882106054, 228419413670, 0⟩, ⟨2, 247, 3, 3404335, 3894306, 0, 0, 0⟩, ⟨2, 292, 3, 3894307, 6560000, 0, 0, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475838, 79523598, 26288394, 15873172392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_7 : checkProfileCanon true 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_7_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_8_2 : statsWU 292 85 42 = (473946, 78969242, 26181496, 15710746084) := groupStats_292_85_42
private def ivs_g8_1_8 : List AQInterval := [⟨2, 254, 5, 1031950, 1636198, 0, 0, 0⟩, ⟨2, 257, 4, 1636199, 2812221, 65592083248, 64981794998, 0⟩, ⟨2, 258, 4, 2812222, 2950332, 0, 0, 0⟩, ⟨2, 237, 2, 2950333, 6560000, 0, 0, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (473946, 78969242, 26181496, 15710746084)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_8 : checkProfileCanon true 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_8_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_9_2 : statsWU 291 85 42 = (472054, 78416778, 26074598, 15549426596) := groupStats_291_85_42
private theorem hst_g8_1_9_11 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_42
private def ivs_g8_1_9 : List AQInterval := [⟨2, 258, 5, 1163021, 1460135, 0, 0, 0⟩, ⟨11, 244, 4, 1460136, 2643843, 8628684740, 8104813465, 0⟩, ⟨2, 247, 2, 2643844, 5664409, 411839246082, 411488846736, 0⟩, ⟨2, 318, 3, 5664410, 6560000, 0, 0, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (472054, 78416778, 26074598, 15549426596)
  | 11 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_9 : checkProfileCanon true 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_9_2.symm | inr hi => subst hi; exact hst_g8_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_10_0 : statsWU 295 92 46 = (552250, 93752169, 32968338, 18893314129) := groupStats_295_92_46
private def ivs_g8_1_10 : List AQInterval := [⟨0, 266, 5, 1294092, 1900572, 0, 0, 0⟩, ⟨0, 265, 4, 1900573, 2903365, 150203002803, 149470880811, 0⟩, ⟨0, 266, 4, 2903366, 3158380, 0, 0, 0⟩, ⟨0, 242, 2, 3158381, 6560000, 0, 0, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552250, 93752169, 32968338, 18893314129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_10 : checkProfileCanon true 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_10_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_11_11 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_42
private def ivs_g8_1_11 : List AQInterval := [⟨11, 249, 4, 1425163, 2690124, 12488644921, 11948199293, 0⟩, ⟨11, 250, 4, 2690125, 2790363, 0, 0, 0⟩, ⟨11, 234, 2, 2790364, 5510710, 173301370545, 173017076463, 0⟩, ⟨11, 231, 2, 5510711, 6515348, 0, 0, 0⟩, ⟨11, 232, 2, 6515349, 6560000, 0, 0, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_11 : checkProfileCanon true 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_12_11 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private def ivs_g8_1_12 : List AQInterval := [⟨11, 253, 4, 1556234, 2817900, 0, 0, 0⟩, ⟨11, 254, 4, 2817901, 2847767, 0, 0, 0⟩, ⟨11, 233, 2, 2847768, 5359549, 171301374588, 171019082577, 0⟩, ⟨11, 231, 2, 5359550, 6390054, 0, 0, 0⟩, ⟨11, 233, 2, 6390055, 6560000, 0, 0, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_12 : checkProfileCanon true 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_13_2 : statsWU 287 85 42 = (464486, 76225842, 25647006, 14915141164) := groupStats_287_85_42
private def ivs_g8_1_13 : List AQInterval := [⟨2, 265, 4, 1687305, 2675307, 116500777556, 115842213709, 0⟩, ⟨2, 263, 4, 2675308, 2974089, 0, 0, 0⟩, ⟨2, 265, 3, 2974090, 4706117, 0, 0, 0⟩, ⟨2, 303, 3, 4706118, 6560000, 0, 0, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464486, 76225842, 25647006, 14915141164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_13 : checkProfileCanon true 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_13_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_14_2 : statsWU 286 85 42 = (462594, 75682838, 25540108, 14759299016) := groupStats_286_85_42
private def ivs_g8_1_14 : List AQInterval := [⟨2, 266, 4, 1818376, 2944056, 43953638856, 43328411496, 0⟩, ⟨2, 268, 4, 2944057, 3126862, 0, 0, 0⟩, ⟨2, 269, 3, 3126863, 4906136, 0, 0, 0⟩, ⟨2, 304, 3, 4906137, 6560000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462594, 75682838, 25540108, 14759299016)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_14 : checkProfileCanon true 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_14_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_15_2 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) := groupStats_285_85_42
private def ivs_g8_1_15 : List AQInterval := [⟨2, 269, 4, 1949447, 3084622, 11908847701, 11291107364, 0⟩, ⟨2, 272, 4, 3084623, 3221844, 0, 0, 0⟩, ⟨2, 242, 2, 3221845, 5067721, 315320895384, 315002043246, 0⟩, ⟨2, 242, 2, 5067722, 6164349, 0, 0, 0⟩, ⟨2, 305, 3, 6164350, 6560000, 0, 0, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_15 : checkProfileCanon true 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_15_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_16_2 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) := groupStats_284_85_42
private def ivs_g8_1_16 : List AQInterval := [⟨2, 274, 4, 2080518, 3226410, 0, 0, 0⟩, ⟨2, 276, 4, 3226411, 3289942, 0, 0, 0⟩, ⟨2, 243, 2, 3289943, 5165389, 293356099872, 293041754478, 0⟩, ⟨2, 243, 2, 5165390, 6141002, 0, 0, 0⟩, ⟨2, 307, 3, 6141003, 6560000, 0, 0, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_16 : checkProfileCanon true 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_16_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_17_2 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) := groupStats_283_85_42
private def ivs_g8_1_17 : List AQInterval := [⟨2, 280, 4, 2211589, 3252019, 0, 0, 0⟩, ⟨2, 275, 3, 3252020, 4954772, 81451652414, 80985955534, 0⟩, ⟨2, 274, 3, 4954773, 5085411, 0, 0, 0⟩, ⟨2, 308, 3, 5085412, 6560000, 0, 0, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456918, 74065178, 25219414, 14298262132)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_17 : checkProfileCanon true 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_17_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_18_0 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) := groupStats_287_92_46
private def ivs_g8_1_18 : List AQInterval := [⟨0, 284, 4, 2342660, 3333410, 57636532716, 56888070204, 0⟩, ⟨0, 283, 4, 3333411, 3522474, 0, 0, 0⟩, ⟨0, 282, 3, 3522475, 5277685, 76481894087, 75953957929, 0⟩, ⟨0, 282, 3, 5277686, 5415555, 0, 0, 0⟩, ⟨0, 306, 3, 5415556, 6559546, 0, 0, 0⟩, ⟨0, 307, 3, 6559547, 6560000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534578, 88600781, 31887338, 17391591749)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_18 : checkProfileCanon true 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_18_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_19_0 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) := groupStats_286_92_46
private def ivs_g8_1_19 : List AQInterval := [⟨0, 286, 4, 2473731, 3551152, 0, 0, 0⟩, ⟨0, 288, 4, 3551153, 3612813, 0, 0, 0⟩, ⟨0, 283, 3, 3612814, 5439167, 0, 0, 0⟩, ⟨0, 284, 3, 5439168, 5491898, 0, 0, 0⟩, ⟨0, 307, 3, 5491899, 6560000, 0, 0, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532369, 87966798, 31752213, 17209638628)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_19 : checkProfileCanon true 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_19_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_20_0 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) := groupStats_285_92_46
private def ivs_g8_1_20 : List AQInterval := [⟨0, 286, 4, 2604802, 3393294, 0, 0, 0⟩, ⟨0, 279, 3, 3393295, 4993750, 104648294087, 104116863535, 0⟩, ⟨0, 280, 3, 4993751, 5241584, 0, 0, 0⟩, ⟨0, 308, 3, 5241585, 6560000, 0, 0, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530160, 87335024, 31617088, 17028951264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_20 : checkProfileCanon true 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_20_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_21_0 : statsWU 284 92 46 = (527951, 86705459, 31481963, 16849525239) := groupStats_284_92_46
private theorem hst_g8_1_21_11 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_42
private def ivs_g8_1_21 : List AQInterval := [⟨0, 288, 4, 2735873, 2943420, 0, 0, 0⟩, ⟨11, 256, 3, 2943421, 4156044, 44747010550, 44345316422, 0⟩, ⟨11, 257, 3, 4156045, 4467529, 0, 0, 0⟩, ⟨11, 242, 2, 4467530, 6560000, 0, 0, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527951, 86705459, 31481963, 16849525239)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_21 : checkProfileCanon true 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_21_0.symm | inr hi => subst hi; exact hst_g8_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_22_0 : statsWU 283 92 46 = (525742, 86078103, 31346838, 16671356135) := groupStats_283_92_46
private theorem hst_g8_1_22_11 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_42
private theorem hst_g8_1_22_16 : statsWU 245 76 37 = (316160, 44543980, 15576808, 7455620900) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 37 = (57760, 3070780, 2530838, 176880500)) (by decide +kernel : tailPlate 76 37 = (1520, 76741)) (by decide +kernel)
private def ivs_g8_1_22 : List AQInterval := [⟨0, 292, 4, 2866944, 2938126, 0, 0, 0⟩, ⟨16, 246, 3, 2938127, 4702997, 45371948215, 45028160507, 0⟩, ⟨11, 245, 2, 4702998, 6560000, 0, 0, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 16))))
private def pSt_g8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525742, 86078103, 31346838, 16671356135)
  | 11 => (374863, 56368973, 19461060, 10082091675)
  | 16 => (316160, 44543980, 15576808, 7455620900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_22 : checkProfileCanon true 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_11.symm | inr hi => subst hi; exact hpT_g8_1_16.symm)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_22_11.symm | inr hi => subst hi; exact hst_g8_1_22_16.symm)
    (by decide +kernel)

private theorem hst_g8_1_23_11 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_42
private theorem hst_g8_1_23_14 : statsWU 251 71 35 = (288378, 41162352, 13306236, 7033719462) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 71 35 = (47286, 2346540, 1934730, 126192570)) (by decide +kernel : tailPlate 71 35 = (1332, 62826)) (by decide +kernel)
private def ivs_g8_1_23 : List AQInterval := [⟨14, 252, 3, 2998015, 4645199, 0, 0, 0⟩, ⟨11, 246, 2, 4645200, 6560000, 0, 0, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 11) || (((i == 14)))
private def pSt_g8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | 14 => (288378, 41162352, 13306236, 7033719462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_23 : checkProfileCanon true 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_11.symm | inr hi => subst hi; exact hpT_g8_1_14.symm)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_23_11.symm | inr hi => subst hi; exact hst_g8_1_23_14.symm)
    (by decide +kernel)

private theorem hst_g8_1_24_11 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_42
private def ivs_g8_1_24 : List AQInterval := [⟨11, 264, 3, 3129086, 4330429, 37494980720, 37082883604, 0⟩, ⟨11, 263, 3, 4330430, 4616968, 0, 0, 0⟩, ⟨11, 243, 2, 4616969, 6560000, 0, 0, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_24 : checkProfileCanon true 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_25_11 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_42
private def ivs_g8_1_25 : List AQInterval := [⟨11, 263, 3, 3260157, 4538879, 1639022573, 1250658514, 0⟩, ⟨11, 266, 3, 4538880, 4693590, 0, 0, 0⟩, ⟨11, 244, 2, 4693591, 6560000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_25 : checkProfileCanon true 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_26_11 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_42
private def ivs_g8_1_26 : List AQInterval := [⟨11, 268, 3, 3391228, 4703211, 0, 0, 0⟩, ⟨11, 244, 2, 4703212, 6560000, 0, 0, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_26 : checkProfileCanon true 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_27_2 : statsWU 273 85 42 = (437998, 68795958, 24150434, 12830628272) := groupStats_273_85_42
private theorem hst_g8_1_27_11 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_42
private def ivs_g8_1_27 : List AQInterval := [⟨11, 272, 3, 3522299, 4745689, 0, 0, 0⟩, ⟨2, 266, 2, 4745690, 6560000, 226338450549, 226012838295, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 2) || (((i == 11)))
private def pSt_g8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (437998, 68795958, 24150434, 12830628272)
  | 11 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_27 : checkProfileCanon true 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_27_2.symm | inr hi => subst hi; exact hst_g8_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_28_2 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) := groupStats_272_85_42
private def ivs_g8_1_28 : List AQInterval := [⟨2, 283, 3, 3653370, 4831159, 69426019214, 68948633860, 0⟩, ⟨2, 282, 3, 4831160, 5062813, 0, 0, 0⟩, ⟨2, 257, 2, 5062814, 6560000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436106, 68279442, 24043536, 12689619404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_28 : checkProfileCanon true 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_28_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_29_2 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) := groupStats_271_85_42
private def ivs_g8_1_29 : List AQInterval := [⟨2, 287, 3, 3784441, 5038180, 47771612618, 47294295151, 0⟩, ⟨2, 286, 3, 5038181, 5204155, 0, 0, 0⟩, ⟨2, 257, 2, 5204156, 6560000, 0, 0, 0⟩]
private def mask_g8_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434214, 67764818, 23936638, 12549641676)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_29 : checkProfileCanon true 29 8 1 ivs_g8_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_29) (mask := mask_g8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_29_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_30_2 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) := groupStats_270_85_42
private def ivs_g8_1_30 : List AQInterval := [⟨2, 288, 3, 3915512, 5232491, 0, 0, 0⟩, ⟨2, 289, 3, 5232492, 5278814, 0, 0, 0⟩, ⟨2, 258, 2, 5278815, 6560000, 0, 0, 0⟩]
private def mask_g8_1_30 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432322, 67252086, 23829740, 12410691304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_30 : checkProfileCanon true 30 8 1 ivs_g8_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_30) (mask := mask_g8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_30_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_31_2 : statsWU 269 85 42 = (430430, 66741246, 23722842, 12272764504) := groupStats_269_85_42
private def ivs_g8_1_31 : List AQInterval := [⟨2, 292, 3, 4046583, 5328715, 0, 0, 0⟩, ⟨2, 258, 2, 5328716, 6560000, 0, 0, 0⟩]
private def mask_g8_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (430430, 66741246, 23722842, 12272764504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_31 : checkProfileCanon true 31 8 1 ivs_g8_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_31) (mask := mask_g8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_32_2 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) := groupStats_268_85_42
private def ivs_g8_1_32 : List AQInterval := [⟨2, 296, 3, 4177654, 5310436, 0, 0, 0⟩, ⟨2, 259, 2, 5310437, 6560000, 0, 0, 0⟩]
private def mask_g8_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_32 : checkProfileCanon true 32 8 1 ivs_g8_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_32) (mask := mask_g8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g8_1_33_1 : statsWU 177 63 30 = (154411, 16004463, 6267704, 1948544029) := groupStats_177_63_30
private def ivs_g8_1_33 : List AQInterval := [⟨1, 206, 2, 4308725, 5416528, 0, 0, 0⟩, ⟨1, 171, 1, 5416529, 6560000, 89974261585, 89908148381, 0⟩]
private def mask_g8_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_g8_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154411, 16004463, 6267704, 1948544029)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_33 : checkProfileCanon true 33 8 1 ivs_g8_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_33) (mask := mask_g8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_1.symm)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_33_1.symm)
    (by decide +kernel)

private theorem hst_g8_1_34_0 : statsWU 271 92 46 = (499234, 78722133, 29725338, 14629758573) := groupStats_271_92_46
private def ivs_g8_1_34 : List AQInterval := [⟨0, 307, 3, 4439796, 5892928, 0, 0, 0⟩, ⟨0, 267, 2, 5892929, 6560000, 99800809440, 99474575484, 0⟩]
private def mask_g8_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499234, 78722133, 29725338, 14629758573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_34 : checkProfileCanon true 34 8 1 ivs_g8_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_34) (mask := mask_g8_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_35_0 : statsWU 270 92 46 = (497025, 78123494, 29590213, 14467527404) := groupStats_270_92_46
private def ivs_g8_1_35 : List AQInterval := [⟨0, 307, 3, 4570867, 5740975, 40195820, 0, 0⟩, ⟨0, 265, 2, 5740976, 6560000, 90565619808, 90244647690, 0⟩]
private def mask_g8_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497025, 78123494, 29590213, 14467527404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_35 : checkProfileCanon true 35 8 1 ivs_g8_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_35) (mask := mask_g8_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_36_0 : statsWU 269 92 46 = (494816, 77527064, 29455088, 14306491304) := groupStats_269_92_46
private def ivs_g8_1_36 : List AQInterval := [⟨0, 303, 3, 4701938, 5216253, 0, 0, 0⟩, ⟨0, 266, 2, 5216254, 6560000, 156066393888, 155727005337, 0⟩]
private def mask_g8_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494816, 77527064, 29455088, 14306491304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_36 : checkProfileCanon true 36 8 1 ivs_g8_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_36) (mask := mask_g8_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_37_0 : statsWU 268 92 46 = (492607, 76932843, 29319963, 14146645855) := groupStats_268_92_46
private theorem hst_g8_1_37_8 : statsWU 180 72 35 = (198360, 21266814, 9173478, 2650117074) := groupStats_180_72_35
private def ivs_g8_1_37 : List AQInterval := [⟨0, 307, 3, 4833009, 5035419, 0, 0, 0⟩, ⟨8, 206, 2, 5035420, 6560000, 0, 0, 0⟩]
private def mask_g8_1_37 (i : Nat) : Bool := (i == 0) || (((i == 8)))
private def pSt_g8_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492607, 76932843, 29319963, 14146645855)
  | 8 => (198360, 21266814, 9173478, 2650117074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_37 : checkProfileCanon true 37 8 1 ivs_g8_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_37) (mask := mask_g8_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_37_0.symm | inr hi => subst hi; exact hst_g8_1_37_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_38_8 : statsWU 179 72 35 = (196992, 21020574, 9108060, 2605793874) := groupStats_179_72_35
private def ivs_g8_1_38 : List AQInterval := [⟨8, 211, 2, 4964080, 6560000, 0, 0, 0⟩]
private def mask_g8_1_38 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196992, 21020574, 9108060, 2605793874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_38 : checkProfileCanon true 38 8 1 ivs_g8_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_38) (mask := mask_g8_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_38_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_39_21 : statsWU 235 83 41 = (351267, 48290935, 18834774, 7798853713) := groupStats_235_83_41
private def ivs_g8_1_39 : List AQInterval := [⟨21, 253, 2, 5095151, 6135778, 71191351035, 70919580318, 0⟩, ⟨21, 254, 2, 6135779, 6560000, 0, 0, 0⟩]
private def mask_g8_1_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (351267, 48290935, 18834774, 7798853713)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_39 : checkProfileCanon true 39 8 1 ivs_g8_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_39) (mask := mask_g8_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_40_21 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) := groupStats_234_83_41
private def ivs_g8_1_40 : List AQInterval := [⟨21, 257, 2, 5226222, 6560000, 49791351035, 49523828218, 0⟩]
private def mask_g8_1_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (349461, 47866525, 18735143, 7699117363)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_40 : checkProfileCanon true 40 8 1 ivs_g8_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_40) (mask := mask_g8_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_41_21 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) := groupStats_233_83_41
private def ivs_g8_1_41 : List AQInterval := [⟨21, 256, 2, 5357293, 6560000, 32541363766, 32282319281, 0⟩]
private def mask_g8_1_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347655, 47443921, 18635512, 7600228027)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_41 : checkProfileCanon true 41 8 1 ivs_g8_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_41) (mask := mask_g8_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_41_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_42_11 : statsWU 242 80 42 = (341243, 47879923, 17673460, 7937488685) := groupStats_242_80_42
private def ivs_g8_1_42 : List AQInterval := [⟨11, 261, 2, 5488364, 6560000, 43949366505, 43689144915, 0⟩]
private def mask_g8_1_42 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (341243, 47879923, 17673460, 7937488685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_42 : checkProfileCanon true 42 8 1 ivs_g8_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_42) (mask := mask_g8_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_42_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_43_11 : statsWU 241 80 42 = (339562, 47473121, 17584080, 7839042601) := groupStats_241_80_42
private def ivs_g8_1_43 : List AQInterval := [⟨11, 259, 2, 5619435, 6560000, 26069382680, 25819131745, 0⟩]
private def mask_g8_1_43 (i : Nat) : Bool := (i == 11)
private def pSt_g8_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (339562, 47473121, 17584080, 7839042601)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_43 : checkProfileCanon true 43 8 1 ivs_g8_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_43) (mask := mask_g8_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_43_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_44_0 : statsWU 261 92 46 = (477144, 72835148, 28374088, 13060694828) := groupStats_261_92_46
private def ivs_g8_1_44 : List AQInterval := [⟨0, 274, 2, 5750506, 6560000, 131794373169, 131449770420, 0⟩]
private def mask_g8_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (477144, 72835148, 28374088, 13060694828)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_44 : checkProfileCanon true 44 8 1 ivs_g8_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_44) (mask := mask_g8_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_45_0 : statsWU 260 92 46 = (474935, 72258599, 28238963, 12910215539) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 92 46 = (101614, 6554103, 5402838, 457720263)) (by decide +kernel : tailPlate 92 46 = (2209, 135125)) (by decide +kernel)
private def ivs_g8_1_45 : List AQInterval := [⟨0, 272, 2, 5881577, 6560000, 122632783524, 122293428321, 0⟩]
private def mask_g8_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (474935, 72258599, 28238963, 12910215539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_45 : checkProfileCanon true 45 8 1 ivs_g8_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_45) (mask := mask_g8_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_45 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_45 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g8_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_46_2 : statsWU 254 85 42 = (402050, 59305686, 22119372, 10324118024) := groupStats_254_85_42
private def ivs_g8_1_46 : List AQInterval := [⟨2, 273, 2, 6012648, 6560000, 72376881920, 72082824814, 0⟩]
private def mask_g8_1_46 (i : Nat) : Bool := (i == 2)
private def pSt_g8_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (402050, 59305686, 22119372, 10324118024)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_46 : checkProfileCanon true 46 8 1 ivs_g8_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_46) (mask := mask_g8_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_2.symm)
    (by intro i hi; unfold mask_g8_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_46_2.symm)
    (by decide +kernel)

theorem groupHi_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, hpr_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, hpr_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, hpr_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, hpr_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, hpr_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, hpr_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, hpr_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, hpr_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, hpr_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, hpr_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, hpr_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, hpr_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, hpr_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, hpr_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, hpr_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, hpr_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, hpr_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, hpr_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, hpr_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, hpr_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, hpr_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, hpr_g8_1_28⟩
  | 29 => exact ⟨ivs_g8_1_29, hpr_g8_1_29⟩
  | 30 => exact ⟨ivs_g8_1_30, hpr_g8_1_30⟩
  | 31 => exact ⟨ivs_g8_1_31, hpr_g8_1_31⟩
  | 32 => exact ⟨ivs_g8_1_32, hpr_g8_1_32⟩
  | 33 => exact ⟨ivs_g8_1_33, hpr_g8_1_33⟩
  | 34 => exact ⟨ivs_g8_1_34, hpr_g8_1_34⟩
  | 35 => exact ⟨ivs_g8_1_35, hpr_g8_1_35⟩
  | 36 => exact ⟨ivs_g8_1_36, hpr_g8_1_36⟩
  | 37 => exact ⟨ivs_g8_1_37, hpr_g8_1_37⟩
  | 38 => exact ⟨ivs_g8_1_38, hpr_g8_1_38⟩
  | 39 => exact ⟨ivs_g8_1_39, hpr_g8_1_39⟩
  | 40 => exact ⟨ivs_g8_1_40, hpr_g8_1_40⟩
  | 41 => exact ⟨ivs_g8_1_41, hpr_g8_1_41⟩
  | 42 => exact ⟨ivs_g8_1_42, hpr_g8_1_42⟩
  | 43 => exact ⟨ivs_g8_1_43, hpr_g8_1_43⟩
  | 44 => exact ⟨ivs_g8_1_44, hpr_g8_1_44⟩
  | 45 => exact ⟨ivs_g8_1_45, hpr_g8_1_45⟩
  | 46 => exact ⟨ivs_g8_1_46, hpr_g8_1_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
