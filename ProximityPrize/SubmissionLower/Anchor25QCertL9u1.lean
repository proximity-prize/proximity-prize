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

private theorem hst_g9_1_8_0 : statsWU 297 91 46 = (545905, 93096801, 32248392, 18874827525) := groupStats_297_91_46
private theorem hst_g9_1_8_2 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) := groupStats_292_84_42
private theorem hst_g9_1_8_11 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_42
private def ivs_g9_1_8 : List AQInterval := [⟨2, 255, 4, 1032959, 1813165, 69399994947, 68754178770, 0⟩, ⟨2, 256, 4, 1813166, 1941574, 0, 0, 0⟩, ⟨0, 269, 4, 1941575, 2342776, 0, 0, 0⟩, ⟨11, 251, 3, 2342777, 3060819, 29591004556, 29189939276, 0⟩, ⟨11, 250, 3, 3060820, 3070927, 0, 0, 0⟩, ⟨11, 247, 2, 3070928, 6000000, 0, 0, 0⟩]
private def mask_g9_1_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545905, 93096801, 32248392, 18874827525)
  | 2 => (464099, 77219787, 25344501, 15356142843)
  | 11 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_8 : checkProfileCanon false 8 9 1 ivs_g9_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_8) (mask := mask_g9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_8_2.symm | inr hi => subst hi; exact hst_g9_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_9_2 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) := groupStats_291_84_42
private theorem hst_g9_1_9_11 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_42
private def ivs_g9_1_9 : List AQInterval := [⟨2, 258, 4, 1164030, 1953653, 38481603682, 37843091114, 0⟩, ⟨2, 260, 4, 1953654, 2074349, 0, 0, 0⟩, ⟨11, 242, 3, 2074350, 2517347, 36239040680, 35850997000, 0⟩, ⟨11, 254, 3, 2517348, 3237102, 16471004556, 16072543596, 0⟩, ⟨11, 254, 3, 3237103, 3279609, 0, 0, 0⟩, ⟨11, 248, 2, 3279610, 6000000, 0, 0, 0⟩]
private def mask_g9_1_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462250, 76679879, 25241258, 15198489707)
  | 11 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_9 : checkProfileCanon false 9 9 1 ivs_g9_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_9) (mask := mask_g9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_9_2.symm | inr hi => subst hi; exact hst_g9_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_10_2 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) := groupStats_290_84_42
private theorem hst_g9_1_10_11 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_42
private def ivs_g9_1_10 : List AQInterval := [⟨2, 264, 4, 1295101, 2073179, 46107151688, 45447051451, 0⟩, ⟨2, 263, 4, 2073180, 2157874, 0, 0, 0⟩, ⟨11, 245, 3, 2157875, 2686424, 39385022573, 38989165933, 0⟩, ⟨11, 245, 3, 2686425, 2720529, 6979058850, 6604036770, 0⟩, ⟨11, 258, 3, 2720530, 3459366, 0, 0, 0⟩, ⟨11, 250, 2, 3459367, 6000000, 0, 0, 0⟩]
private def mask_g9_1_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460401, 76141820, 25138015, 15041914538)
  | 11 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_10 : checkProfileCanon false 10 9 1 ivs_g9_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_10) (mask := mask_g9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_10_2.symm | inr hi => subst hi; exact hst_g9_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_11_2 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) := groupStats_289_84_42
private theorem hst_g9_1_11_11 : statsWU 273 79 42 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_42
private def ivs_g9_1_11 : List AQInterval := [⟨2, 266, 4, 1426172, 2225068, 0, 0, 0⟩, ⟨2, 267, 4, 2225069, 2246518, 0, 0, 0⟩, ⟨11, 247, 3, 2246519, 2820659, 25199028600, 24808380600, 0⟩, ⟨11, 248, 3, 2820660, 2907632, 0, 0, 0⟩, ⟨2, 271, 3, 2907633, 3575890, 60018039094, 59549713280, 0⟩, ⟨2, 271, 3, 3575891, 3645969, 0, 0, 0⟩, ⟨2, 258, 2, 3645970, 6000000, 0, 0, 0⟩]
private def mask_g9_1_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458552, 75605610, 25034772, 14886413638)
  | 11 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_11 : checkProfileCanon false 11 9 1 ivs_g9_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_11) (mask := mask_g9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_11_2.symm | inr hi => subst hi; exact hst_g9_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_12_0 : statsWU 293 91 46 = (537257, 90541317, 31725188, 18119671193) := groupStats_293_91_46
private theorem hst_g9_1_12_2 : statsWU 288 84 42 = (456703, 75071249, 24931529, 14731983309) := groupStats_288_84_42
private theorem hst_g9_1_12_11 : statsWU 272 79 42 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_42
private def ivs_g9_1_12 : List AQInterval := [⟨2, 269, 4, 1557243, 2255831, 0, 0, 0⟩, ⟨11, 246, 3, 2255832, 2746808, 24151034636, 23762990956, 0⟩, ⟨11, 248, 3, 2746809, 2891562, 0, 0, 0⟩, ⟨2, 271, 3, 2891563, 3565405, 60018039094, 59549713280, 0⟩, ⟨0, 267, 2, 3565406, 4968407, 437314276284, 436893306615, 0⟩, ⟨0, 264, 2, 4968408, 6000000, 0, 0, 0⟩]
private def mask_g9_1_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537257, 90541317, 31725188, 18119671193)
  | 2 => (456703, 75071249, 24931529, 14731983309)
  | 11 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_12 : checkProfileCanon false 12 9 1 ivs_g9_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_12) (mask := mask_g9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_12_2.symm | inr hi => subst hi; exact hst_g9_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_13_0 : statsWU 292 91 46 = (535095, 89907851, 31594387, 17934065655) := groupStats_292_91_46
private theorem hst_g9_1_13_2 : statsWU 287 84 42 = (454854, 74538737, 24828286, 14578619853) := groupStats_287_84_42
private theorem hst_g9_1_13_11 : statsWU 271 79 42 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_42
private def ivs_g9_1_13 : List AQInterval := [⟨0, 270, 4, 1688314, 2132612, 90766112989, 90005708717, 0⟩, ⟨0, 273, 4, 2132613, 2427998, 0, 0, 0⟩, ⟨11, 250, 3, 2427999, 2991036, 12079028600, 11690984920, 0⟩, ⟨11, 250, 3, 2991037, 3004472, 0, 0, 0⟩, ⟨2, 273, 3, 3004473, 3697513, 33976445748, 33513992358, 0⟩, ⟨2, 273, 3, 3697514, 3736814, 0, 0, 0⟩, ⟨0, 269, 2, 3736815, 5127350, 416559076284, 416140681557, 0⟩, ⟨0, 266, 2, 5127351, 6000000, 0, 0, 0⟩]
private def mask_g9_1_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535095, 89907851, 31594387, 17934065655)
  | 2 => (454854, 74538737, 24828286, 14578619853)
  | 11 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_13 : checkProfileCanon false 13 9 1 ivs_g9_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_13) (mask := mask_g9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_13_2.symm | inr hi => subst hi; exact hst_g9_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_14_0 : statsWU 291 91 46 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_46
private theorem hst_g9_1_14_2 : statsWU 286 84 42 = (453005, 74008074, 24725043, 14426319572) := groupStats_286_84_42
private theorem hst_g9_1_14_11 : statsWU 270 79 42 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_42
private def ivs_g9_1_14 : List AQInterval := [⟨0, 277, 4, 1819385, 2484897, 21082922834, 20335072099, 0⟩, ⟨0, 277, 4, 2484898, 2530742, 0, 0, 0⟩, ⟨11, 253, 3, 2530743, 3130631, 15337010550, 14941154307, 0⟩, ⟨11, 253, 3, 3130632, 3165314, 0, 0, 0⟩, ⟨2, 276, 3, 3165315, 3883111, 0, 0, 0⟩, ⟨0, 270, 2, 3883112, 5222383, 391112681276, 390699425317, 0⟩, ⟨0, 268, 2, 5222384, 6000000, 0, 0, 0⟩]
private def mask_g9_1_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532933, 89276547, 31463586, 17749724887)
  | 2 => (453005, 74008074, 24725043, 14426319572)
  | 11 => (379660, 58528320, 19484020, 10769992340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_14 : checkProfileCanon false 14 9 1 ivs_g9_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_14) (mask := mask_g9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_14_2.symm | inr hi => subst hi; exact hst_g9_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_15_0 : statsWU 290 91 46 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_46
private theorem hst_g9_1_15_2 : statsWU 285 84 42 = (451156, 73479260, 24621800, 14275078768) := groupStats_285_84_42
private theorem hst_g9_1_15_11 : statsWU 269 79 42 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_42
private def ivs_g9_1_15 : List AQInterval := [⟨0, 280, 4, 1950456, 2548998, 0, 0, 0⟩, ⟨11, 254, 3, 2548999, 3162936, 16451004556, 16052547566, 0⟩, ⟨11, 254, 3, 3162937, 3206419, 0, 0, 0⟩, ⟨2, 277, 3, 3206420, 3906337, 12683639094, 12221185704, 0⟩, ⟨2, 277, 3, 3906338, 3922068, 0, 0, 0⟩, ⟨0, 267, 2, 3922069, 5120108, 317605516623, 317215412910, 0⟩, ⟨0, 267, 2, 5120109, 6000000, 0, 0, 0⟩]
private def mask_g9_1_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530771, 88647405, 31332785, 17566644565)
  | 2 => (451156, 73479260, 24621800, 14275078768)
  | 11 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_15 : checkProfileCanon false 15 9 1 ivs_g9_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_15) (mask := mask_g9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_15_2.symm | inr hi => subst hi; exact hst_g9_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_16_0 : statsWU 289 91 46 = (528609, 88020425, 31201984, 17384820365) := groupStats_289_91_46
private theorem hst_g9_1_16_2 : statsWU 284 84 42 = (449307, 72952295, 24518557, 14124893743) := groupStats_284_84_42
private theorem hst_g9_1_16_11 : statsWU 268 79 42 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_42
private def ivs_g9_1_16 : List AQInterval := [⟨0, 278, 4, 2081527, 2498797, 0, 0, 0⟩, ⟨11, 252, 3, 2498798, 3053345, 14223016556, 13829765824, 0⟩, ⟨11, 254, 3, 3053346, 3191986, 0, 0, 0⟩, ⟨2, 275, 3, 3191987, 3810071, 0, 0, 0⟩, ⟨0, 292, 3, 3810072, 4574653, 0, 0, 0⟩, ⟨0, 293, 3, 4574654, 4619325, 0, 0, 0⟩, ⟨0, 267, 2, 4619326, 6000000, 0, 0, 0⟩]
private def mask_g9_1_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528609, 88020425, 31201984, 17384820365)
  | 2 => (449307, 72952295, 24518557, 14124893743)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_16 : checkProfileCanon false 16 9 1 ivs_g9_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_16) (mask := mask_g9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_16_2.symm | inr hi => subst hi; exact hst_g9_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_17_0 : statsWU 288 91 46 = (526447, 87395607, 31071183, 17204247963) := groupStats_288_91_46
private theorem hst_g9_1_17_11 : statsWU 267 79 42 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_42
private def ivs_g9_1_17 : List AQInterval := [⟨11, 250, 3, 2212598, 2721503, 60822974801, 60403897234, 0⟩, ⟨11, 250, 3, 2721504, 2937176, 0, 0, 0⟩, ⟨11, 259, 3, 2937177, 3416320, 0, 0, 0⟩, ⟨0, 284, 3, 3416321, 4121561, 43409855892, 42870859314, 0⟩, ⟨0, 284, 3, 4121562, 4172878, 0, 0, 0⟩, ⟨11, 256, 2, 4172879, 5228375, 88771338366, 88491048426, 0⟩, ⟨11, 256, 2, 5228376, 5784091, 0, 0, 0⟩, ⟨11, 259, 2, 5784092, 6000000, 0, 0, 0⟩]
private def mask_g9_1_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526447, 87395607, 31071183, 17204247963)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_17 : checkProfileCanon false 17 9 1 ivs_g9_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_17) (mask := mask_g9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_17_0.symm | inr hi => subst hi; exact hst_g9_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_18_0 : statsWU 287 91 46 = (524285, 86772951, 30940382, 17024923035) := groupStats_287_91_46
private theorem hst_g9_1_18_2 : statsWU 282 84 42 = (445609, 71903912, 24312071, 13827676238) := groupStats_282_84_42
private theorem hst_g9_1_18_11 : statsWU 266 79 42 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_42
private def ivs_g9_1_18 : List AQInterval := [⟨11, 255, 3, 2343669, 2969966, 49814963018, 49393392688, 0⟩, ⟨11, 254, 3, 2969967, 3161754, 17022573, 0, 0⟩, ⟨2, 273, 3, 3161755, 3677101, 0, 0, 0⟩, ⟨0, 289, 3, 3677102, 4415452, 0, 0, 0⟩, ⟨0, 274, 2, 4415453, 5709625, 259813511535, 259428557706, 0⟩, ⟨0, 274, 2, 5709626, 6000000, 0, 0, 0⟩]
private def mask_g9_1_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524285, 86772951, 30940382, 17024923035)
  | 2 => (445609, 71903912, 24312071, 13827676238)
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_18 : checkProfileCanon false 18 9 1 ivs_g9_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_18) (mask := mask_g9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_18_2.symm | inr hi => subst hi; exact hst_g9_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_19_0 : statsWU 286 91 46 = (522123, 86152457, 30809581, 16846841257) := groupStats_286_91_46
private theorem hst_g9_1_19_2 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) := groupStats_281_84_42
private theorem hst_g9_1_19_11 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_42
private def ivs_g9_1_19 : List AQInterval := [⟨11, 255, 3, 2474740, 3145859, 17352998575, 16951988081, 0⟩, ⟨11, 257, 3, 3145860, 3296003, 0, 0, 0⟩, ⟨2, 276, 3, 3296004, 3825790, 0, 0, 0⟩, ⟨0, 292, 3, 3825791, 4544815, 0, 0, 0⟩, ⟨0, 293, 3, 4544816, 4589363, 0, 0, 0⟩, ⟨0, 276, 2, 4589364, 5879605, 239058311535, 238675932648, 0⟩, ⟨0, 276, 2, 5879606, 6000000, 0, 0, 0⟩]
private def mask_g9_1_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522123, 86152457, 30809581, 16846841257)
  | 2 => (443760, 71382494, 24208828, 13680636362)
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_19 : checkProfileCanon false 19 9 1 ivs_g9_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_19) (mask := mask_g9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_19_2.symm | inr hi => subst hi; exact hst_g9_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_20_0 : statsWU 285 91 46 = (519961, 85534125, 30678780, 16669998305) := groupStats_285_91_46
private theorem hst_g9_1_20_11 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_42
private def ivs_g9_1_20 : List AQInterval := [⟨11, 257, 3, 2605811, 3273190, 3161004556, 2765185631, 0⟩, ⟨11, 260, 3, 3273191, 3411881, 0, 0, 0⟩, ⟨0, 282, 3, 3411882, 3992714, 36686671120, 36154554155, 0⟩, ⟨0, 282, 3, 3992715, 4027286, 0, 0, 0⟩, ⟨0, 296, 3, 4027287, 4699612, 0, 0, 0⟩, ⟨0, 278, 2, 4699613, 5954317, 248107901395, 247720374212, 0⟩, ⟨0, 277, 2, 5954318, 6000000, 0, 0, 0⟩]
private def mask_g9_1_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519961, 85534125, 30678780, 16669998305)
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_20 : checkProfileCanon false 20 9 1 ivs_g9_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_20) (mask := mask_g9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_20_0.symm | inr hi => subst hi; exact hst_g9_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_21_0 : statsWU 284 91 46 = (517799, 84917955, 30547979, 16494389855) := groupStats_284_91_46
private theorem hst_g9_1_21_11 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_42
private def ivs_g9_1_21 : List AQInterval := [⟨11, 263, 3, 2736882, 3450274, 9398968900, 8987756300, 0⟩, ⟨11, 263, 3, 3450275, 3504586, 0, 0, 0⟩, ⟨0, 284, 3, 3504587, 4127694, 0, 0, 0⟩, ⟨0, 285, 3, 4127695, 4181625, 0, 0, 0⟩, ⟨0, 299, 3, 4181626, 4795272, 0, 0, 0⟩, ⟨0, 278, 2, 4795273, 5987003, 218303111535, 217923307590, 0⟩, ⟨0, 278, 2, 5987004, 6000000, 0, 0, 0⟩]
private def mask_g9_1_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517799, 84917955, 30547979, 16494389855)
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_21 : checkProfileCanon false 21 9 1 ivs_g9_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_21) (mask := mask_g9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_21_0.symm | inr hi => subst hi; exact hst_g9_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_22_0 : statsWU 283 91 46 = (515637, 84303947, 30417178, 16320011583) := groupStats_283_91_46
private theorem hst_g9_1_22_11 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_42
private def ivs_g9_1_22 : List AQInterval := [⟨11, 265, 3, 2867953, 3534773, 0, 0, 0⟩, ⟨0, 285, 3, 3534774, 4162721, 8875471120, 8346804482, 0⟩, ⟨0, 287, 3, 4162722, 4273786, 0, 0, 0⟩, ⟨0, 300, 3, 4273787, 4814063, 0, 0, 0⟩, ⟨11, 264, 2, 4814064, 5888732, 49411338366, 49138861386, 0⟩, ⟨11, 263, 2, 5888733, 6000000, 0, 0, 0⟩]
private def mask_g9_1_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515637, 84303947, 30417178, 16320011583)
  | 11 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_22 : checkProfileCanon false 22 9 1 ivs_g9_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_22) (mask := mask_g9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_22_0.symm | inr hi => subst hi; exact hst_g9_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_23_0 : statsWU 282 91 46 = (513475, 83692101, 30286377, 16146859165) := groupStats_282_91_46
private theorem hst_g9_1_23_2 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := groupStats_277_84_42
private theorem hst_g9_1_23_11 : statsWU 261 79 42 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_42
private def ivs_g9_1_23 : List AQInterval := [⟨2, 276, 3, 2999024, 3481511, 99934786414, 99440594462, 0⟩, ⟨2, 277, 3, 3481512, 3822581, 0, 0, 0⟩, ⟨0, 289, 3, 3822582, 4360884, 0, 0, 0⟩, ⟨0, 301, 3, 4360885, 4828421, 0, 0, 0⟩, ⟨11, 264, 2, 4828422, 5869060, 49411338366, 49138861386, 0⟩, ⟨11, 264, 2, 5869061, 6000000, 0, 0, 0⟩]
private def mask_g9_1_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513475, 83692101, 30286377, 16146859165)
  | 2 => (436364, 69315312, 23795856, 13102849748)
  | 11 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_23 : checkProfileCanon false 23 9 1 ivs_g9_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_23) (mask := mask_g9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_23_2.symm | inr hi => subst hi; exact hst_g9_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_24_0 : statsWU 281 91 46 = (511313, 83082417, 30155576, 15974928277) := groupStats_281_91_46
private theorem hst_g9_1_24_2 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := groupStats_276_84_42
private theorem hst_g9_1_24_11 : statsWU 260 79 42 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_42
private def ivs_g9_1_24 : List AQInterval := [⟨2, 280, 3, 3130095, 3672755, 78360379913, 77866283638, 0⟩, ⟨2, 280, 3, 3672756, 3952534, 0, 0, 0⟩, ⟨0, 294, 3, 3952535, 4574879, 0, 0, 0⟩, ⟨11, 257, 2, 4574880, 5283929, 50193358437, 49928694417, 0⟩, ⟨11, 257, 2, 5283930, 5359021, 23455374588, 23202430008, 0⟩, ⟨11, 264, 2, 5359022, 6000000, 0, 0, 0⟩]
private def mask_g9_1_24 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511313, 83082417, 30155576, 15974928277)
  | 2 => (434515, 68803139, 23692613, 12960977827)
  | 11 => (363260, 54174120, 18623020, 9613816940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_24 : checkProfileCanon false 24 9 1 ivs_g9_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_24) (mask := mask_g9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_24_2.symm | inr hi => subst hi; exact hst_g9_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_25_0 : statsWU 280 91 46 = (509151, 82474895, 30024775, 15804214595) := groupStats_280_91_46
private theorem hst_g9_1_25_2 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := groupStats_275_84_42
private theorem hst_g9_1_25_11 : statsWU 259 79 42 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_42
private def ivs_g9_1_25 : List AQInterval := [⟨2, 282, 3, 3261166, 3966444, 23067606039, 22590741549, 0⟩, ⟨2, 282, 3, 3966445, 4025089, 0, 0, 0⟩, ⟨0, 296, 3, 4025090, 4637882, 0, 0, 0⟩, ⟨11, 259, 2, 4637883, 5428709, 53777350389, 53508779889, 0⟩, ⟨11, 259, 2, 5428710, 5574047, 279382680, 34251060, 0⟩, ⟨11, 264, 2, 5574048, 6000000, 9057362469, 8802464649, 0⟩]
private def mask_g9_1_25 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509151, 82474895, 30024775, 15804214595)
  | 2 => (432666, 68292815, 23589370, 12820128403)
  | 11 => (361620, 53747720, 18536920, 9502952940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_25 : checkProfileCanon false 25 9 1 ivs_g9_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_25) (mask := mask_g9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_25_2.symm | inr hi => subst hi; exact hst_g9_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_26_0 : statsWU 279 91 46 = (506989, 81869535, 29893974, 15634713795) := groupStats_279_91_46
private theorem hst_g9_1_26_2 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := groupStats_274_84_42
private theorem hst_g9_1_26_11 : statsWU 258 79 42 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_42
private def ivs_g9_1_26 : List AQInterval := [⟨2, 284, 3, 3392237, 4086606, 0, 0, 0⟩, ⟨0, 297, 3, 4086607, 4658103, 0, 0, 0⟩, ⟨11, 259, 2, 4658104, 5410589, 53777350389, 53508779889, 0⟩, ⟨11, 261, 2, 5410590, 5769441, 0, 0, 0⟩, ⟨11, 264, 2, 5769442, 6000000, 0, 0, 0⟩]
private def mask_g9_1_26 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506989, 81869535, 29893974, 15634713795)
  | 2 => (430817, 67784340, 23486127, 12680297778)
  | 11 => (359980, 53322960, 18450820, 9392940100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_26 : checkProfileCanon false 26 9 1 ivs_g9_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_26) (mask := mask_g9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_2.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_26_2.symm | inr hi => subst hi; exact hst_g9_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_27_0 : statsWU 278 91 46 = (504827, 81266337, 29763173, 15466421553) := groupStats_278_91_46
private theorem hst_g9_1_27_11 : statsWU 257 79 42 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_42
private def ivs_g9_1_27 : List AQInterval := [⟨0, 290, 3, 3523308, 4090817, 91192188422, 90620478250, 0⟩, ⟨0, 291, 3, 4090818, 4402513, 0, 0, 0⟩, ⟨0, 301, 3, 4402514, 4748639, 0, 0, 0⟩, ⟨11, 260, 2, 4748640, 5538272, 42139354410, 41874690390, 0⟩, ⟨11, 261, 2, 5538273, 5750387, 0, 0, 0⟩, ⟨11, 264, 2, 5750388, 6000000, 0, 0, 0⟩]
private def mask_g9_1_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504827, 81266337, 29763173, 15466421553)
  | 11 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_27 : checkProfileCanon false 27 9 1 ivs_g9_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_27) (mask := mask_g9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_27_0.symm | inr hi => subst hi; exact hst_g9_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_28_0 : statsWU 277 91 46 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_46
private theorem hst_g9_1_28_11 : statsWU 256 79 42 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_42
private def ivs_g9_1_28 : List AQInterval := [⟨0, 291, 3, 3654379, 4387452, 0, 0, 0⟩, ⟨0, 294, 3, 4387453, 4516418, 0, 0, 0⟩, ⟨0, 302, 3, 4516419, 4727907, 0, 0, 0⟩, ⟨11, 259, 2, 4727908, 5436831, 40353358437, 40090647657, 0⟩, ⟨11, 261, 2, 5436832, 5729927, 0, 0, 0⟩, ⟨11, 264, 2, 5729928, 6000000, 0, 0, 0⟩]
private def mask_g9_1_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502665, 80665301, 29632372, 15299333545)
  | 11 => (356700, 52478360, 18278620, 9175454780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_28 : checkProfileCanon false 28 9 1 ivs_g9_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_28) (mask := mask_g9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_28_0.symm | inr hi => subst hi; exact hst_g9_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_29_0 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_46
private theorem hst_g9_1_29_11 : statsWU 255 79 42 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_42
private def ivs_g9_1_29 : List AQInterval := [⟨0, 296, 3, 3785450, 4573838, 0, 0, 0⟩, ⟨0, 300, 3, 4573839, 4675816, 0, 0, 0⟩, ⟨11, 257, 2, 4675817, 5163910, 50193358437, 49928694417, 0⟩, ⟨11, 257, 2, 5163911, 5206913, 36809366505, 36550562205, 0⟩, ⟨11, 264, 2, 5206914, 6000000, 0, 0, 0⟩]
private def mask_g9_1_29 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | 11 => (355060, 52058520, 18192520, 9067975740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_29 : checkProfileCanon false 29 9 1 ivs_g9_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_29) (mask := mask_g9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_29_0.symm | inr hi => subst hi; exact hst_g9_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_30_0 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_46
private theorem hst_g9_1_30_7 : statsWU 193 74 37 = (226708, 25897779, 10800189, 3451195739) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 74 37 = (53428, 2764899, 2279829, 155034699)) (by decide +kernel : tailPlate 74 37 = (1444, 71003)) (by decide +kernel)
private theorem hst_g9_1_30_11 : statsWU 254 79 42 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_42
private def ivs_g9_1_30 : List AQInterval := [⟨0, 300, 3, 3916521, 4640833, 0, 0, 0⟩, ⟨7, 220, 2, 4640834, 5688114, 0, 0, 0⟩, ⟨11, 265, 2, 5688115, 6000000, 10833358437, 10576507377, 0⟩]
private def mask_g9_1_30 (i : Nat) : Bool := (i == 0) || ((i == 7) || (((i == 11))))
private def pSt_g9_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | 7 => (226708, 25897779, 10800189, 3451195739)
  | 11 => (353420, 51640320, 18106420, 8961334740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_30 : checkProfileCanon false 30 9 1 ivs_g9_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_30) (mask := mask_g9_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_30_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_1_30_7.symm | inr hi => subst hi; exact hst_g9_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_31_8 : statsWU 186 71 35 = (201798, 22201332, 9222546, 2850779922) := groupStats_186_71_35
private theorem hst_g9_1_31_11 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_42
private def ivs_g9_1_31 : List AQInterval := [⟨8, 208, 2, 4047592, 4776145, 29922791049, 29756725155, 0⟩, ⟨8, 208, 2, 4776146, 5029792, 0, 0, 0⟩, ⟨11, 264, 2, 5029793, 5829013, 35899346374, 35632730702, 0⟩, ⟨11, 264, 2, 5829014, 5968823, 0, 0, 0⟩, ⟨11, 265, 2, 5968824, 6000000, 0, 0, 0⟩]
private def mask_g9_1_31 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (201798, 22201332, 9222546, 2850779922)
  | 11 => (351780, 51223760, 18020320, 8855528500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_31 : checkProfileCanon false 31 9 1 ivs_g9_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_31) (mask := mask_g9_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_8.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_31_8.symm | inr hi => subst hi; exact hst_g9_1_31_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_32_8 : statsWU 185 71 35 = (200466, 21953580, 9159720, 2804698050) := groupStats_185_71_35
private theorem hst_g9_1_32_11 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_42
private def ivs_g9_1_32 : List AQInterval := [⟨8, 210, 2, 4178663, 5124132, 0, 0, 0⟩, ⟨8, 211, 2, 5124133, 5184251, 0, 0, 0⟩, ⟨11, 266, 2, 5184252, 6000000, 26059346374, 25794683942, 0⟩]
private def mask_g9_1_32 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (200466, 21953580, 9159720, 2804698050)
  | 11 => (350140, 50808840, 17934220, 8750553740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_32 : checkProfileCanon false 32 9 1 ivs_g9_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_32) (mask := mask_g9_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_8.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_32_8.symm | inr hi => subst hi; exact hst_g9_1_32_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_33_8 : statsWU 184 71 35 = (199134, 21707160, 9096894, 2759110350) := groupStats_184_71_35
private theorem hst_g9_1_33_11 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_42
private def ivs_g9_1_33 : List AQInterval := [⟨8, 213, 2, 4309734, 5248091, 0, 0, 0⟩, ⟨11, 265, 2, 5248092, 6000000, 0, 0, 0⟩]
private def mask_g9_1_33 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199134, 21707160, 9096894, 2759110350)
  | 11 => (348500, 50395560, 17848120, 8646407180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_33 : checkProfileCanon false 33 9 1 ivs_g9_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_33) (mask := mask_g9_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_8.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_33_8.symm | inr hi => subst hi; exact hst_g9_1_33_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_34_8 : statsWU 183 71 35 = (197802, 21462072, 9034068, 2714014158) := groupStats_183_71_35
private theorem hst_g9_1_34_11 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_42
private def ivs_g9_1_34 : List AQInterval := [⟨8, 216, 2, 4440805, 5296509, 0, 0, 0⟩, ⟨11, 265, 2, 5296510, 6000000, 0, 0, 0⟩]
private def mask_g9_1_34 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197802, 21462072, 9034068, 2714014158)
  | 11 => (346860, 49983920, 17762020, 8543085540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_34 : checkProfileCanon false 34 9 1 ivs_g9_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_34) (mask := mask_g9_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_8.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_34_8.symm | inr hi => subst hi; exact hst_g9_1_34_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_35_7 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) := groupStats_188_74_37
private theorem hst_g9_1_35_11 : statsWU 249 79 42 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_42
private def ivs_g9_1_35 : List AQInterval := [⟨7, 223, 2, 4571876, 5637447, 0, 0, 0⟩, ⟨11, 266, 2, 5637448, 6000000, 12611354410, 12352551698, 0⟩]
private def mask_g9_1_35 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219488, 24518759, 10445174, 3187788479)
  | 11 => (345220, 49573920, 17675920, 8440585540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_35 : checkProfileCanon false 35 9 1 ivs_g9_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_35) (mask := mask_g9_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_35_7.symm | inr hi => subst hi; exact hst_g9_1_35_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_36_7 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) := groupStats_187_74_37
private theorem hst_g9_1_36_11 : statsWU 248 79 42 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_42
private def ivs_g9_1_36 : List AQInterval := [⟨7, 224, 2, 4702947, 5578761, 0, 0, 0⟩, ⟨11, 266, 2, 5578762, 6000000, 12599354410, 12340554080, 0⟩]
private def mask_g9_1_36 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218044, 24247287, 10374171, 3136751743)
  | 11 => (343580, 49165560, 17589820, 8338903900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_36 : checkProfileCanon false 36 9 1 ivs_g9_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_36) (mask := mask_g9_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_1_7.symm | inr hi => subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_1_36_7.symm | inr hi => subst hi; exact hst_g9_1_36_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_37_16 : statsWU 230 75 37 = (286767, 38172121, 13924625, 6011196269) := groupStats_230_75_37
private def ivs_g9_1_37 : List AQInterval := [⟨16, 249, 2, 4834018, 5388026, 71529033938, 71295433183, 0⟩, ⟨16, 250, 2, 5388027, 5826366, 0, 0, 0⟩, ⟨16, 253, 2, 5826367, 6000000, 0, 0, 0⟩]
private def mask_g9_1_37 (i : Nat) : Bool := (i == 16)
private def pSt_g9_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (286767, 38172121, 13924625, 6011196269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_37 : checkProfileCanon false 37 9 1 ivs_g9_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_37) (mask := mask_g9_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_16.symm)
    (by intro i hi; unfold mask_g9_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_37_16.symm)
    (by decide +kernel)

private theorem hst_g9_1_38_21 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) := groupStats_236_82_41
private def ivs_g9_1_38 : List AQInterval := [⟨21, 258, 2, 4965089, 5556045, 68189321699, 67906500487, 0⟩, ⟨21, 258, 2, 5556046, 5901034, 0, 0, 0⟩, ⟨21, 260, 2, 5901035, 6000000, 1457355270, 1201108047, 0⟩]
private def mask_g9_1_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345744, 47626383, 18326098, 7717968783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_38 : checkProfileCanon false 38 9 1 ivs_g9_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_38) (mask := mask_g9_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_21.symm)
    (by intro i hi; unfold mask_g9_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_1_39_11 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_42
private def ivs_g9_1_39 : List AQInterval := [⟨11, 263, 2, 5096160, 5486790, 46843342366, 46572963134, 0⟩, ⟨11, 264, 2, 5486791, 5787573, 0, 0, 0⟩, ⟨11, 267, 2, 5787574, 6000000, 953358437, 698468557, 0⟩]
private def mask_g9_1_39 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338660, 47950320, 17331520, 8038736340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_39 : checkProfileCanon false 39 9 1 ivs_g9_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_39) (mask := mask_g9_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_39_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_40_11 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_42
private def ivs_g9_1_40 : List AQInterval := [⟨11, 267, 2, 5227231, 5838946, 40307334374, 40035079714, 0⟩, ⟨11, 267, 2, 5838947, 6000000, 923358437, 668474512, 0⟩]
private def mask_g9_1_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_40 : checkProfileCanon false 40 9 1 ivs_g9_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_40) (mask := mask_g9_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_1_41_11 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_42
private def ivs_g9_1_41 : List AQInterval := [⟨11, 268, 2, 5358302, 6000000, 15787346374, 15524722934, 0⟩]
private def mask_g9_1_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_1_41 : checkProfileCanon false 41 9 1 ivs_g9_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_1) (ySt := yStLit) (pSt := pSt_g9_1_41) (mask := mask_g9_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_1_11.symm)
    (by intro i hi; unfold mask_g9_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_1_41_11.symm)
    (by decide +kernel)

theorem groupLo_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 1 ivs = true := by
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
  | _ + 42 => omega

end Koala7000.Anchor25QCert
