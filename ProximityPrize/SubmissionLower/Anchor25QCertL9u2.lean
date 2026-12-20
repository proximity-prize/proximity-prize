import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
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

private abbrev pB_g9_2_0 := baseRank_91_45
private abbrev pT_g9_2_0 := tailRank_91_45
private theorem hpT_g9_2_0 : buildWUTables 91 45 = (pB_g9_2_0, pT_g9_2_0) := rank_eq_91_45
private abbrev pB_g9_2_2 := baseRank_84_41
private abbrev pT_g9_2_2 := tailRank_84_41
private theorem hpT_g9_2_2 : buildWUTables 84 41 = (pB_g9_2_2, pT_g9_2_2) := rank_eq_84_41
private abbrev pB_g9_2_7 := baseRank_74_36
private abbrev pT_g9_2_7 := tailRank_74_36
private theorem hpT_g9_2_7 : buildWUTables 74 36 = (pB_g9_2_7, pT_g9_2_7) := rank_eq_74_36
private abbrev pB_g9_2_8 := baseRank_71_34
private abbrev pT_g9_2_8 := tailRank_71_34
private theorem hpT_g9_2_8 : buildWUTables 71 34 = (pB_g9_2_8, pT_g9_2_8) := rank_eq_71_34
private abbrev pB_g9_2_11 := baseRank_79_41
private abbrev pT_g9_2_11 := tailRank_79_41
private theorem hpT_g9_2_11 : buildWUTables 79 41 = (pB_g9_2_11, pT_g9_2_11) := rank_eq_79_41
private abbrev pB_g9_2_16 := baseRank_75_36
private abbrev pT_g9_2_16 := tailRank_75_36
private theorem hpT_g9_2_16 : buildWUTables 75 36 = (pB_g9_2_16, pT_g9_2_16) := rank_eq_75_36
private abbrev pB_g9_2_21 := baseRank_82_40
private abbrev pT_g9_2_21 := tailRank_82_40
private theorem hpT_g9_2_21 : buildWUTables 82 40 = (pB_g9_2_21, pT_g9_2_21) := rank_eq_82_40
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_2_0, pT_g9_2_0)
  | 2 => (pB_g9_2_2, pT_g9_2_2)
  | 7 => (pB_g9_2_7, pT_g9_2_7)
  | 8 => (pB_g9_2_8, pT_g9_2_8)
  | 11 => (pB_g9_2_11, pT_g9_2_11)
  | 16 => (pB_g9_2_16, pT_g9_2_16)
  | 21 => (pB_g9_2_21, pT_g9_2_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_2 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) := groupStats_293_84_41
private theorem hst_g9_2_7_11 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_41
private def ivs_g9_2_7 : List AQInterval := [⟨11, 244, 4, 901888, 1731031, 0, 0, 0⟩, ⟨2, 264, 4, 1731032, 2213340, 0, 0, 0⟩, ⟨2, 265, 4, 2213341, 2241153, 0, 0, 0⟩, ⟨11, 248, 3, 2241154, 2926071, 26265022573, 25871770253, 0⟩, ⟨11, 249, 3, 2926072, 3023966, 0, 0, 0⟩, ⟨11, 245, 2, 3023967, 6000000, 0, 0, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465696, 77719334, 25426576, 15506473906)
  | 11 => (391140, 61673840, 20086720, 11631910740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon false 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_7_2.symm | inr hi => subst hi; exact hst_g9_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_0 : statsWU 297 91 45 = (545905, 93096801, 32248392, 18874827525) := groupStats_297_91_45
private theorem hst_g9_2_8_2 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) := groupStats_292_84_41
private theorem hst_g9_2_8_11 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_41
private def ivs_g9_2_8 : List AQInterval := [⟨2, 255, 4, 1032959, 1812177, 66583994947, 65938528130, 0⟩, ⟨2, 256, 4, 1812178, 1937595, 0, 0, 0⟩, ⟨0, 269, 4, 1937596, 2342776, 0, 0, 0⟩, ⟨11, 251, 3, 2342777, 3060819, 29591004556, 29189939276, 0⟩, ⟨11, 250, 3, 3060820, 3070927, 0, 0, 0⟩, ⟨11, 247, 2, 3070928, 6000000, 0, 0, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545905, 93096801, 32248392, 18874827525)
  | 2 => (463848, 77177870, 25323417, 15347824954)
  | 11 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon false 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_8_2.symm | inr hi => subst hi; exact hst_g9_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_2 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) := groupStats_291_84_41
private theorem hst_g9_2_9_11 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_41
private def ivs_g9_2_9 : List AQInterval := [⟨2, 258, 4, 1164030, 1952825, 35697603682, 35059436504, 0⟩, ⟨2, 260, 4, 1952826, 2070171, 0, 0, 0⟩, ⟨11, 243, 3, 2070172, 2583178, 37271034636, 36880386636, 0⟩, ⟨11, 243, 3, 2583179, 2596311, 21095052788, 20714822068, 0⟩, ⟨11, 254, 3, 2596312, 3279609, 0, 0, 0⟩, ⟨11, 248, 2, 3279610, 6000000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (462000, 76638254, 25220258, 15190257082)
  | 11 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon false 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_9_2.symm | inr hi => subst hi; exact hst_g9_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_2 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) := groupStats_290_84_41
private theorem hst_g9_2_10_11 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_41
private def ivs_g9_2_10 : List AQInterval := [⟨2, 265, 4, 1295101, 2075206, 44587143129, 43923833544, 0⟩, ⟨2, 263, 4, 2075207, 2151818, 0, 0, 0⟩, ⟨11, 245, 3, 2151819, 2686424, 39385022573, 38989165933, 0⟩, ⟨11, 245, 3, 2686425, 2720529, 6979058850, 6604036770, 0⟩, ⟨11, 258, 3, 2720530, 3459366, 0, 0, 0⟩, ⟨11, 250, 2, 3459367, 6000000, 0, 0, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (460152, 76100486, 25117099, 15033766594)
  | 11 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon false 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_10_2.symm | inr hi => subst hi; exact hst_g9_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_2 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) := groupStats_289_84_41
private theorem hst_g9_2_11_11 : statsWU 273 79 41 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_41
private def ivs_g9_2_11 : List AQInterval := [⟨2, 266, 4, 1426172, 2215566, 0, 0, 0⟩, ⟨2, 267, 4, 2215567, 2236522, 0, 0, 0⟩, ⟨11, 246, 3, 2236523, 2761995, 24151034636, 23762990956, 0⟩, ⟨11, 248, 3, 2761996, 2907632, 0, 0, 0⟩, ⟨2, 271, 3, 2907633, 3575141, 57976439094, 57508366566, 0⟩, ⟨2, 271, 3, 3575142, 3642985, 0, 0, 0⟩, ⟨2, 258, 2, 3642986, 6000000, 0, 0, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458304, 75564566, 25013940, 14878349794)
  | 11 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon false 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_11_2.symm | inr hi => subst hi; exact hst_g9_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_0 : statsWU 293 91 45 = (537257, 90541317, 31725188, 18119671193) := groupStats_293_91_45
private theorem hst_g9_2_12_2 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) := groupStats_288_84_41
private theorem hst_g9_2_12_11 : statsWU 272 79 41 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_41
private def ivs_g9_2_12 : List AQInterval := [⟨2, 269, 4, 1557243, 2236272, 0, 0, 0⟩, ⟨11, 246, 3, 2236273, 2746808, 24151034636, 23762990956, 0⟩, ⟨11, 248, 3, 2746809, 2891562, 0, 0, 0⟩, ⟨11, 261, 3, 2891563, 3565523, 0, 0, 0⟩, ⟨0, 267, 2, 3565524, 4968407, 437314276284, 436893306615, 0⟩, ⟨0, 264, 2, 4968408, 6000000, 0, 0, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537257, 90541317, 31725188, 18119671193)
  | 2 => (456456, 75030494, 24910781, 14724002986)
  | 11 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon false 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_12_2.symm | inr hi => subst hi; exact hst_g9_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_0 : statsWU 292 91 45 = (535095, 89907851, 31594387, 17934065655) := groupStats_292_91_45
private theorem hst_g9_2_13_2 : statsWU 287 84 41 = (454608, 74498270, 24807622, 14570722474) := groupStats_287_84_41
private theorem hst_g9_2_13_11 : statsWU 271 79 41 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_41
private def ivs_g9_2_13 : List AQInterval := [⟨0, 270, 4, 1688314, 2132612, 90766112989, 90005708717, 0⟩, ⟨0, 273, 4, 2132613, 2427998, 0, 0, 0⟩, ⟨11, 250, 3, 2427999, 2991036, 12079028600, 11690984920, 0⟩, ⟨11, 250, 3, 2991037, 3004472, 0, 0, 0⟩, ⟨2, 273, 3, 3004473, 3696936, 31960445748, 31498242468, 0⟩, ⟨2, 273, 3, 3696937, 3734827, 0, 0, 0⟩, ⟨0, 269, 2, 3734828, 5127350, 416559076284, 416140681557, 0⟩, ⟨0, 266, 2, 5127351, 6000000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535095, 89907851, 31594387, 17934065655)
  | 2 => (454608, 74498270, 24807622, 14570722474)
  | 11 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon false 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_13_2.symm | inr hi => subst hi; exact hst_g9_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_0 : statsWU 291 91 45 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_45
private theorem hst_g9_2_14_2 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) := groupStats_286_84_41
private theorem hst_g9_2_14_11 : statsWU 270 79 41 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_41
private def ivs_g9_2_14 : List AQInterval := [⟨0, 277, 4, 1819385, 2484897, 21082922834, 20335072099, 0⟩, ⟨0, 277, 4, 2484898, 2530742, 0, 0, 0⟩, ⟨11, 253, 3, 2530743, 3130631, 15337010550, 14941154307, 0⟩, ⟨11, 253, 3, 3130632, 3165314, 0, 0, 0⟩, ⟨2, 276, 3, 3165315, 3879491, 0, 0, 0⟩, ⟨0, 270, 2, 3879492, 5222383, 391112681276, 390699425317, 0⟩, ⟨0, 268, 2, 5222384, 6000000, 0, 0, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532933, 89276547, 31463586, 17749724887)
  | 2 => (452760, 73967894, 24704463, 14418504562)
  | 11 => (379660, 58528320, 19484020, 10769992340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon false 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_14_2.symm | inr hi => subst hi; exact hst_g9_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_0 : statsWU 290 91 45 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_45
private theorem hst_g9_2_15_2 : statsWU 285 84 41 = (450912, 73439366, 24601304, 14267345554) := groupStats_285_84_41
private theorem hst_g9_2_15_11 : statsWU 269 79 41 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_41
private def ivs_g9_2_15 : List AQInterval := [⟨0, 280, 4, 1950456, 2548998, 0, 0, 0⟩, ⟨11, 254, 3, 2548999, 3162936, 16451004556, 16052547566, 0⟩, ⟨11, 254, 3, 3162937, 3206419, 0, 0, 0⟩, ⟨2, 277, 3, 3206420, 3918010, 0, 0, 0⟩, ⟨0, 267, 2, 3918011, 5120108, 317605516623, 317215412910, 0⟩, ⟨0, 267, 2, 5120109, 6000000, 0, 0, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530771, 88647405, 31332785, 17566644565)
  | 2 => (450912, 73439366, 24601304, 14267345554)
  | 11 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon false 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_15_2.symm | inr hi => subst hi; exact hst_g9_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_0 : statsWU 289 91 45 = (528609, 88020425, 31201984, 17384820365) := groupStats_289_91_45
private theorem hst_g9_2_16_2 : statsWU 284 84 41 = (449064, 72912686, 24498145, 14117241754) := groupStats_284_84_41
private theorem hst_g9_2_16_11 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_41
private def ivs_g9_2_16 : List AQInterval := [⟨0, 278, 4, 2081527, 2498797, 0, 0, 0⟩, ⟨11, 252, 3, 2498798, 3053345, 14223016556, 13829765824, 0⟩, ⟨11, 254, 3, 3053346, 3191986, 0, 0, 0⟩, ⟨2, 275, 3, 3191987, 3806998, 0, 0, 0⟩, ⟨0, 292, 3, 3806999, 4574653, 0, 0, 0⟩, ⟨0, 267, 2, 4574654, 6000000, 0, 0, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528609, 88020425, 31201984, 17384820365)
  | 2 => (449064, 72912686, 24498145, 14117241754)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon false 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_16_2.symm | inr hi => subst hi; exact hst_g9_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_0 : statsWU 288 91 45 = (526447, 87395607, 31071183, 17204247963) := groupStats_288_91_45
private theorem hst_g9_2_17_11 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_41
private def ivs_g9_2_17 : List AQInterval := [⟨11, 250, 3, 2212598, 2721503, 60822974801, 60403897234, 0⟩, ⟨11, 250, 3, 2721504, 2937176, 0, 0, 0⟩, ⟨11, 259, 3, 2937177, 3416320, 0, 0, 0⟩, ⟨0, 284, 3, 3416321, 4121561, 43409855892, 42870859314, 0⟩, ⟨0, 284, 3, 4121562, 4172878, 0, 0, 0⟩, ⟨11, 256, 2, 4172879, 5228375, 88771338366, 88491048426, 0⟩, ⟨11, 256, 2, 5228376, 5784091, 0, 0, 0⟩, ⟨11, 259, 2, 5784092, 6000000, 0, 0, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526447, 87395607, 31071183, 17204247963)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon false 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_17_0.symm | inr hi => subst hi; exact hst_g9_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_0 : statsWU 287 91 45 = (524285, 86772951, 30940382, 17024923035) := groupStats_287_91_45
private theorem hst_g9_2_18_2 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) := groupStats_282_84_41
private theorem hst_g9_2_18_11 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_41
private def ivs_g9_2_18 : List AQInterval := [⟨11, 255, 3, 2343669, 2969966, 49814963018, 49393392688, 0⟩, ⟨11, 254, 3, 2969967, 3161754, 17022573, 0, 0⟩, ⟨2, 273, 3, 3161755, 3675514, 0, 0, 0⟩, ⟨0, 289, 3, 3675515, 4415452, 0, 0, 0⟩, ⟨0, 274, 2, 4415453, 5709625, 259813511535, 259428557706, 0⟩, ⟨0, 274, 2, 5709626, 6000000, 0, 0, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524285, 86772951, 30940382, 17024923035)
  | 2 => (445368, 71864870, 24291827, 13820184994)
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon false 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_18_2.symm | inr hi => subst hi; exact hst_g9_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_0 : statsWU 286 91 45 = (522123, 86152457, 30809581, 16846841257) := groupStats_286_91_45
private theorem hst_g9_2_19_2 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) := groupStats_281_84_41
private theorem hst_g9_2_19_11 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_41
private def ivs_g9_2_19 : List AQInterval := [⟨11, 255, 3, 2474740, 3145859, 17352998575, 16951988081, 0⟩, ⟨11, 257, 3, 3145860, 3296003, 0, 0, 0⟩, ⟨2, 278, 3, 3296004, 3920779, 0, 0, 0⟩, ⟨0, 293, 3, 3920780, 4589363, 0, 0, 0⟩, ⟨0, 276, 2, 4589364, 5879605, 239058311535, 238675932648, 0⟩, ⟨0, 276, 2, 5879606, 6000000, 0, 0, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522123, 86152457, 30809581, 16846841257)
  | 2 => (443520, 71343734, 24188668, 13673224642)
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon false 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_19_2.symm | inr hi => subst hi; exact hst_g9_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_0 : statsWU 285 91 45 = (519961, 85534125, 30678780, 16669998305) := groupStats_285_91_45
private theorem hst_g9_2_20_11 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_41
private def ivs_g9_2_20 : List AQInterval := [⟨11, 257, 3, 2605811, 3273190, 3161004556, 2765185631, 0⟩, ⟨11, 260, 3, 3273191, 3411881, 0, 0, 0⟩, ⟨0, 282, 3, 3411882, 3992714, 36686671120, 36154554155, 0⟩, ⟨0, 282, 3, 3992715, 4027286, 0, 0, 0⟩, ⟨0, 296, 3, 4027287, 4699612, 0, 0, 0⟩, ⟨0, 278, 2, 4699613, 5954317, 248107901395, 247720374212, 0⟩, ⟨0, 277, 2, 5954318, 6000000, 0, 0, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519961, 85534125, 30678780, 16669998305)
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon false 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_20_0.symm | inr hi => subst hi; exact hst_g9_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_0 : statsWU 284 91 45 = (517799, 84917955, 30547979, 16494389855) := groupStats_284_91_45
private theorem hst_g9_2_21_11 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_41
private def ivs_g9_2_21 : List AQInterval := [⟨11, 263, 3, 2736882, 3450274, 9398968900, 8987756300, 0⟩, ⟨11, 263, 3, 3450275, 3504586, 0, 0, 0⟩, ⟨0, 284, 3, 3504587, 4127694, 0, 0, 0⟩, ⟨0, 285, 3, 4127695, 4181625, 0, 0, 0⟩, ⟨0, 299, 3, 4181626, 4795272, 0, 0, 0⟩, ⟨0, 278, 2, 4795273, 5987003, 218303111535, 217923307590, 0⟩, ⟨0, 278, 2, 5987004, 6000000, 0, 0, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517799, 84917955, 30547979, 16494389855)
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon false 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_21_0.symm | inr hi => subst hi; exact hst_g9_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_0 : statsWU 283 91 45 = (515637, 84303947, 30417178, 16320011583) := groupStats_283_91_45
private theorem hst_g9_2_22_11 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_41
private def ivs_g9_2_22 : List AQInterval := [⟨11, 265, 3, 2867953, 3534773, 0, 0, 0⟩, ⟨0, 285, 3, 3534774, 4162721, 8875471120, 8346804482, 0⟩, ⟨0, 287, 3, 4162722, 4273786, 0, 0, 0⟩, ⟨0, 300, 3, 4273787, 4814063, 0, 0, 0⟩, ⟨11, 264, 2, 4814064, 5888732, 49411338366, 49138861386, 0⟩, ⟨11, 263, 2, 5888733, 6000000, 0, 0, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515637, 84303947, 30417178, 16320011583)
  | 11 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon false 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_22_0.symm | inr hi => subst hi; exact hst_g9_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_0 : statsWU 282 91 45 = (513475, 83692101, 30286377, 16146859165) := groupStats_282_91_45
private theorem hst_g9_2_23_2 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) := groupStats_277_84_41
private theorem hst_g9_2_23_11 : statsWU 261 79 41 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_41
private def ivs_g9_2_23 : List AQInterval := [⟨2, 276, 3, 2999024, 3482880, 97777986414, 97284062040, 0⟩, ⟨2, 277, 3, 3482881, 3818562, 0, 0, 0⟩, ⟨0, 289, 3, 3818563, 4360884, 0, 0, 0⟩, ⟨0, 301, 3, 4360885, 4828421, 0, 0, 0⟩, ⟨11, 264, 2, 4828422, 5869060, 49411338366, 49138861386, 0⟩, ⟨11, 264, 2, 5869061, 6000000, 0, 0, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513475, 83692101, 30286377, 16146859165)
  | 2 => (436128, 69277670, 23776032, 13095750514)
  | 11 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon false 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_23_2.symm | inr hi => subst hi; exact hst_g9_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_0 : statsWU 281 91 45 = (511313, 83082417, 30155576, 15974928277) := groupStats_281_91_45
private theorem hst_g9_2_24_2 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private theorem hst_g9_2_24_11 : statsWU 260 79 41 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_41
private def ivs_g9_2_24 : List AQInterval := [⟨2, 280, 3, 3130095, 3671553, 76203579913, 75709751216, 0⟩, ⟨2, 280, 3, 3671554, 3946449, 0, 0, 0⟩, ⟨0, 294, 3, 3946450, 4574879, 0, 0, 0⟩, ⟨11, 257, 2, 4574880, 5283929, 50193358437, 49928694417, 0⟩, ⟨11, 257, 2, 5283930, 5359021, 23455374588, 23202430008, 0⟩, ⟨11, 264, 2, 5359022, 6000000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511313, 83082417, 30155576, 15974928277)
  | 2 => (434280, 68765774, 23672873, 12953955322)
  | 11 => (363260, 54174120, 18623020, 9613816940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon false 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_24_2.symm | inr hi => subst hi; exact hst_g9_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_0 : statsWU 280 91 45 = (509151, 82474895, 30024775, 15804214595) := groupStats_280_91_45
private theorem hst_g9_2_25_2 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private theorem hst_g9_2_25_11 : statsWU 259 79 41 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_41
private def ivs_g9_2_25 : List AQInterval := [⟨2, 282, 3, 3261166, 3964100, 20987606039, 20510999599, 0⟩, ⟨2, 282, 3, 3964101, 4016905, 0, 0, 0⟩, ⟨0, 296, 3, 4016906, 4628130, 5163410696, 4611216250, 0⟩, ⟨11, 259, 2, 4628131, 5428709, 53777350389, 53508779889, 0⟩, ⟨11, 259, 2, 5428710, 5574047, 279382680, 34251060, 0⟩, ⟨11, 264, 2, 5574048, 6000000, 9057362469, 8802464649, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509151, 82474895, 30024775, 15804214595)
  | 2 => (432432, 68255726, 23569714, 12813182074)
  | 11 => (361620, 53747720, 18536920, 9502952940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon false 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_25_2.symm | inr hi => subst hi; exact hst_g9_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_0 : statsWU 279 91 45 = (506989, 81869535, 29893974, 15634713795) := groupStats_279_91_45
private theorem hst_g9_2_26_2 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private theorem hst_g9_2_26_11 : statsWU 258 79 41 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_41
private def ivs_g9_2_26 : List AQInterval := [⟨2, 284, 3, 3392237, 4076490, 0, 0, 0⟩, ⟨0, 297, 3, 4076491, 4658103, 0, 0, 0⟩, ⟨11, 259, 2, 4658104, 5410589, 53777350389, 53508779889, 0⟩, ⟨11, 260, 2, 5410590, 5665864, 2025378633, 1778293773, 0⟩, ⟨11, 264, 2, 5665865, 6000000, 9057362469, 8802464649, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506989, 81869535, 29893974, 15634713795)
  | 2 => (430584, 67747526, 23466555, 12673427074)
  | 11 => (359980, 53322960, 18450820, 9392940100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon false 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_2.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_26_2.symm | inr hi => subst hi; exact hst_g9_2_26_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_0 : statsWU 278 91 45 = (504827, 81266337, 29763173, 15466421553) := groupStats_278_91_45
private theorem hst_g9_2_27_11 : statsWU 257 79 41 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_41
private def ivs_g9_2_27 : List AQInterval := [⟨0, 290, 3, 3523308, 4090817, 91192188422, 90620478250, 0⟩, ⟨0, 291, 3, 4090818, 4402513, 0, 0, 0⟩, ⟨0, 301, 3, 4402514, 4748639, 0, 0, 0⟩, ⟨11, 260, 2, 4748640, 5538272, 42139354410, 41874690390, 0⟩, ⟨11, 261, 2, 5538273, 5750387, 0, 0, 0⟩, ⟨11, 264, 2, 5750388, 6000000, 0, 0, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504827, 81266337, 29763173, 15466421553)
  | 11 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon false 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_27_0.symm | inr hi => subst hi; exact hst_g9_2_27_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_0 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_45
private theorem hst_g9_2_28_11 : statsWU 256 79 41 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_41
private def ivs_g9_2_28 : List AQInterval := [⟨0, 291, 3, 3654379, 4387452, 0, 0, 0⟩, ⟨0, 294, 3, 4387453, 4516418, 0, 0, 0⟩, ⟨0, 302, 3, 4516419, 4727907, 0, 0, 0⟩, ⟨11, 259, 2, 4727908, 5436831, 40353358437, 40090647657, 0⟩, ⟨11, 261, 2, 5436832, 5729927, 0, 0, 0⟩, ⟨11, 264, 2, 5729928, 6000000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502665, 80665301, 29632372, 15299333545)
  | 11 => (356700, 52478360, 18278620, 9175454780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon false 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_28_0.symm | inr hi => subst hi; exact hst_g9_2_28_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_29_0 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_45
private theorem hst_g9_2_29_11 : statsWU 255 79 41 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_41
private def ivs_g9_2_29 : List AQInterval := [⟨0, 296, 3, 3785450, 4573838, 0, 0, 0⟩, ⟨0, 300, 3, 4573839, 4675816, 0, 0, 0⟩, ⟨11, 257, 2, 4675817, 5163910, 50193358437, 49928694417, 0⟩, ⟨11, 257, 2, 5163911, 5206913, 36809366505, 36550562205, 0⟩, ⟨11, 264, 2, 5206914, 6000000, 0, 0, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500503, 80066427, 29501571, 15133445447)
  | 11 => (355060, 52058520, 18192520, 9067975740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_29 : checkProfileCanon false 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_29_0.symm | inr hi => subst hi; exact hst_g9_2_29_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_30_0 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_45
private theorem hst_g9_2_30_7 : statsWU 193 74 36 = (226551, 25879724, 10788571, 3448796936) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 74 36 = (53391, 2762864, 2277091, 154918556)) (by decide +kernel : tailPlate 74 36 = (1443, 70929)) (by decide +kernel)
private theorem hst_g9_2_30_11 : statsWU 254 79 41 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_41
private def ivs_g9_2_30 : List AQInterval := [⟨0, 300, 3, 3916521, 4640833, 0, 0, 0⟩, ⟨7, 220, 2, 4640834, 5678196, 0, 0, 0⟩, ⟨11, 265, 2, 5678197, 6000000, 10833358437, 10576507377, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 0) || ((i == 7) || (((i == 11))))
private def pSt_g9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498341, 79469715, 29370770, 14968752935)
  | 7 => (226551, 25879724, 10788571, 3448796936)
  | 11 => (353420, 51640320, 18106420, 8961334740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_30 : checkProfileCanon false 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_30_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_30_7.symm | inr hi => subst hi; exact hst_g9_2_30_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_31_8 : statsWU 186 71 34 = (201495, 22167775, 9201185, 2846483955) := groupStats_186_71_34
private theorem hst_g9_2_31_11 : statsWU 253 79 41 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_41
private def ivs_g9_2_31 : List AQInterval := [⟨8, 209, 2, 4047592, 4799238, 29634787980, 29467539423, 0⟩, ⟨8, 208, 2, 4799239, 5008944, 0, 0, 0⟩, ⟨11, 264, 2, 5008945, 5829013, 35899346374, 35632730702, 0⟩, ⟨11, 264, 2, 5829014, 5968823, 0, 0, 0⟩, ⟨11, 265, 2, 5968824, 6000000, 0, 0, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (201495, 22167775, 9201185, 2846483955)
  | 11 => (351780, 51223760, 18020320, 8855528500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_31 : checkProfileCanon false 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_8.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_31_8.symm | inr hi => subst hi; exact hst_g9_2_31_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_32_8 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) := groupStats_185_71_34
private theorem hst_g9_2_32_11 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_41
private def ivs_g9_2_32 : List AQInterval := [⟨8, 210, 2, 4178663, 5103134, 0, 0, 0⟩, ⟨11, 266, 2, 5103135, 6000000, 26059346374, 25794683942, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (200165, 21920395, 9138500, 2800471275)
  | 11 => (350140, 50808840, 17934220, 8750553740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_32 : checkProfileCanon false 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_8.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_32_8.symm | inr hi => subst hi; exact hst_g9_2_32_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_33_8 : statsWU 184 71 34 = (198835, 21674345, 9075815, 2754952025) := groupStats_184_71_34
private theorem hst_g9_2_33_11 : statsWU 251 79 41 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_41
private def ivs_g9_2_33 : List AQInterval := [⟨8, 214, 2, 4309734, 5265250, 0, 0, 0⟩, ⟨11, 265, 2, 5265251, 6000000, 0, 0, 0⟩]
private def mask_g9_2_33 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198835, 21674345, 9075815, 2754952025)
  | 11 => (348500, 50395560, 17848120, 8646407180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_33 : checkProfileCanon false 33 9 2 ivs_g9_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_33) (mask := mask_g9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_8.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_33_8.symm | inr hi => subst hi; exact hst_g9_2_33_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_34_8 : statsWU 183 71 34 = (197505, 21429625, 9013130, 2709923545) := groupStats_183_71_34
private theorem hst_g9_2_34_11 : statsWU 250 79 41 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_41
private def ivs_g9_2_34 : List AQInterval := [⟨8, 216, 2, 4440805, 5225536, 0, 0, 0⟩, ⟨11, 267, 2, 5225537, 6000000, 27821342366, 27554739001, 0⟩]
private def mask_g9_2_34 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197505, 21429625, 9013130, 2709923545)
  | 11 => (346860, 49983920, 17762020, 8543085540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_34 : checkProfileCanon false 34 9 2 ivs_g9_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_34) (mask := mask_g9_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_8.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_34_8.symm | inr hi => subst hi; exact hst_g9_2_34_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_35_7 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) := groupStats_188_74_36
private theorem hst_g9_2_35_11 : statsWU 249 79 41 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_41
private def ivs_g9_2_35 : List AQInterval := [⟨7, 223, 2, 4571876, 5618687, 0, 0, 0⟩, ⟨11, 266, 2, 5618688, 6000000, 12611354410, 12352551698, 0⟩]
private def mask_g9_2_35 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (219336, 24501659, 10433926, 3185572091)
  | 11 => (345220, 49573920, 17675920, 8440585540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_35 : checkProfileCanon false 35 9 2 ivs_g9_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_35) (mask := mask_g9_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_35_7.symm | inr hi => subst hi; exact hst_g9_2_35_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_36_7 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) := groupStats_187_74_36
private theorem hst_g9_2_36_11 : statsWU 248 79 41 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_41
private def ivs_g9_2_36 : List AQInterval := [⟨7, 224, 2, 4702947, 5543580, 0, 0, 0⟩, ⟨11, 266, 2, 5543581, 6000000, 0, 0, 0⟩]
private def mask_g9_2_36 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (217893, 24230375, 10362997, 3134570699)
  | 11 => (343580, 49165560, 17589820, 8338903900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_36 : checkProfileCanon false 36 9 2 ivs_g9_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_36) (mask := mask_g9_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_36_7.symm | inr hi => subst hi; exact hst_g9_2_36_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_37_16 : statsWU 230 75 36 = (286380, 38120360, 13895794, 6003065740) := groupStats_230_75_36
private def ivs_g9_2_37 : List AQInterval := [⟨16, 250, 2, 4834018, 5439222, 71266630347, 71031636519, 0⟩, ⟨16, 251, 2, 5439223, 5898862, 0, 0, 0⟩, ⟨16, 253, 2, 5898863, 6000000, 0, 0, 0⟩]
private def mask_g9_2_37 (i : Nat) : Bool := (i == 16)
private def pSt_g9_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (286380, 38120360, 13895794, 6003065740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_37 : checkProfileCanon false 37 9 2 ivs_g9_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_37) (mask := mask_g9_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_16.symm)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_37_16.symm)
    (by decide +kernel)

private theorem hst_g9_2_38_21 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) := groupStats_236_82_40
private def ivs_g9_2_38 : List AQInterval := [⟨21, 258, 2, 4965089, 5556726, 67379321699, 67096661272, 0⟩, ⟨21, 258, 2, 5556727, 5898215, 0, 0, 0⟩, ⟨21, 260, 2, 5898216, 6000000, 725355270, 469253349, 0⟩]
private def mask_g9_2_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345548, 47599237, 18310026, 7713581617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_38 : checkProfileCanon false 38 9 2 ivs_g9_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_38) (mask := mask_g9_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_21.symm)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_2_39_11 : statsWU 245 79 41 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_41
private def ivs_g9_2_39 : List AQInterval := [⟨11, 263, 2, 5096160, 5486790, 46843342366, 46572963134, 0⟩, ⟨11, 264, 2, 5486791, 5787573, 0, 0, 0⟩, ⟨11, 267, 2, 5787574, 6000000, 953358437, 698468557, 0⟩]
private def mask_g9_2_39 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338660, 47950320, 17331520, 8038736340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_39 : checkProfileCanon false 39 9 2 ivs_g9_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_39) (mask := mask_g9_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_39_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_40_11 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_41
private def ivs_g9_2_40 : List AQInterval := [⟨11, 267, 2, 5227231, 5838946, 40307334374, 40035079714, 0⟩, ⟨11, 267, 2, 5838947, 6000000, 923358437, 668474512, 0⟩]
private def mask_g9_2_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_40 : checkProfileCanon false 40 9 2 ivs_g9_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_40) (mask := mask_g9_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_2_41_11 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_41
private def ivs_g9_2_41 : List AQInterval := [⟨11, 268, 2, 5358302, 6000000, 15787346374, 15524722934, 0⟩]
private def mask_g9_2_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_41 : checkProfileCanon false 41 9 2 ivs_g9_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_41) (mask := mask_g9_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_11.symm)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_41_11.symm)
    (by decide +kernel)

theorem groupLo_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 2 ivs = true := by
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
  | 33 => exact ⟨ivs_g9_2_33, hpr_g9_2_33⟩
  | 34 => exact ⟨ivs_g9_2_34, hpr_g9_2_34⟩
  | 35 => exact ⟨ivs_g9_2_35, hpr_g9_2_35⟩
  | 36 => exact ⟨ivs_g9_2_36, hpr_g9_2_36⟩
  | 37 => exact ⟨ivs_g9_2_37, hpr_g9_2_37⟩
  | 38 => exact ⟨ivs_g9_2_38, hpr_g9_2_38⟩
  | 39 => exact ⟨ivs_g9_2_39, hpr_g9_2_39⟩
  | 40 => exact ⟨ivs_g9_2_40, hpr_g9_2_40⟩
  | 41 => exact ⟨ivs_g9_2_41, hpr_g9_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
