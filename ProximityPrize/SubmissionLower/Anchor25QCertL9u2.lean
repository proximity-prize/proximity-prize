import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup41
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

private abbrev pB_g9_2_5 := baseRank_79_41
private abbrev pT_g9_2_5 := tailRank_79_41
private theorem hpT_g9_2_5 : buildWUTables 79 41 = (pB_g9_2_5, pT_g9_2_5) := rank_eq_79_41
private abbrev pB_g9_2_6 := baseRank_68_36
private abbrev pT_g9_2_6 := tailRank_68_36
private theorem hpT_g9_2_6 : buildWUTables 68 36 = (pB_g9_2_6, pT_g9_2_6) := rank_eq_68_36
private abbrev pB_g9_2_7 := baseRank_59_29
private abbrev pT_g9_2_7 := tailRank_59_29
private theorem hpT_g9_2_7 : buildWUTables 59 29 = (pB_g9_2_7, pT_g9_2_7) := rank_eq_59_29
private abbrev pB_g9_2_13 := baseRank_71_34
private abbrev pT_g9_2_13 := tailRank_71_34
private theorem hpT_g9_2_13 : buildWUTables 71 34 = (pB_g9_2_13, pT_g9_2_13) := rank_eq_71_34
private abbrev pB_g9_2_14 := baseRank_70_34
private abbrev pT_g9_2_14 := tailRank_70_34
private theorem hpT_g9_2_14 : buildWUTables 70 34 = (pB_g9_2_14, pT_g9_2_14) := rank_eq_70_34
private abbrev pB_g9_2_19 := baseRank_75_36
private abbrev pT_g9_2_19 := tailRank_75_36
private theorem hpT_g9_2_19 : buildWUTables 75 36 = (pB_g9_2_19, pT_g9_2_19) := rank_eq_75_36
private abbrev pB_g9_2_20 := baseRank_74_36
private abbrev pT_g9_2_20 := tailRank_74_36
private theorem hpT_g9_2_20 : buildWUTables 74 36 = (pB_g9_2_20, pT_g9_2_20) := rank_eq_74_36
private abbrev pB_g9_2_36 := baseRank_91_45
private abbrev pT_g9_2_36 := tailRank_91_45
private theorem hpT_g9_2_36 : buildWUTables 91 45 = (pB_g9_2_36, pT_g9_2_36) := rank_eq_91_45
private abbrev pB_g9_2_39 := baseRank_54_26
private abbrev pT_g9_2_39 := tailRank_54_26
private theorem hpT_g9_2_39 : buildWUTables 54 26 = (pB_g9_2_39, pT_g9_2_39) := rank_eq_54_26
private abbrev pB_g9_2_51 := baseRank_84_41
private abbrev pT_g9_2_51 := tailRank_84_41
private theorem hpT_g9_2_51 : buildWUTables 84 41 = (pB_g9_2_51, pT_g9_2_51) := rank_eq_84_41
private abbrev pB_g9_2_54 := baseRank_82_41
private abbrev pT_g9_2_54 := tailRank_82_41
private theorem hpT_g9_2_54 : buildWUTables 82 41 = (pB_g9_2_54, pT_g9_2_54) := rank_eq_82_41
private abbrev pB_g9_2_58 := baseRank_82_40
private abbrev pT_g9_2_58 := tailRank_82_40
private theorem hpT_g9_2_58 : buildWUTables 82 40 = (pB_g9_2_58, pT_g9_2_58) := rank_eq_82_40
private def pTbl_g9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g9_2_5, pT_g9_2_5)
  | 6 => (pB_g9_2_6, pT_g9_2_6)
  | 7 => (pB_g9_2_7, pT_g9_2_7)
  | 13 => (pB_g9_2_13, pT_g9_2_13)
  | 14 => (pB_g9_2_14, pT_g9_2_14)
  | 19 => (pB_g9_2_19, pT_g9_2_19)
  | 20 => (pB_g9_2_20, pT_g9_2_20)
  | 36 => (pB_g9_2_36, pT_g9_2_36)
  | 39 => (pB_g9_2_39, pT_g9_2_39)
  | 51 => (pB_g9_2_51, pT_g9_2_51)
  | 54 => (pB_g9_2_54, pT_g9_2_54)
  | 58 => (pB_g9_2_58, pT_g9_2_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_2_7_5 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_41
private theorem hst_g9_2_7_36 : statsWU 298 91 45 = (548067, 93741077, 32379193, 19066821773) := groupStats_298_91_45
private theorem hst_g9_2_7_51 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) := groupStats_293_84_41
private def ivs_g9_2_7 : List AQInterval := [⟨5, 244, 4, 901888, 1640659, 875867457, 0, 0⟩, ⟨51, 262, 4, 1640660, 2047078, 0, 0, 0⟩, ⟨36, 273, 4, 2047079, 2364513, 0, 0, 0⟩, ⟨5, 251, 3, 2364514, 2838272, 43589299430, 42277555599, 0⟩, ⟨5, 220, 1, 2838273, 6000000, 215842101939, 215525762419, 0⟩]
private def mask_g9_2_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391140, 61673840, 20086720, 11631910740)
  | 36 => (548067, 93741077, 32379193, 19066821773)
  | 51 => (465696, 77719334, 25426576, 15506473906)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_7 : checkProfileCanon false 7 9 2 ivs_g9_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_7) (mask := mask_g9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_7_36.symm | inr hi => subst hi; exact hst_g9_2_7_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_8_5 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_41
private theorem hst_g9_2_8_36 : statsWU 297 91 45 = (545905, 93096801, 32248392, 18874827525) := groupStats_297_91_45
private theorem hst_g9_2_8_51 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) := groupStats_292_84_41
private def ivs_g9_2_8 : List AQInterval := [⟨51, 255, 4, 1032959, 1706717, 55107786073, 53403477013, 0⟩, ⟨51, 264, 4, 1706718, 2097934, 0, 0, 0⟩, ⟨36, 274, 4, 2097935, 2391307, 0, 0, 0⟩, ⟨5, 251, 3, 2391308, 2864714, 31176030789, 30310369233, 0⟩, ⟨51, 270, 3, 2864715, 3446488, 9959708818, 9093313806, 0⟩, ⟨5, 249, 2, 3446489, 6000000, 0, 0, 0⟩]
private def mask_g9_2_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389500, 61219560, 20000620, 11506075180)
  | 36 => (545905, 93096801, 32248392, 18874827525)
  | 51 => (463848, 77177870, 25323417, 15347824954)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_8 : checkProfileCanon false 8 9 2 ivs_g9_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_8) (mask := mask_g9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_8_36.symm | inr hi => subst hi; exact hst_g9_2_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_9_5 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_41
private theorem hst_g9_2_9_36 : statsWU 296 91 45 = (543743, 92454687, 32117591, 18684119667) := groupStats_296_91_45
private theorem hst_g9_2_9_51 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) := groupStats_291_84_41
private def ivs_g9_2_9 : List AQInterval := [⟨51, 259, 4, 1164030, 1863225, 37549193536, 35951513428, 0⟩, ⟨36, 268, 4, 1863226, 2167648, 0, 0, 0⟩, ⟨5, 246, 3, 2167649, 2504022, 63375071738, 61890098178, 0⟩, ⟨5, 253, 3, 2504023, 2992650, 16636656574, 15912660067, 0⟩, ⟨51, 273, 3, 2992651, 3533269, 24011053109, 23147638595, 0⟩, ⟨5, 251, 2, 3533270, 6000000, 0, 0, 0⟩]
private def mask_g9_2_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (387860, 60766920, 19914520, 11381146540)
  | 36 => (543743, 92454687, 32117591, 18684119667)
  | 51 => (462000, 76638254, 25220258, 15190257082)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_9 : checkProfileCanon false 9 9 2 ivs_g9_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_9) (mask := mask_g9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_9_36.symm | inr hi => subst hi; exact hst_g9_2_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_10_5 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_41
private theorem hst_g9_2_10_36 : statsWU 295 91 45 = (541581, 91814735, 31986790, 18494693875) := groupStats_295_91_45
private theorem hst_g9_2_10_51 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) := groupStats_290_84_41
private def ivs_g9_2_10 : List AQInterval := [⟨51, 263, 4, 1295101, 1996011, 23486054321, 22165002316, 0⟩, ⟨36, 272, 4, 1996012, 2311331, 2751709561, 1402744707, 0⟩, ⟨5, 249, 3, 2311332, 2715952, 42641318293, 41495436742, 0⟩, ⟨5, 257, 3, 2715953, 3213604, 0, 0, 0⟩, ⟨5, 244, 2, 3213605, 4001143, 172158398676, 171632406131, 0⟩, ⟨5, 252, 2, 4001144, 6000000, 0, 0, 0⟩]
private def mask_g9_2_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386220, 60315920, 19828420, 11257121540)
  | 36 => (541581, 91814735, 31986790, 18494693875)
  | 51 => (460152, 76100486, 25117099, 15033766594)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_10 : checkProfileCanon false 10 9 2 ivs_g9_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_10) (mask := mask_g9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_10_36.symm | inr hi => subst hi; exact hst_g9_2_10_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_11_5 : statsWU 273 79 41 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_41
private theorem hst_g9_2_11_36 : statsWU 294 91 45 = (539419, 91176945, 31855989, 18306545825) := groupStats_294_91_45
private theorem hst_g9_2_11_51 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) := groupStats_289_84_41
private def ivs_g9_2_11 : List AQInterval := [⟨51, 266, 4, 1426172, 2116889, 3953184734, 2836587968, 0⟩, ⟨36, 275, 4, 2116890, 2389545, 8441723995, 6926804098, 0⟩, ⟨5, 251, 3, 2389546, 2803519, 45881798904, 44443570488, 0⟩, ⟨5, 259, 3, 2803520, 3296998, 880828791, 152365824, 0⟩, ⟨36, 282, 3, 3296999, 3844236, 48196793395, 47189678064, 0⟩, ⟨5, 253, 2, 3844237, 6000000, 0, 0, 0⟩]
private def mask_g9_2_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384580, 59866560, 19742320, 11133996900)
  | 36 => (539419, 91176945, 31855989, 18306545825)
  | 51 => (458304, 75564566, 25013940, 14878349794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_11 : checkProfileCanon false 11 9 2 ivs_g9_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_11) (mask := mask_g9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_11_36.symm | inr hi => subst hi; exact hst_g9_2_11_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_12_5 : statsWU 272 79 41 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_41
private theorem hst_g9_2_12_36 : statsWU 293 91 45 = (537257, 90541317, 31725188, 18119671193) := groupStats_293_91_45
private theorem hst_g9_2_12_51 : statsWU 288 84 41 = (456456, 75030494, 24910781, 14724002986) := groupStats_288_84_41
private def ivs_g9_2_12 : List AQInterval := [⟨51, 268, 4, 1557243, 2138218, 0, 0, 0⟩, ⟨36, 275, 4, 2138219, 2395419, 0, 0, 0⟩, ⟨5, 251, 3, 2395420, 2792542, 47091755646, 45615454158, 0⟩, ⟨5, 259, 3, 2792543, 3252813, 13814061649, 12495936074, 0⟩, ⟨51, 278, 3, 3252814, 3776979, 9123014127, 8270048018, 0⟩, ⟨5, 255, 2, 3776980, 6000000, 0, 0, 0⟩]
private def mask_g9_2_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382940, 59418840, 19656220, 11011769340)
  | 36 => (537257, 90541317, 31725188, 18119671193)
  | 51 => (456456, 75030494, 24910781, 14724002986)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_12 : checkProfileCanon false 12 9 2 ivs_g9_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_12) (mask := mask_g9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_12_36.symm | inr hi => subst hi; exact hst_g9_2_12_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_13_5 : statsWU 271 79 41 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_41
private theorem hst_g9_2_13_6 : statsWU 256 68 36 = (273175, 39485425, 12089805, 6867169925) := groupStats_256_68_36
private theorem hst_g9_2_13_7 : statsWU 204 59 29 = (163215, 18983315, 6248515, 2639442455) := groupStats_204_59_29
private theorem hst_g9_2_13_19 : statsWU 254 75 36 = (321900, 46733960, 15664690, 8093565740) := groupStats_254_75_36
private theorem hst_g9_2_13_39 : statsWU 204 54 26 = (139374, 16046541, 4889520, 2224554939) := groupStats_204_54_26
private def ivs_g9_2_13 : List AQInterval := [⟨6, 235, 3, 1688314, 2452945, 5939363241, 5316592774, 0⟩, ⟨19, 239, 3, 2452946, 2903754, 2010181132, 1395615727, 0⟩, ⟨39, 193, 2, 2903755, 3459949, 4784119967, 4598272912, 0⟩, ⟨7, 201, 2, 3459950, 4162499, 1847945505, 1630701330, 0⟩, ⟨5, 256, 2, 4162500, 6000000, 0, 0, 0⟩]
private def mask_g9_2_13 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 19) || ((i == 39)))))
private def pSt_g9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (381300, 58972760, 19570120, 10890435580)
  | 6 => (273175, 39485425, 12089805, 6867169925)
  | 7 => (163215, 18983315, 6248515, 2639442455)
  | 19 => (321900, 46733960, 15664690, 8093565740)
  | 39 => (139374, 16046541, 4889520, 2224554939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_13 : checkProfileCanon false 13 9 2 ivs_g9_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_13) (mask := mask_g9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_19.symm | inr hi => subst hi; exact hpT_g9_2_39.symm)
    (by intro i hi; unfold mask_g9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_13_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_13_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_13_19.symm | inr hi => subst hi; exact hst_g9_2_13_39.symm)
    (by decide +kernel)

private theorem hst_g9_2_14_5 : statsWU 270 79 41 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_41
private theorem hst_g9_2_14_36 : statsWU 291 91 45 = (532933, 89276547, 31463586, 17749724887) := groupStats_291_91_45
private theorem hst_g9_2_14_51 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) := groupStats_286_84_41
private def ivs_g9_2_14 : List AQInterval := [⟨36, 275, 4, 1819385, 2355365, 12644715753, 11323727802, 0⟩, ⟨5, 249, 3, 2355366, 2695013, 37277270676, 36009454447, 0⟩, ⟨5, 256, 3, 2695014, 3139676, 0, 0, 0⟩, ⟨51, 275, 3, 3139677, 3608318, 12593782405, 11558379480, 0⟩, ⟨36, 288, 3, 3608319, 4182502, 13406463087, 12409943501, 0⟩, ⟨5, 258, 2, 4182503, 6000000, 0, 0, 0⟩]
private def mask_g9_2_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379660, 58528320, 19484020, 10769992340)
  | 36 => (532933, 89276547, 31463586, 17749724887)
  | 51 => (452760, 73967894, 24704463, 14418504562)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_14 : checkProfileCanon false 14 9 2 ivs_g9_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_14) (mask := mask_g9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_14_36.symm | inr hi => subst hi; exact hst_g9_2_14_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_15_5 : statsWU 269 79 41 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_41
private theorem hst_g9_2_15_36 : statsWU 290 91 45 = (530771, 88647405, 31332785, 17566644565) := groupStats_290_91_45
private theorem hst_g9_2_15_51 : statsWU 285 84 41 = (450912, 73439366, 24601304, 14267345554) := groupStats_285_84_41
private def ivs_g9_2_15 : List AQInterval := [⟨36, 278, 4, 1950456, 2423813, 0, 0, 0⟩, ⟨5, 251, 3, 2423814, 2784427, 41790564203, 40056442357, 0⟩, ⟨5, 258, 3, 2784428, 3226968, 629495857, 0, 0⟩, ⟨51, 277, 3, 3226969, 3708730, 10221578067, 9083071391, 0⟩, ⟨36, 290, 3, 3708731, 4280202, 7408036484, 6399621930, 0⟩, ⟨5, 259, 2, 4280203, 6000000, 0, 0, 0⟩]
private def mask_g9_2_15 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378020, 58085520, 19397920, 10650436340)
  | 36 => (530771, 88647405, 31332785, 17566644565)
  | 51 => (450912, 73439366, 24601304, 14267345554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_15 : checkProfileCanon false 15 9 2 ivs_g9_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_15) (mask := mask_g9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_15_36.symm | inr hi => subst hi; exact hst_g9_2_15_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_16_5 : statsWU 268 79 41 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_41
private theorem hst_g9_2_16_7 : statsWU 201 59 29 = (160425, 18416945, 6139240, 2524467485) := groupStats_201_59_29
private theorem hst_g9_2_16_13 : statsWU 201 71 34 = (221445, 26038075, 10141460, 3597694555) := groupStats_201_71_34
private theorem hst_g9_2_16_14 : statsWU 258 70 34 = (290080, 42356860, 13205080, 7429016140) := groupStats_258_70_34
private def ivs_g9_2_16 : List AQInterval := [⟨14, 244, 3, 2081527, 2747110, 10385667969, 9704343262, 0⟩, ⟨5, 257, 3, 2747111, 3173299, 1056896865, 332799958, 0⟩, ⟨7, 196, 2, 3173300, 3704091, 12960201732, 12688192170, 0⟩, ⟨13, 202, 2, 3704092, 4410950, 17448973854, 17039834323, 0⟩, ⟨5, 229, 1, 4410951, 6000000, 275969200463, 275660092135, 0⟩]
private def mask_g9_2_16 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14))))
private def pSt_g9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376380, 57644360, 19311820, 10531764300)
  | 7 => (160425, 18416945, 6139240, 2524467485)
  | 13 => (221445, 26038075, 10141460, 3597694555)
  | 14 => (290080, 42356860, 13205080, 7429016140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_16 : checkProfileCanon false 16 9 2 ivs_g9_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_16) (mask := mask_g9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_16_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_16_13.symm | inr hi => subst hi; exact hst_g9_2_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_17_5 : statsWU 267 79 41 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_41
private theorem hst_g9_2_17_7 : statsWU 200 59 29 = (159495, 18230015, 6102815, 2486894555) := groupStats_200_59_29
private theorem hst_g9_2_17_13 : statsWU 200 71 34 = (220115, 25770745, 10078775, 3543961225) := groupStats_200_71_34
private theorem hst_g9_2_17_14 : statsWU 257 70 34 = (288785, 42022750, 13144880, 7342815760) := groupStats_257_70_34
private theorem hst_g9_2_17_36 : statsWU 288 91 45 = (526447, 87395607, 31071183, 17204247963) := groupStats_288_91_45
private def ivs_g9_2_17 : List AQInterval := [⟨14, 246, 3, 2212598, 2845583, 186199410, 0, 0⟩, ⟨5, 259, 3, 2845584, 3256686, 0, 0, 0⟩, ⟨7, 197, 2, 3256687, 3785315, 9533892479, 9232027957, 0⟩, ⟨13, 204, 2, 3785316, 4521450, 22458809052, 21976894196, 0⟩, ⟨36, 274, 2, 4521451, 6000000, 76453907627, 75738647989, 0⟩]
private def mask_g9_2_17 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14) || ((i == 36)))))
private def pSt_g9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374740, 57204840, 19225720, 10413972940)
  | 7 => (159495, 18230015, 6102815, 2486894555)
  | 13 => (220115, 25770745, 10078775, 3543961225)
  | 14 => (288785, 42022750, 13144880, 7342815760)
  | 36 => (526447, 87395607, 31071183, 17204247963)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_17 : checkProfileCanon false 17 9 2 ivs_g9_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_17) (mask := mask_g9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_14.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_17_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_17_14.symm | inr hi => subst hi; exact hst_g9_2_17_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_18_5 : statsWU 266 79 41 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_41
private theorem hst_g9_2_18_7 : statsWU 199 59 29 = (158565, 18044015, 6066390, 2449694555) := groupStats_199_59_29
private theorem hst_g9_2_18_13 : statsWU 199 71 34 = (218785, 25504745, 10016090, 3490761225) := groupStats_199_71_34
private theorem hst_g9_2_18_14 : statsWU 256 70 34 = (287490, 41689935, 13084680, 7257282305) := groupStats_256_70_34
private def ivs_g9_2_18 : List AQInterval := [⟨14, 248, 3, 2343669, 2862000, 0, 0, 0⟩, ⟨5, 259, 3, 2862001, 3249288, 0, 0, 0⟩, ⟨7, 196, 2, 3249289, 3730506, 5256072640, 5040331374, 0⟩, ⟨13, 202, 2, 3730507, 4384875, 17393344855, 16969515634, 0⟩, ⟨13, 213, 2, 4384876, 5247305, 0, 0, 0⟩, ⟨5, 263, 2, 5247306, 6000000, 0, 0, 0⟩]
private def mask_g9_2_18 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14))))
private def pSt_g9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373100, 56766960, 19139620, 10297058980)
  | 7 => (158565, 18044015, 6066390, 2449694555)
  | 13 => (218785, 25504745, 10016090, 3490761225)
  | 14 => (287490, 41689935, 13084680, 7257282305)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_18 : checkProfileCanon false 18 9 2 ivs_g9_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_18) (mask := mask_g9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => subst hi; exact hpT_g9_2_14.symm)
    (by intro i hi; unfold mask_g9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_18_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_18_13.symm | inr hi => subst hi; exact hst_g9_2_18_14.symm)
    (by decide +kernel)

private theorem hst_g9_2_19_5 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_41
private theorem hst_g9_2_19_7 : statsWU 198 59 29 = (157635, 17858945, 6029965, 2412865625) := groupStats_198_59_29
private theorem hst_g9_2_19_13 : statsWU 198 71 34 = (217455, 25240075, 9953405, 3438091895) := groupStats_198_71_34
private theorem hst_g9_2_19_19 : statsWU 248 75 36 = (313020, 44500640, 15222466, 7531859860) := groupStats_248_75_36
private def ivs_g9_2_19 : List AQInterval := [⟨19, 244, 3, 2474740, 2994927, 13938885875, 13158766605, 0⟩, ⟨5, 262, 3, 2994928, 3351079, 2215427738, 1457960480, 0⟩, ⟨7, 198, 2, 3351080, 3843672, 7011752328, 6794526524, 0⟩, ⟨13, 204, 2, 3843673, 4559085, 12098712459, 11764391359, 0⟩, ⟨13, 216, 2, 4559086, 5396831, 0, 0, 0⟩, ⟨5, 264, 2, 5396832, 6000000, 0, 0, 0⟩]
private def mask_g9_2_19 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 19))))
private def pSt_g9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371460, 56330720, 19053520, 10181019140)
  | 7 => (157635, 17858945, 6029965, 2412865625)
  | 13 => (217455, 25240075, 9953405, 3438091895)
  | 19 => (313020, 44500640, 15222466, 7531859860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_19 : checkProfileCanon false 19 9 2 ivs_g9_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_19) (mask := mask_g9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => subst hi; exact hpT_g9_2_19.symm)
    (by intro i hi; unfold mask_g9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_19_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_19_13.symm | inr hi => subst hi; exact hst_g9_2_19_19.symm)
    (by decide +kernel)

private theorem hst_g9_2_20_5 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_41
private theorem hst_g9_2_20_20 : statsWU 203 74 36 = (240981, 28744079, 11497861, 4017490451) := groupStats_203_74_36
private theorem hst_g9_2_20_36 : statsWU 285 91 45 = (519961, 85534125, 30678780, 16669998305) := groupStats_285_91_45
private theorem hst_g9_2_20_51 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) := groupStats_280_84_41
private def ivs_g9_2_20 : List AQInterval := [⟨5, 259, 3, 2605811, 3145822, 24346955933, 23460068164, 0⟩, ⟨51, 275, 3, 3145823, 3542642, 28178104739, 26185888805, 0⟩, ⟨36, 286, 3, 3542643, 4020337, 28236578058, 26972513386, 0⟩, ⟨20, 211, 2, 4020338, 4828796, 15791058721, 15421048068, 0⟩, ⟨36, 278, 2, 4828797, 5695371, 168040057796, 167122855033, 0⟩, ⟨5, 265, 2, 5695372, 6000000, 0, 0, 0⟩]
private def mask_g9_2_20 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | 20 => (240981, 28744079, 11497861, 4017490451)
  | 36 => (519961, 85534125, 30678780, 16669998305)
  | 51 => (441672, 70824446, 24085509, 13527304714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_20 : checkProfileCanon false 20 9 2 ivs_g9_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_20) (mask := mask_g9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_20_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_20_36.symm | inr hi => subst hi; exact hst_g9_2_20_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_21_5 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_41
private theorem hst_g9_2_21_20 : statsWU 202 74 36 = (239538, 28451150, 11426932, 3958025864) := groupStats_202_74_36
private theorem hst_g9_2_21_36 : statsWU 284 91 45 = (517799, 84917955, 30547979, 16494389855) := groupStats_284_91_45
private theorem hst_g9_2_21_51 : statsWU 279 84 41 = (439824, 70307006, 23982350, 13382421514) := groupStats_279_84_41
private def ivs_g9_2_21 : List AQInterval := [⟨5, 261, 3, 2736882, 3281383, 6973159467, 6247644087, 0⟩, ⟨51, 277, 3, 3281384, 3679998, 3357486407, 2506719208, 0⟩, ⟨36, 289, 3, 3679999, 4163851, 24562595660, 22793806413, 0⟩, ⟨20, 213, 2, 4163852, 5038099, 2453281016, 2133525353, 0⟩, ⟨36, 281, 2, 5038100, 6000000, 134302105440, 133608004822, 0⟩]
private def mask_g9_2_21 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | 20 => (239538, 28451150, 11426932, 3958025864)
  | 36 => (517799, 84917955, 30547979, 16494389855)
  | 51 => (439824, 70307006, 23982350, 13382421514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_21 : checkProfileCanon false 21 9 2 ivs_g9_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_21) (mask := mask_g9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_21_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_21_36.symm | inr hi => subst hi; exact hst_g9_2_21_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_22_5 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_41
private theorem hst_g9_2_22_13 : statsWU 195 71 34 = (213465, 24454045, 9765350, 3283241325) := groupStats_195_71_34
private theorem hst_g9_2_22_20 : statsWU 201 74 36 = (238095, 28159664, 11356003, 3899145692) := groupStats_201_74_36
private theorem hst_g9_2_22_36 : statsWU 283 91 45 = (515637, 84303947, 30417178, 16320011583) := groupStats_283_91_45
private theorem hst_g9_2_22_51 : statsWU 278 84 41 = (437976, 69791414, 23879191, 13238571346) := groupStats_278_84_41
private def ivs_g9_2_22 : List AQInterval := [⟨5, 264, 3, 2867953, 3376094, 502542839, 0, 0⟩, ⟨51, 279, 3, 3376095, 3774007, 0, 0, 0⟩, ⟨13, 202, 2, 3774008, 4275861, 24302053565, 23842271876, 0⟩, ⟨20, 215, 2, 4275862, 5172741, 1482447394, 1174502276, 0⟩, ⟨36, 281, 2, 5172742, 6000000, 107079936309, 106401312183, 0⟩]
private def mask_g9_2_22 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | 13 => (213465, 24454045, 9765350, 3283241325)
  | 20 => (238095, 28159664, 11356003, 3899145692)
  | 36 => (515637, 84303947, 30417178, 16320011583)
  | 51 => (437976, 69791414, 23879191, 13238571346)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_22 : checkProfileCanon false 22 9 2 ivs_g9_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_22) (mask := mask_g9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_22_36.symm | inr hi => subst hi; exact hst_g9_2_22_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_23_5 : statsWU 261 79 41 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_41
private theorem hst_g9_2_23_13 : statsWU 194 71 34 = (212135, 24194695, 9702665, 3232668075) := groupStats_194_71_34
private theorem hst_g9_2_23_20 : statsWU 200 74 36 = (236652, 27869621, 11285074, 3840847049) := groupStats_200_74_36
private theorem hst_g9_2_23_36 : statsWU 282 91 45 = (513475, 83692101, 30286377, 16146859165) := groupStats_282_91_45
private theorem hst_g9_2_23_54 : statsWU 251 82 41 = (372204, 54082623, 19768273, 9293785263) := groupStats_251_82_41
private def ivs_g9_2_23 : List AQInterval := [⟨54, 258, 3, 2999024, 3461205, 4675105547, 3935598948, 0⟩, ⟨36, 284, 3, 3461206, 3855792, 47936405273, 45978152799, 0⟩, ⟨13, 203, 2, 3855793, 4408016, 14231755454, 13898736586, 0⟩, ⟨20, 217, 2, 4408017, 5300030, 0, 0, 0⟩, ⟨5, 268, 2, 5300031, 6000000, 6022065500, 5541793930, 0⟩]
private def mask_g9_2_23 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 54)))))
private def pSt_g9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364900, 54602160, 18709120, 9725535380)
  | 13 => (212135, 24194695, 9702665, 3232668075)
  | 20 => (236652, 27869621, 11285074, 3840847049)
  | 36 => (513475, 83692101, 30286377, 16146859165)
  | 54 => (372204, 54082623, 19768273, 9293785263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_23 : checkProfileCanon false 23 9 2 ivs_g9_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_23) (mask := mask_g9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_54.symm)
    (by intro i hi; unfold mask_g9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_23_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_23_36.symm | inr hi => subst hi; exact hst_g9_2_23_54.symm)
    (by decide +kernel)

private theorem hst_g9_2_24_5 : statsWU 260 79 41 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_41
private theorem hst_g9_2_24_13 : statsWU 193 71 34 = (210805, 23936675, 9639980, 3182612195) := groupStats_193_71_34
private theorem hst_g9_2_24_20 : statsWU 199 74 36 = (235209, 27581021, 11214145, 3783127049) := groupStats_199_74_36
private theorem hst_g9_2_24_36 : statsWU 281 91 45 = (511313, 83082417, 30155576, 15974928277) := groupStats_281_91_45
private theorem hst_g9_2_24_51 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) := groupStats_276_84_41
private def ivs_g9_2_24 : List AQInterval := [⟨51, 277, 3, 3130095, 3602380, 28597165484, 27561546459, 0⟩, ⟨36, 287, 3, 3602381, 4043727, 27607466650, 26231042283, 0⟩, ⟨20, 210, 2, 4043728, 4719665, 11809886190, 11440187147, 0⟩, ⟨13, 217, 2, 4719666, 5375405, 0, 0, 0⟩, ⟨5, 268, 2, 5375406, 6000000, 0, 0, 0⟩]
private def mask_g9_2_24 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363260, 54174120, 18623020, 9613816940)
  | 13 => (210805, 23936675, 9639980, 3182612195)
  | 20 => (235209, 27581021, 11214145, 3783127049)
  | 36 => (511313, 83082417, 30155576, 15974928277)
  | 51 => (434280, 68765774, 23672873, 12953955322)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_24 : checkProfileCanon false 24 9 2 ivs_g9_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_24) (mask := mask_g9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_24_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_24_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_24_36.symm | inr hi => subst hi; exact hst_g9_2_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_25_5 : statsWU 259 79 41 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_41
private theorem hst_g9_2_25_20 : statsWU 198 74 36 = (233766, 27293864, 11143216, 3725982806) := groupStats_198_74_36
private theorem hst_g9_2_25_36 : statsWU 280 91 45 = (509151, 82474895, 30024775, 15804214595) := groupStats_280_91_45
private theorem hst_g9_2_25_51 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) := groupStats_275_84_41
private def ivs_g9_2_25 : List AQInterval := [⟨51, 280, 3, 3261166, 3763665, 14262237329, 13054168197, 0⟩, ⟨36, 290, 3, 3763666, 4234722, 1226147533, 208544249, 0⟩, ⟨20, 214, 2, 4234723, 5012437, 11073057968, 10694135639, 0⟩, ⟨5, 265, 2, 5012438, 5564308, 58915136796, 57966893188, 0⟩, ⟨5, 268, 2, 5564309, 6000000, 0, 0, 0⟩]
private def mask_g9_2_25 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (361620, 53747720, 18536920, 9502952940)
  | 20 => (233766, 27293864, 11143216, 3725982806)
  | 36 => (509151, 82474895, 30024775, 15804214595)
  | 51 => (432432, 68255726, 23569714, 12813182074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_25 : checkProfileCanon false 25 9 2 ivs_g9_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_25) (mask := mask_g9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_25_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_25_36.symm | inr hi => subst hi; exact hst_g9_2_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_26_5 : statsWU 258 79 41 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_41
private theorem hst_g9_2_26_20 : statsWU 197 74 36 = (232323, 27008150, 11072287, 3669411434) := groupStats_197_74_36
private theorem hst_g9_2_26_36 : statsWU 279 91 45 = (506989, 81869535, 29893974, 15634713795) := groupStats_279_91_45
private theorem hst_g9_2_26_51 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) := groupStats_274_84_41
private def ivs_g9_2_26 : List AQInterval := [⟨51, 283, 3, 3392237, 3896597, 4103357094, 3246425172, 0⟩, ⟨36, 293, 3, 3896598, 4362471, 0, 0, 0⟩, ⟨20, 216, 2, 4362472, 5161735, 6570679654, 6121491204, 0⟩, ⟨5, 267, 2, 5161736, 5822084, 36542480554, 35664267398, 0⟩, ⟨5, 268, 2, 5822085, 6000000, 0, 0, 0⟩]
private def mask_g9_2_26 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359980, 53322960, 18450820, 9392940100)
  | 20 => (232323, 27008150, 11072287, 3669411434)
  | 36 => (506989, 81869535, 29893974, 15634713795)
  | 51 => (430584, 67747526, 23466555, 12673427074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_26 : checkProfileCanon false 26 9 2 ivs_g9_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_26) (mask := mask_g9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_51.symm)
    (by intro i hi; unfold mask_g9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_26_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_26_36.symm | inr hi => subst hi; exact hst_g9_2_26_51.symm)
    (by decide +kernel)

private theorem hst_g9_2_27_5 : statsWU 257 79 41 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_41
private theorem hst_g9_2_27_20 : statsWU 196 74 36 = (230880, 26723879, 11001358, 3613410047) := groupStats_196_74_36
private theorem hst_g9_2_27_36 : statsWU 278 91 45 = (504827, 81266337, 29763173, 15466421553) := groupStats_278_91_45
private def ivs_g9_2_27 : List AQInterval := [⟨36, 289, 3, 3523308, 4075449, 39464884433, 38217866986, 0⟩, ⟨20, 210, 2, 4075450, 4645859, 16632149702, 16254697947, 0⟩, ⟨20, 220, 2, 4645860, 5434421, 0, 0, 0⟩, ⟨5, 268, 2, 5434422, 6000000, 0, 0, 0⟩]
private def mask_g9_2_27 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358340, 52899840, 18364720, 9283775140)
  | 20 => (230880, 26723879, 11001358, 3613410047)
  | 36 => (504827, 81266337, 29763173, 15466421553)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_27 : checkProfileCanon false 27 9 2 ivs_g9_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_27) (mask := mask_g9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_27_20.symm | inr hi => subst hi; exact hst_g9_2_27_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_28_5 : statsWU 256 79 41 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_41
private theorem hst_g9_2_28_20 : statsWU 195 74 36 = (229437, 26441051, 10930429, 3557975759) := groupStats_195_74_36
private theorem hst_g9_2_28_36 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) := groupStats_277_91_45
private theorem hst_g9_2_28_58 : statsWU 246 82 40 = (363178, 51856882, 19270656, 8741948332) := groupStats_246_82_40
private def ivs_g9_2_28 : List AQInterval := [⟨36, 292, 3, 3654379, 4254970, 18430369822, 17427209537, 0⟩, ⟨20, 213, 2, 4254971, 4952700, 1700193031, 1401238203, 0⟩, ⟨58, 257, 2, 4952701, 5527450, 59417940455, 58582046954, 0⟩, ⟨5, 268, 2, 5527451, 6000000, 0, 0, 0⟩]
private def mask_g9_2_28 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 58))))
private def pSt_g9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356700, 52478360, 18278620, 9175454780)
  | 20 => (229437, 26441051, 10930429, 3557975759)
  | 36 => (502665, 80665301, 29632372, 15299333545)
  | 58 => (363178, 51856882, 19270656, 8741948332)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_28 : checkProfileCanon false 28 9 2 ivs_g9_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_28) (mask := mask_g9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_36.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_28_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_28_36.symm | inr hi => subst hi; exact hst_g9_2_28_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_29_5 : statsWU 255 79 41 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_41
private theorem hst_g9_2_29_20 : statsWU 194 74 36 = (227994, 26159666, 10859500, 3503105684) := groupStats_194_74_36
private theorem hst_g9_2_29_36 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) := groupStats_276_91_45
private def ivs_g9_2_29 : List AQInterval := [⟨36, 295, 3, 3785450, 4406196, 2656399246, 1653159757, 0⟩, ⟨20, 216, 2, 4406197, 5154032, 1079408855, 775750826, 0⟩, ⟨5, 266, 2, 5154033, 5726647, 34373848439, 33634140417, 0⟩, ⟨5, 269, 2, 5726648, 6000000, 0, 0, 0⟩]
private def mask_g9_2_29 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (355060, 52058520, 18192520, 9067975740)
  | 20 => (227994, 26159666, 10859500, 3503105684)
  | 36 => (500503, 80066427, 29501571, 15133445447)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_29 : checkProfileCanon false 29 9 2 ivs_g9_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_29) (mask := mask_g9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_29_20.symm | inr hi => subst hi; exact hst_g9_2_29_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_30_5 : statsWU 254 79 41 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_41
private theorem hst_g9_2_30_20 : statsWU 193 74 36 = (226551, 25879724, 10788571, 3448796936) := groupStats_193_74_36
private theorem hst_g9_2_30_36 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) := groupStats_275_91_45
private def ivs_g9_2_30 : List AQInterval := [⟨36, 298, 3, 3916521, 4476480, 0, 0, 0⟩, ⟨20, 217, 2, 4476481, 5206943, 0, 0, 0⟩, ⟨5, 267, 2, 5206944, 5808446, 32297039681, 31654794478, 0⟩, ⟨5, 269, 2, 5808447, 6000000, 0, 0, 0⟩]
private def mask_g9_2_30 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353420, 51640320, 18106420, 8961334740)
  | 20 => (226551, 25879724, 10788571, 3448796936)
  | 36 => (498341, 79469715, 29370770, 14968752935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_30 : checkProfileCanon false 30 9 2 ivs_g9_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_30) (mask := mask_g9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_30_20.symm | inr hi => subst hi; exact hst_g9_2_30_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_31_5 : statsWU 253 79 41 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_41
private theorem hst_g9_2_31_20 : statsWU 192 74 36 = (225108, 25601225, 10717642, 3395046629) := groupStats_192_74_36
private theorem hst_g9_2_31_36 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) := groupStats_274_91_45
private def ivs_g9_2_31 : List AQInterval := [⟨36, 298, 3, 4047592, 4455226, 0, 0, 0⟩, ⟨20, 217, 2, 4455227, 5178025, 2055628696, 1753979057, 0⟩, ⟨5, 267, 2, 5178026, 5715840, 48405864621, 47491860630, 0⟩, ⟨5, 269, 2, 5715841, 6000000, 0, 0, 0⟩]
private def mask_g9_2_31 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 20 => (225108, 25601225, 10717642, 3395046629)
  | 36 => (496179, 78875165, 29239969, 14805251685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_31 : checkProfileCanon false 31 9 2 ivs_g9_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_31) (mask := mask_g9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => subst hi; exact hpT_g9_2_36.symm)
    (by intro i hi; unfold mask_g9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_31_20.symm | inr hi => subst hi; exact hst_g9_2_31_36.symm)
    (by decide +kernel)

private theorem hst_g9_2_32_5 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_41
private theorem hst_g9_2_32_13 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) := groupStats_185_71_34
private theorem hst_g9_2_32_20 : statsWU 191 74 36 = (223665, 25324169, 10646713, 3341851877) := groupStats_191_74_36
private def ivs_g9_2_32 : List AQInterval := [⟨13, 210, 2, 4178663, 4744535, 9518529827, 9252837903, 0⟩, ⟨20, 221, 2, 4744536, 5396437, 0, 0, 0⟩, ⟨5, 269, 2, 5396438, 6000000, 10187566045, 9623497158, 0⟩]
private def mask_g9_2_32 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20)))
private def pSt_g9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 13 => (200165, 21920395, 9138500, 2800471275)
  | 20 => (223665, 25324169, 10646713, 3341851877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_32 : checkProfileCanon false 32 9 2 ivs_g9_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_32) (mask := mask_g9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_13.symm | inr hi => subst hi; exact hpT_g9_2_20.symm)
    (by intro i hi; unfold mask_g9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_32_13.symm | inr hi => subst hi; exact hst_g9_2_32_20.symm)
    (by decide +kernel)

private theorem hst_g9_2_33_5 : statsWU 251 79 41 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_41
private theorem hst_g9_2_33_20 : statsWU 190 74 36 = (222222, 25048556, 10575784, 3289209794) := groupStats_190_74_36
private theorem hst_g9_2_33_58 : statsWU 241 82 40 = (354363, 49706022, 18790341, 8217120862) := groupStats_241_82_40
private def ivs_g9_2_33 : List AQInterval := [⟨20, 216, 2, 4309734, 5033786, 6653539504, 6245016067, 0⟩, ⟨58, 258, 2, 5033787, 5624446, 50895811548, 49878787272, 0⟩, ⟨5, 269, 2, 5624447, 6000000, 0, 0, 0⟩]
private def mask_g9_2_33 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 20 => (222222, 25048556, 10575784, 3289209794)
  | 58 => (354363, 49706022, 18790341, 8217120862)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_33 : checkProfileCanon false 33 9 2 ivs_g9_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_33) (mask := mask_g9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_33_20.symm | inr hi => subst hi; exact hst_g9_2_33_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_34_5 : statsWU 250 79 41 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_41
private theorem hst_g9_2_34_20 : statsWU 189 74 36 = (220779, 24774386, 10504855, 3237117494) := groupStats_189_74_36
private def ivs_g9_2_34 : List AQInterval := [⟨20, 219, 2, 4440805, 5240433, 0, 0, 0⟩, ⟨5, 267, 2, 5240434, 5755653, 34804839513, 33688587407, 0⟩, ⟨5, 269, 2, 5755654, 6000000, 0, 0, 0⟩]
private def mask_g9_2_34 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346860, 49983920, 17762020, 8543085540)
  | 20 => (220779, 24774386, 10504855, 3237117494)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_34 : checkProfileCanon false 34 9 2 ivs_g9_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_34) (mask := mask_g9_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_20.symm)
    (by intro i hi; unfold mask_g9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_34_5.symm | inr hi => subst hi; exact hst_g9_2_34_20.symm)
    (by decide +kernel)

private theorem hst_g9_2_35_5 : statsWU 249 79 41 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_41
private theorem hst_g9_2_35_20 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) := groupStats_188_74_36
private def ivs_g9_2_35 : List AQInterval := [⟨20, 222, 2, 4571876, 5343444, 0, 0, 0⟩, ⟨5, 269, 2, 5343445, 5895485, 34372306838, 33616084503, 0⟩, ⟨5, 269, 2, 5895486, 6000000, 0, 0, 0⟩]
private def mask_g9_2_35 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345220, 49573920, 17675920, 8440585540)
  | 20 => (219336, 24501659, 10433926, 3185572091)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_35 : checkProfileCanon false 35 9 2 ivs_g9_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_35) (mask := mask_g9_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_20.symm)
    (by intro i hi; unfold mask_g9_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_35_5.symm | inr hi => subst hi; exact hst_g9_2_35_20.symm)
    (by decide +kernel)

private theorem hst_g9_2_36_5 : statsWU 248 79 41 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_41
private theorem hst_g9_2_36_20 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) := groupStats_187_74_36
private def ivs_g9_2_36 : List AQInterval := [⟨20, 223, 2, 4702947, 5299689, 0, 0, 0⟩, ⟨5, 268, 2, 5299690, 5793696, 37770887115, 36114670907, 0⟩, ⟨5, 269, 2, 5793697, 6000000, 0, 0, 0⟩]
private def mask_g9_2_36 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (217893, 24230375, 10362997, 3134570699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_36 : checkProfileCanon false 36 9 2 ivs_g9_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_36) (mask := mask_g9_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_20.symm)
    (by intro i hi; unfold mask_g9_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_36_5.symm | inr hi => subst hi; exact hst_g9_2_36_20.symm)
    (by decide +kernel)

private theorem hst_g9_2_37_5 : statsWU 247 79 41 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_41
private theorem hst_g9_2_37_20 : statsWU 186 74 36 = (216450, 23960534, 10292068, 3084110432) := groupStats_186_74_36
private theorem hst_g9_2_37_58 : statsWU 237 82 40 = (347311, 48017068, 18406089, 7812607564) := groupStats_237_82_40
private def ivs_g9_2_37 : List AQInterval := [⟨20, 221, 2, 4834018, 5192526, 0, 0, 0⟩, ⟨58, 261, 2, 5192527, 5852466, 46525135565, 45563700461, 0⟩, ⟨5, 269, 2, 5852467, 6000000, 0, 0, 0⟩]
private def mask_g9_2_37 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 20 => (216450, 23960534, 10292068, 3084110432)
  | 58 => (347311, 48017068, 18406089, 7812607564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_37 : checkProfileCanon false 37 9 2 ivs_g9_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_37) (mask := mask_g9_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_2_20.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_37_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_2_37_20.symm | inr hi => subst hi; exact hst_g9_2_37_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_38_5 : statsWU 246 79 41 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_41
private theorem hst_g9_2_38_54 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) := groupStats_236_82_41
private def ivs_g9_2_38 : List AQInterval := [⟨54, 256, 2, 4965089, 5446825, 56879110654, 54783179135, 0⟩, ⟨5, 270, 2, 5446826, 5998053, 22892490896, 22307612782, 0⟩, ⟨5, 270, 2, 5998054, 6000000, 0, 0, 0⟩]
private def mask_g9_2_38 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g9_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 54 => (345744, 47626383, 18326098, 7717968783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_38 : checkProfileCanon false 38 9 2 ivs_g9_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_38) (mask := mask_g9_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_54.symm)
    (by intro i hi; unfold mask_g9_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_38_5.symm | inr hi => subst hi; exact hst_g9_2_38_54.symm)
    (by decide +kernel)

private theorem hst_g9_2_39_5 : statsWU 245 79 41 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_41
private theorem hst_g9_2_39_58 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) := groupStats_235_82_40
private def ivs_g9_2_39 : List AQInterval := [⟨58, 259, 2, 5096160, 5688009, 47390810186, 46696613068, 0⟩, ⟨5, 270, 2, 5688010, 6000000, 0, 0, 0⟩]
private def mask_g9_2_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (343785, 47183169, 18213963, 7615389569)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_39 : checkProfileCanon false 39 9 2 ivs_g9_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_39) (mask := mask_g9_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_39_5.symm | inr hi => subst hi; exact hst_g9_2_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_40_5 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_41
private theorem hst_g9_2_40_58 : statsWU 234 82 40 = (342022, 46768864, 18117900, 7518027894) := groupStats_234_82_40
private def ivs_g9_2_40 : List AQInterval := [⟨58, 262, 2, 5227231, 5960934, 36061745912, 35396845895, 0⟩, ⟨5, 270, 2, 5960935, 6000000, 0, 0, 0⟩]
private def mask_g9_2_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337020, 47548520, 17245420, 7940295340)
  | 58 => (342022, 46768864, 18117900, 7518027894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_40 : checkProfileCanon false 40 9 2 ivs_g9_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_40) (mask := mask_g9_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_2_5.symm | inr hi => subst hi; exact hpT_g9_2_58.symm)
    (by intro i hi; unfold mask_g9_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_2_40_5.symm | inr hi => subst hi; exact hst_g9_2_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_2_41_5 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_41
private def ivs_g9_2_41 : List AQInterval := [⟨5, 268, 2, 5358302, 5698457, 41286344369, 33921917060, 0⟩, ⟨5, 270, 2, 5698458, 6000000, 0, 0, 0⟩]
private def mask_g9_2_41 (i : Nat) : Bool := (i == 5)
private def pSt_g9_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_2_41 : checkProfileCanon false 41 9 2 ivs_g9_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_2) (ySt := yStLit) (pSt := pSt_g9_2_41) (mask := mask_g9_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_2_5.symm)
    (by intro i hi; unfold mask_g9_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_2_41_5.symm)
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
