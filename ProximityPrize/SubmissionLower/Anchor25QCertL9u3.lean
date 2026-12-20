import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g9_3_0 := baseRank_62_29
private abbrev pT_g9_3_0 := tailRank_62_29
private theorem hpT_g9_3_0 : buildWUTables 62 29 = (pB_g9_3_0, pT_g9_3_0) := rank_eq_62_29
private abbrev pB_g9_3_5 := baseRank_79_40
private abbrev pT_g9_3_5 := tailRank_79_40
private theorem hpT_g9_3_5 : buildWUTables 79 40 = (pB_g9_3_5, pT_g9_3_5) := rank_eq_79_40
private abbrev pB_g9_3_6 := baseRank_68_35
private abbrev pT_g9_3_6 := tailRank_68_35
private theorem hpT_g9_3_6 : buildWUTables 68 35 = (pB_g9_3_6, pT_g9_3_6) := rank_eq_68_35
private abbrev pB_g9_3_7 := baseRank_59_28
private abbrev pT_g9_3_7 := tailRank_59_28
private theorem hpT_g9_3_7 : buildWUTables 59 28 = (pB_g9_3_7, pT_g9_3_7) := rank_eq_59_28
private abbrev pB_g9_3_13 := baseRank_71_33
private abbrev pT_g9_3_13 := tailRank_71_33
private theorem hpT_g9_3_13 : buildWUTables 71 33 = (pB_g9_3_13, pT_g9_3_13) := rank_eq_71_33
private abbrev pB_g9_3_14 := baseRank_70_33
private abbrev pT_g9_3_14 := tailRank_70_33
private theorem hpT_g9_3_14 : buildWUTables 70 33 = (pB_g9_3_14, pT_g9_3_14) := rank_eq_70_33
private abbrev pB_g9_3_19 := baseRank_75_35
private abbrev pT_g9_3_19 := tailRank_75_35
private theorem hpT_g9_3_19 : buildWUTables 75 35 = (pB_g9_3_19, pT_g9_3_19) := rank_eq_75_35
private abbrev pB_g9_3_20 := baseRank_74_35
private abbrev pT_g9_3_20 := tailRank_74_35
private theorem hpT_g9_3_20 : buildWUTables 74 35 = (pB_g9_3_20, pT_g9_3_20) := rank_eq_74_35
private abbrev pB_g9_3_36 := baseRank_91_44
private abbrev pT_g9_3_36 := tailRank_91_44
private theorem hpT_g9_3_36 : buildWUTables 91 44 = (pB_g9_3_36, pT_g9_3_36) := rank_eq_91_44
private abbrev pB_g9_3_39 := baseRank_54_25
private abbrev pT_g9_3_39 := tailRank_54_25
private theorem hpT_g9_3_39 : buildWUTables 54 25 = (pB_g9_3_39, pT_g9_3_39) := rank_eq_54_25
private abbrev pB_g9_3_51 := baseRank_84_40
private abbrev pT_g9_3_51 := tailRank_84_40
private theorem hpT_g9_3_51 : buildWUTables 84 40 = (pB_g9_3_51, pT_g9_3_51) := rank_eq_84_40
private abbrev pB_g9_3_54 := baseRank_82_40
private abbrev pT_g9_3_54 := tailRank_82_40
private theorem hpT_g9_3_54 : buildWUTables 82 40 = (pB_g9_3_54, pT_g9_3_54) := rank_eq_82_40
private abbrev pB_g9_3_58 := baseRank_82_39
private abbrev pT_g9_3_58 := tailRank_82_39
private theorem hpT_g9_3_58 : buildWUTables 82 39 = (pB_g9_3_58, pT_g9_3_58) := rank_eq_82_39
private def pTbl_g9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_3_0, pT_g9_3_0)
  | 5 => (pB_g9_3_5, pT_g9_3_5)
  | 6 => (pB_g9_3_6, pT_g9_3_6)
  | 7 => (pB_g9_3_7, pT_g9_3_7)
  | 13 => (pB_g9_3_13, pT_g9_3_13)
  | 14 => (pB_g9_3_14, pT_g9_3_14)
  | 19 => (pB_g9_3_19, pT_g9_3_19)
  | 20 => (pB_g9_3_20, pT_g9_3_20)
  | 36 => (pB_g9_3_36, pT_g9_3_36)
  | 39 => (pB_g9_3_39, pT_g9_3_39)
  | 51 => (pB_g9_3_51, pT_g9_3_51)
  | 54 => (pB_g9_3_54, pT_g9_3_54)
  | 58 => (pB_g9_3_58, pT_g9_3_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_3_6_5 : statsWU 278 79 40 = (392780, 62129760, 20172820, 11758656500) := groupStats_278_79_40
private theorem hst_g9_3_6_36 : statsWU 299 91 44 = (549720, 94299840, 32463930, 19242257400) := groupStats_299_91_44
private theorem hst_g9_3_6_51 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) := groupStats_294_84_40
private def ivs_g9_3_6 : List AQInterval := [⟨5, 240, 4, 770817, 1536488, 9652651768, 8527499624, 0⟩, ⟨51, 260, 4, 1536489, 1974081, 969945697, 0, 0⟩, ⟨36, 272, 4, 1974082, 2329257, 227277900, 0, 0⟩, ⟨5, 250, 3, 2329258, 2833735, 31928714434, 31201471137, 0⟩, ⟨5, 246, 2, 2833736, 6000000, 0, 0, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (392780, 62129760, 20172820, 11758656500)
  | 36 => (549720, 94299840, 32463930, 19242257400)
  | 51 => (466785, 78135135, 25466740, 15640737195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_6 : checkProfileCanon false 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_6_36.symm | inr hi => subst hi; exact hst_g9_3_6_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_7_5 : statsWU 277 79 40 = (391140, 61673840, 20086720, 11631910740) := groupStats_277_79_40
private theorem hst_g9_3_7_36 : statsWU 298 91 44 = (547560, 93654000, 32333310, 19049151240) := groupStats_298_91_44
private theorem hst_g9_3_7_51 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) := groupStats_293_84_40
private def ivs_g9_3_7 : List AQInterval := [⟨5, 244, 4, 901888, 1640659, 875867457, 0, 0⟩, ⟨51, 262, 4, 1640660, 2030589, 0, 0, 0⟩, ⟨36, 273, 4, 2030590, 2356581, 0, 0, 0⟩, ⟨5, 250, 3, 2356582, 2821757, 28282119170, 27435038354, 0⟩, ⟨5, 220, 1, 2821758, 6000000, 344234959564, 343904712481, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (391140, 61673840, 20086720, 11631910740)
  | 36 => (547560, 93654000, 32333310, 19049151240)
  | 51 => (464940, 77592705, 25363830, 15481262775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_7 : checkProfileCanon false 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_7_36.symm | inr hi => subst hi; exact hst_g9_3_7_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_8_5 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_40
private theorem hst_g9_3_8_36 : statsWU 297 91 44 = (545400, 93010320, 32202690, 18857334600) := groupStats_297_91_44
private theorem hst_g9_3_8_51 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) := groupStats_292_84_40
private def ivs_g9_3_8 : List AQInterval := [⟨51, 256, 4, 1032959, 1728378, 50597020895, 48900148331, 0⟩, ⟨51, 264, 4, 1728379, 2079641, 0, 0, 0⟩, ⟨36, 274, 4, 2079642, 2382400, 0, 0, 0⟩, ⟨5, 251, 3, 2382401, 2859572, 34534654599, 33672518574, 0⟩, ⟨51, 270, 3, 2859573, 3435361, 7567476132, 6702322476, 0⟩, ⟨5, 249, 2, 3435362, 6000000, 0, 0, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (389500, 61219560, 20000620, 11506075180)
  | 36 => (545400, 93010320, 32202690, 18857334600)
  | 51 => (463095, 77052120, 25260920, 15322871370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_8 : checkProfileCanon false 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_8_36.symm | inr hi => subst hi; exact hst_g9_3_8_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_9_5 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_40
private theorem hst_g9_3_9_36 : statsWU 296 91 44 = (543240, 92368800, 32072070, 18666803160) := groupStats_296_91_44
private theorem hst_g9_3_9_51 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) := groupStats_291_84_40
private def ivs_g9_3_9 : List AQInterval := [⟨51, 259, 4, 1164030, 1874068, 26497096357, 25139808756, 0⟩, ⟨36, 269, 4, 1874069, 2192969, 10385499945, 8235955272, 0⟩, ⟨5, 246, 3, 2192970, 2537130, 49678237310, 48053403250, 0⟩, ⟨5, 254, 3, 2537131, 3039942, 18664469548, 17929964904, 0⟩, ⟨5, 242, 2, 3039943, 3832301, 185902342428, 184723114010, 0⟩, ⟨5, 251, 2, 3832302, 6000000, 0, 0, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (387860, 60766920, 19914520, 11381146540)
  | 36 => (543240, 92368800, 32072070, 18666803160)
  | 51 => (461250, 76513380, 25158010, 15165559290)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_9 : checkProfileCanon false 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_9_36.symm | inr hi => subst hi; exact hst_g9_3_9_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_10_5 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_40
private theorem hst_g9_3_10_36 : statsWU 295 91 44 = (541080, 91729440, 31941450, 18477552600) := groupStats_295_91_44
private theorem hst_g9_3_10_51 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) := groupStats_290_84_40
private def ivs_g9_3_10 : List AQInterval := [⟨51, 263, 4, 1295101, 2003873, 13448668338, 12336189992, 0⟩, ⟨36, 272, 4, 2003874, 2306842, 0, 0, 0⟩, ⟨5, 249, 3, 2306843, 2711101, 44954388733, 43817517541, 0⟩, ⟨5, 257, 3, 2711102, 3213604, 0, 0, 0⟩, ⟨5, 244, 2, 3213605, 4001143, 172158398676, 171632406131, 0⟩, ⟨5, 252, 2, 4001144, 6000000, 0, 0, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386220, 60315920, 19828420, 11257121540)
  | 36 => (541080, 91729440, 31941450, 18477552600)
  | 51 => (459405, 75976485, 25055100, 15009322845)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_10 : checkProfileCanon false 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_10_36.symm | inr hi => subst hi; exact hst_g9_3_10_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_11_5 : statsWU 273 79 40 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_40
private theorem hst_g9_3_11_36 : statsWU 294 91 44 = (538920, 91092240, 31810830, 18289578600) := groupStats_294_91_44
private theorem hst_g9_3_11_51 : statsWU 289 84 40 = (457560, 75441435, 24952190, 14854158345) := groupStats_289_84_40
private def ivs_g9_3_11 : List AQInterval := [⟨51, 267, 4, 1426172, 2101386, 2507509493, 1396336651, 0⟩, ⟨36, 274, 4, 2101387, 2363193, 0, 0, 0⟩, ⟨5, 250, 3, 2363194, 2777010, 37258846521, 35956635996, 0⟩, ⟨5, 258, 3, 2777011, 3253332, 0, 0, 0⟩, ⟨51, 278, 3, 3253333, 3784813, 40290277, 0, 0⟩, ⟨5, 253, 2, 3784814, 6000000, 0, 0, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384580, 59866560, 19742320, 11133996900)
  | 36 => (538920, 91092240, 31810830, 18289578600)
  | 51 => (457560, 75441435, 24952190, 14854158345)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_11 : checkProfileCanon false 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_11_36.symm | inr hi => subst hi; exact hst_g9_3_11_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_12_5 : statsWU 272 79 40 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_40
private theorem hst_g9_3_12_36 : statsWU 293 91 44 = (536760, 90457200, 31680210, 18102876840) := groupStats_293_91_44
private theorem hst_g9_3_12_51 : statsWU 288 84 40 = (455715, 74908230, 24849280, 14700062100) := groupStats_288_84_40
private def ivs_g9_3_12 : List AQInterval := [⟨51, 267, 4, 1557243, 2095634, 0, 0, 0⟩, ⟨36, 274, 4, 2095635, 2356120, 0, 0, 0⟩, ⟨5, 250, 3, 2356121, 2744490, 46449021399, 45172192931, 0⟩, ⟨5, 258, 3, 2744491, 3212844, 13439162066, 12358880051, 0⟩, ⟨51, 277, 3, 3212845, 3731817, 1454992840, 606892851, 0⟩, ⟨5, 224, 1, 3731818, 6000000, 307746453116, 307456380311, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382940, 59418840, 19656220, 11011769340)
  | 36 => (536760, 90457200, 31680210, 18102876840)
  | 51 => (455715, 74908230, 24849280, 14700062100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_12 : checkProfileCanon false 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_12_36.symm | inr hi => subst hi; exact hst_g9_3_12_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_13_5 : statsWU 271 79 40 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_40
private theorem hst_g9_3_13_6 : statsWU 256 68 35 = (273175, 39485425, 12089805, 6867169925) := groupStats_256_68_35
private theorem hst_g9_3_13_7 : statsWU 204 59 28 = (162864, 18942336, 6227982, 2633757264) := groupStats_204_59_28
private theorem hst_g9_3_13_19 : statsWU 254 75 35 = (321030, 46607160, 15600750, 8071654830) := groupStats_254_75_35
private theorem hst_g9_3_13_39 : statsWU 204 54 25 = (138840, 15984865, 4861220, 2216021405) := groupStats_204_54_25
private def ivs_g9_3_13 : List AQInterval := [⟨6, 235, 3, 1688314, 2452945, 5939363241, 5316592774, 0⟩, ⟨19, 240, 3, 2452946, 2904458, 12616301301, 11328495670, 0⟩, ⟨39, 193, 2, 2904459, 3459423, 1249858404, 1064759516, 0⟩, ⟨7, 201, 2, 3459424, 4157430, 0, 0, 0⟩, ⟨5, 256, 2, 4157431, 6000000, 0, 0, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 7) || ((i == 19) || ((i == 39)))))
private def pSt_g9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (381300, 58972760, 19570120, 10890435580)
  | 6 => (273175, 39485425, 12089805, 6867169925)
  | 7 => (162864, 18942336, 6227982, 2633757264)
  | 19 => (321030, 46607160, 15600750, 8071654830)
  | 39 => (138840, 15984865, 4861220, 2216021405)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_13 : checkProfileCanon false 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_19.symm | inr hi => subst hi; exact hpT_g9_3_39.symm)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_13_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_13_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_13_19.symm | inr hi => subst hi; exact hst_g9_3_13_39.symm)
    (by decide +kernel)

private theorem hst_g9_3_14_5 : statsWU 270 79 40 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_40
private theorem hst_g9_3_14_36 : statsWU 291 91 44 = (532440, 89193600, 31418970, 17733272760) := groupStats_291_91_44
private theorem hst_g9_3_14_51 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) := groupStats_286_84_40
private def ivs_g9_3_14 : List AQInterval := [⟨36, 275, 4, 1819385, 2354882, 6943856642, 5624055264, 0⟩, ⟨5, 249, 3, 2354883, 2694410, 37523868424, 36257739376, 0⟩, ⟨5, 256, 3, 2694411, 3139676, 167068298, 0, 0⟩, ⟨51, 276, 3, 3139677, 3622929, 25877860118, 23836869041, 0⟩, ⟨36, 288, 3, 3622930, 4193523, 1007862926, 12983020, 0⟩, ⟨5, 258, 2, 4193524, 6000000, 0, 0, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379660, 58528320, 19484020, 10769992340)
  | 36 => (532440, 89193600, 31418970, 17733272760)
  | 51 => (452025, 73847355, 24643460, 14395059615)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_14 : checkProfileCanon false 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_14_36.symm | inr hi => subst hi; exact hst_g9_3_14_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_15_5 : statsWU 269 79 40 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_40
private theorem hst_g9_3_15_36 : statsWU 290 91 44 = (530280, 88565040, 31288350, 17550361800) := groupStats_290_91_44
private theorem hst_g9_3_15_51 : statsWU 285 84 40 = (450180, 73319685, 24540550, 14244145995) := groupStats_285_84_40
private def ivs_g9_3_15 : List AQInterval := [⟨36, 277, 4, 1950456, 2390406, 0, 0, 0⟩, ⟨5, 250, 3, 2390407, 2735124, 40472036980, 39033081701, 0⟩, ⟨5, 257, 3, 2735125, 3178409, 2547800451, 1823714058, 0⟩, ⟨51, 276, 3, 3178410, 3653746, 7478653255, 6407469415, 0⟩, ⟨36, 289, 3, 3653747, 4220595, 10825388684, 9823877706, 0⟩, ⟨5, 228, 1, 4220596, 6000000, 322053937697, 321737203750, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378020, 58085520, 19397920, 10650436340)
  | 36 => (530280, 88565040, 31288350, 17550361800)
  | 51 => (450180, 73319685, 24540550, 14244145995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_15 : checkProfileCanon false 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_15_36.symm | inr hi => subst hi; exact hst_g9_3_15_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_16_5 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_40
private theorem hst_g9_3_16_7 : statsWU 201 59 28 = (160080, 18377184, 6119058, 2519029552) := groupStats_201_59_28
private theorem hst_g9_3_16_13 : statsWU 201 71 33 = (220779, 25959323, 10095178, 3586843481) := groupStats_201_71_33
private theorem hst_g9_3_16_14 : statsWU 258 70 33 = (289408, 42258413, 13158714, 7411783777) := groupStats_258_70_33
private def ivs_g9_3_16 : List AQInterval := [⟨14, 244, 3, 2081527, 2759158, 2826870936, 2147119935, 0⟩, ⟨5, 257, 3, 2759159, 3173759, 0, 0, 0⟩, ⟨7, 196, 2, 3173760, 3711314, 10120793653, 9849273169, 0⟩, ⟨13, 203, 2, 3711315, 4436229, 22508371034, 22090578365, 0⟩, ⟨5, 260, 2, 4436230, 6000000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14))))
private def pSt_g9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376380, 57644360, 19311820, 10531764300)
  | 7 => (160080, 18377184, 6119058, 2519029552)
  | 13 => (220779, 25959323, 10095178, 3586843481)
  | 14 => (289408, 42258413, 13158714, 7411783777)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_16 : checkProfileCanon false 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_16_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_16_13.symm | inr hi => subst hi; exact hst_g9_3_16_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_17_5 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_40
private theorem hst_g9_3_17_7 : statsWU 200 59 28 = (159152, 18190656, 6082750, 2481537424) := groupStats_200_59_28
private theorem hst_g9_3_17_13 : statsWU 200 71 33 = (219453, 25692797, 10032771, 3533271755) := groupStats_200_71_33
private theorem hst_g9_3_17_14 : statsWU 257 70 33 = (288116, 41925077, 13098721, 7325783089) := groupStats_257_70_33
private theorem hst_g9_3_17_36 : statsWU 288 91 44 = (525960, 87314400, 31027110, 17188300440) := groupStats_288_91_44
private def ivs_g9_3_17 : List AQInterval := [⟨14, 247, 3, 2212598, 2824733, 0, 0, 0⟩, ⟨5, 259, 3, 2824734, 3228513, 10505432128, 8698648752, 0⟩, ⟨7, 196, 2, 3228514, 3746052, 3359357932, 3143763844, 0⟩, ⟨13, 203, 2, 3746053, 4475708, 14514682638, 14193482894, 0⟩, ⟨36, 275, 2, 4475709, 5706899, 162171264013, 161447428199, 0⟩, ⟨5, 262, 2, 5706900, 6000000, 0, 0, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 14) || ((i == 36)))))
private def pSt_g9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374740, 57204840, 19225720, 10413972940)
  | 7 => (159152, 18190656, 6082750, 2481537424)
  | 13 => (219453, 25692797, 10032771, 3533271755)
  | 14 => (288116, 41925077, 13098721, 7325783089)
  | 36 => (525960, 87314400, 31027110, 17188300440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_17 : checkProfileCanon false 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_14.symm | inr hi => subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_17_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_17_14.symm | inr hi => subst hi; exact hst_g9_3_17_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_18_5 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_40
private theorem hst_g9_3_18_7 : statsWU 199 59 28 = (158224, 18005056, 6046442, 2444417424) := groupStats_199_59_28
private theorem hst_g9_3_18_13 : statsWU 199 71 33 = (218127, 25427597, 9970364, 3480231755) := groupStats_199_71_33
private theorem hst_g9_3_18_19 : statsWU 249 75 35 = (313650, 44747400, 15233700, 7602980550) := groupStats_249_75_35
private def ivs_g9_3_18 : List AQInterval := [⟨19, 241, 3, 2343669, 2867910, 14858001868, 14027677473, 0⟩, ⟨5, 259, 3, 2867911, 3249288, 0, 0, 0⟩, ⟨7, 196, 2, 3249289, 3729471, 3063491818, 2848207033, 0⟩, ⟨13, 202, 2, 3729472, 4394416, 12193709685, 11886806231, 0⟩, ⟨13, 214, 2, 4394417, 5231585, 4710327134, 4464054616, 0⟩, ⟨5, 263, 2, 5231586, 6000000, 0, 0, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 5) || ((i == 7) || ((i == 13) || ((i == 19))))
private def pSt_g9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (373100, 56766960, 19139620, 10297058980)
  | 7 => (158224, 18005056, 6046442, 2444417424)
  | 13 => (218127, 25427597, 9970364, 3480231755)
  | 19 => (313650, 44747400, 15233700, 7602980550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_18 : checkProfileCanon false 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => subst hi; exact hpT_g9_3_19.symm)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_18_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_18_13.symm | inr hi => subst hi; exact hst_g9_3_18_19.symm)
    (by decide +kernel)

private theorem hst_g9_3_19_0 : statsWU 172 62 29 = (144840, 14613965, 5777340, 1730220305) := groupStats_172_62_29
private theorem hst_g9_3_19_7 : statsWU 198 59 28 = (157296, 17820384, 6010134, 2407667696) := groupStats_198_59_28
private theorem hst_g9_3_19_13 : statsWU 198 71 33 = (216801, 25163723, 9907957, 3427720829) := groupStats_198_71_33
private theorem hst_g9_3_19_19 : statsWU 248 75 35 = (312174, 44379876, 15160290, 7511467074) := groupStats_248_75_35
private theorem hst_g9_3_19_51 : statsWU 281 84 40 = (442800, 71227455, 24128910, 13650989565) := groupStats_281_84_40
private def ivs_g9_3_19 : List AQInterval := [⟨19, 244, 3, 2474740, 3005910, 4943196209, 4330545695, 0⟩, ⟨51, 272, 3, 3005911, 3374595, 32102566853, 31022333797, 0⟩, ⟨7, 198, 2, 3374596, 3871614, 928872669, 713262378, 0⟩, ⟨13, 205, 2, 3871615, 4612366, 12010927388, 11668760831, 0⟩, ⟨0, 164, 1, 4612367, 6000000, 61517745232, 61419712018, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 0) || ((i == 7) || ((i == 13) || ((i == 19) || ((i == 51)))))
private def pSt_g9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144840, 14613965, 5777340, 1730220305)
  | 7 => (157296, 17820384, 6010134, 2407667696)
  | 13 => (216801, 25163723, 9907957, 3427720829)
  | 19 => (312174, 44379876, 15160290, 7511467074)
  | 51 => (442800, 71227455, 24128910, 13650989565)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_19 : checkProfileCanon false 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_19.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_19_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_19_19.symm | inr hi => subst hi; exact hst_g9_3_19_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_20_5 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_40
private theorem hst_g9_3_20_20 : statsWU 203 74 35 = (240480, 28683960, 11461290, 4009111800) := groupStats_203_74_35
private theorem hst_g9_3_20_36 : statsWU 285 91 44 = (519480, 85454640, 30635250, 16654545000) := groupStats_285_91_44
private theorem hst_g9_3_20_51 : statsWU 280 84 40 = (440955, 70709010, 24026000, 13505306520) := groupStats_280_84_40
private def ivs_g9_3_20 : List AQInterval := [⟨5, 259, 3, 2605811, 3145822, 24346955933, 23460068164, 0⟩, ⟨51, 275, 3, 3145823, 3551375, 19206335600, 18347553353, 0⟩, ⟨36, 286, 3, 3551376, 4034562, 16926493040, 15652818230, 0⟩, ⟨20, 211, 2, 4034563, 4857698, 7470364027, 7163594447, 0⟩, ⟨36, 279, 2, 4857699, 5816972, 159544958301, 158845674454, 0⟩, ⟨5, 265, 2, 5816973, 6000000, 0, 0, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55896120, 18967420, 10065850140)
  | 20 => (240480, 28683960, 11461290, 4009111800)
  | 36 => (519480, 85454640, 30635250, 16654545000)
  | 51 => (440955, 70709010, 24026000, 13505306520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_20 : checkProfileCanon false 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_20_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_20_36.symm | inr hi => subst hi; exact hst_g9_3_20_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_21_5 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_40
private theorem hst_g9_3_21_20 : statsWU 202 74 35 = (239040, 28391640, 11390580, 3949770840) := groupStats_202_74_35
private theorem hst_g9_3_21_36 : statsWU 284 91 44 = (517320, 84839040, 30504630, 16479099000) := groupStats_284_91_44
private theorem hst_g9_3_21_51 : statsWU 279 84 40 = (439110, 70192410, 23923090, 13360658520) := groupStats_279_84_40
private def ivs_g9_3_21 : List AQInterval := [⟨5, 261, 3, 2736882, 3281383, 6973159467, 6247644087, 0⟩, ⟨51, 278, 3, 3281384, 3678160, 19600994908, 18324233842, 0⟩, ⟨36, 289, 3, 3678161, 4163911, 20740733327, 18990656830, 0⟩, ⟨20, 213, 2, 4163912, 5031311, 0, 0, 0⟩, ⟨36, 281, 2, 5031312, 6000000, 134763237953, 134069386055, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (368180, 55463160, 18881320, 9951548700)
  | 20 => (239040, 28391640, 11390580, 3949770840)
  | 36 => (517320, 84839040, 30504630, 16479099000)
  | 51 => (439110, 70192410, 23923090, 13360658520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_21 : checkProfileCanon false 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_21_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_21_36.symm | inr hi => subst hi; exact hst_g9_3_21_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_22_5 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_40
private theorem hst_g9_3_22_13 : statsWU 195 71 33 = (212823, 24380057, 9720736, 3273335975) := groupStats_195_71_33
private theorem hst_g9_3_22_20 : statsWU 201 74 35 = (237600, 28100760, 11319870, 3891013080) := groupStats_201_74_35
private theorem hst_g9_3_22_36 : statsWU 283 91 44 = (515160, 84225600, 30374010, 16304882040) := groupStats_283_91_44
private theorem hst_g9_3_22_51 : statsWU 278 84 40 = (437265, 69677655, 23820180, 13217041875) := groupStats_278_84_40
private def ivs_g9_3_22 : List AQInterval := [⟨5, 264, 3, 2867953, 3376094, 502542839, 0, 0⟩, ⟨51, 279, 3, 3376095, 3762298, 0, 0, 0⟩, ⟨13, 202, 2, 3762299, 4275048, 21392601459, 21033075415, 0⟩, ⟨20, 215, 2, 4275049, 5162426, 0, 0, 0⟩, ⟨36, 281, 2, 5162427, 6000000, 108217504151, 107538840528, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366540, 55031840, 18795220, 9838111540)
  | 13 => (212823, 24380057, 9720736, 3273335975)
  | 20 => (237600, 28100760, 11319870, 3891013080)
  | 36 => (515160, 84225600, 30374010, 16304882040)
  | 51 => (437265, 69677655, 23820180, 13217041875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_22 : checkProfileCanon false 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_22_36.symm | inr hi => subst hi; exact hst_g9_3_22_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_23_5 : statsWU 261 79 40 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_40
private theorem hst_g9_3_23_13 : statsWU 194 71 33 = (211497, 24121487, 9658329, 3222914825) := groupStats_194_71_33
private theorem hst_g9_3_23_20 : statsWU 200 74 35 = (236160, 27811320, 11249160, 3832835640) := groupStats_200_74_35
private theorem hst_g9_3_23_36 : statsWU 282 91 44 = (513000, 83614320, 30243390, 16131889800) := groupStats_282_91_44
private theorem hst_g9_3_23_51 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) := groupStats_277_84_40
private def ivs_g9_3_23 : List AQInterval := [⟨51, 275, 3, 2999024, 3460418, 43452131858, 42371801956, 0⟩, ⟨36, 284, 3, 3460419, 3866956, 40388271557, 38437994514, 0⟩, ⟨13, 204, 2, 3866957, 4443968, 17711484260, 17015992075, 0⟩, ⟨20, 218, 2, 4443969, 5330933, 1998993840, 1695517662, 0⟩, ⟨5, 268, 2, 5330934, 6000000, 0, 0, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364900, 54602160, 18709120, 9725535380)
  | 13 => (211497, 24121487, 9658329, 3222914825)
  | 20 => (236160, 27811320, 11249160, 3832835640)
  | 36 => (513000, 83614320, 30243390, 16131889800)
  | 51 => (435420, 69164745, 23717270, 13074452895)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_23 : checkProfileCanon false 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_23_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_23_36.symm | inr hi => subst hi; exact hst_g9_3_23_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_24_5 : statsWU 260 79 40 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_40
private theorem hst_g9_3_24_19 : statsWU 243 75 35 = (304794, 42564396, 14793240, 7064844234) := groupStats_243_75_35
private theorem hst_g9_3_24_20 : statsWU 199 74 35 = (234720, 27523320, 11178450, 3775235640) := groupStats_199_74_35
private theorem hst_g9_3_24_36 : statsWU 281 91 44 = (510840, 83005200, 30112770, 15960117960) := groupStats_281_91_44
private theorem hst_g9_3_24_51 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) := groupStats_276_84_40
private def ivs_g9_3_24 : List AQInterval := [⟨51, 278, 3, 3130095, 3635537, 26469465985, 25433959085, 0⟩, ⟨36, 287, 3, 3635538, 4084686, 2333320782, 1340534685, 0⟩, ⟨20, 211, 2, 4084687, 4811449, 6935284841, 6630556323, 0⟩, ⟨19, 251, 2, 4811450, 5642552, 15289997131, 14820206280, 0⟩, ⟨5, 268, 2, 5642553, 6000000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 51)))))
private def pSt_g9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363260, 54174120, 18623020, 9613816940)
  | 19 => (304794, 42564396, 14793240, 7064844234)
  | 20 => (234720, 27523320, 11178450, 3775235640)
  | 36 => (510840, 83005200, 30112770, 15960117960)
  | 51 => (433575, 68653680, 23614360, 12932887890)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_24 : checkProfileCanon false 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_24_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_24_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_24_36.symm | inr hi => subst hi; exact hst_g9_3_24_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_25_5 : statsWU 259 79 40 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_40
private theorem hst_g9_3_25_20 : statsWU 198 74 35 = (233280, 27236760, 11107740, 3718210200) := groupStats_198_74_35
private theorem hst_g9_3_25_36 : statsWU 280 91 44 = (508680, 82398240, 29982150, 15789562200) := groupStats_280_91_44
private theorem hst_g9_3_25_51 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) := groupStats_275_84_40
private def ivs_g9_3_25 : List AQInterval := [⟨51, 280, 3, 3261166, 3769837, 6524850184, 5670572109, 0⟩, ⟨36, 290, 3, 3769838, 4226053, 0, 0, 0⟩, ⟨20, 214, 2, 4226054, 4995753, 10686338205, 10380595597, 0⟩, ⟨5, 264, 2, 4995754, 5530096, 49779792207, 48877256509, 0⟩, ⟨5, 268, 2, 5530097, 6000000, 0, 0, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (361620, 53747720, 18536920, 9502952940)
  | 20 => (233280, 27236760, 11107740, 3718210200)
  | 36 => (508680, 82398240, 29982150, 15789562200)
  | 51 => (431730, 68144460, 23511450, 12792343170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_25 : checkProfileCanon false 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_25_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_25_36.symm | inr hi => subst hi; exact hst_g9_3_25_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_26_5 : statsWU 258 79 40 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_40
private theorem hst_g9_3_26_20 : statsWU 197 74 35 = (231840, 26951640, 11037030, 3661756440) := groupStats_197_74_35
private theorem hst_g9_3_26_36 : statsWU 279 91 44 = (506520, 81793440, 29851530, 15620218200) := groupStats_279_91_44
private theorem hst_g9_3_26_51 : statsWU 274 84 40 = (429885, 67637085, 23408540, 12652815045) := groupStats_274_84_40
private def ivs_g9_3_26 : List AQInterval := [⟨51, 283, 3, 3392237, 3882599, 0, 0, 0⟩, ⟨36, 293, 3, 3882600, 4326754, 8271663966, 7175880040, 0⟩, ⟨20, 215, 2, 4326755, 5116518, 0, 0, 0⟩, ⟨5, 266, 2, 5116519, 5738425, 37825728735, 37123059220, 0⟩, ⟨5, 268, 2, 5738426, 6000000, 0, 0, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 51))))
private def pSt_g9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359980, 53322960, 18450820, 9392940100)
  | 20 => (231840, 26951640, 11037030, 3661756440)
  | 36 => (506520, 81793440, 29851530, 15620218200)
  | 51 => (429885, 67637085, 23408540, 12652815045)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_26 : checkProfileCanon false 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_51.symm)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_26_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_26_36.symm | inr hi => subst hi; exact hst_g9_3_26_51.symm)
    (by decide +kernel)

private theorem hst_g9_3_27_5 : statsWU 257 79 40 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_40
private theorem hst_g9_3_27_20 : statsWU 196 74 35 = (230400, 26667960, 10966320, 3605871480) := groupStats_196_74_35
private theorem hst_g9_3_27_36 : statsWU 278 91 44 = (504360, 81190800, 29720910, 15452081640) := groupStats_278_91_44
private def ivs_g9_3_27 : List AQInterval := [⟨36, 289, 3, 3523308, 4080024, 34161679404, 32915765863, 0⟩, ⟨20, 210, 2, 4080025, 4656623, 11599772912, 11222230812, 0⟩, ⟨20, 220, 2, 4656624, 5407816, 0, 0, 0⟩, ⟨5, 268, 2, 5407817, 6000000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358340, 52899840, 18364720, 9283775140)
  | 20 => (230400, 26667960, 10966320, 3605871480)
  | 36 => (504360, 81190800, 29720910, 15452081640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_27 : checkProfileCanon false 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_27_20.symm | inr hi => subst hi; exact hst_g9_3_27_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_28_5 : statsWU 256 79 40 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_40
private theorem hst_g9_3_28_20 : statsWU 195 74 35 = (228960, 26385720, 10895610, 3550552440) := groupStats_195_74_35
private theorem hst_g9_3_28_36 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) := groupStats_277_91_44
private theorem hst_g9_3_28_58 : statsWU 246 82 39 = (362560, 51768200, 19220600, 8727037000) := groupStats_246_82_39
private def ivs_g9_3_28 : List AQInterval := [⟨36, 292, 3, 3654379, 4254518, 14171382378, 13169108644, 0⟩, ⟨20, 213, 2, 4254519, 4941037, 0, 0, 0⟩, ⟨58, 257, 2, 4941038, 5530071, 56648866925, 55829438476, 0⟩, ⟨5, 268, 2, 5530072, 6000000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 58))))
private def pSt_g9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356700, 52478360, 18278620, 9175454780)
  | 20 => (228960, 26385720, 10895610, 3550552440)
  | 36 => (502200, 80590320, 29590290, 15285148200)
  | 58 => (362560, 51768200, 19220600, 8727037000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_28 : checkProfileCanon false 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_36.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_28_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_28_36.symm | inr hi => subst hi; exact hst_g9_3_28_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_29_5 : statsWU 255 79 40 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_40
private theorem hst_g9_3_29_20 : statsWU 194 74 35 = (227520, 26104920, 10824900, 3495796440) := groupStats_194_74_35
private theorem hst_g9_3_29_36 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) := groupStats_276_91_44
private def ivs_g9_3_29 : List AQInterval := [⟨36, 295, 3, 3785450, 4394828, 0, 0, 0⟩, ⟨20, 216, 2, 4394829, 5135449, 1043840369, 739455437, 0⟩, ⟨5, 266, 2, 5135450, 5698241, 40580985940, 39860200885, 0⟩, ⟨5, 269, 2, 5698242, 6000000, 0, 0, 0⟩]
private def mask_g9_3_29 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (355060, 52058520, 18192520, 9067975740)
  | 20 => (227520, 26104920, 10824900, 3495796440)
  | 36 => (500040, 79992000, 29459670, 15119413560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_29 : checkProfileCanon false 29 9 3 ivs_g9_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_29) (mask := mask_g9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_29_20.symm | inr hi => subst hi; exact hst_g9_3_29_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_30_5 : statsWU 254 79 40 = (353420, 51640320, 18106420, 8961334740) := groupStats_254_79_40
private theorem hst_g9_3_30_20 : statsWU 193 74 35 = (226080, 25825560, 10754190, 3441600600) := groupStats_193_74_35
private theorem hst_g9_3_30_36 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) := groupStats_275_91_44
private def ivs_g9_3_30 : List AQInterval := [⟨36, 298, 3, 3916521, 4452612, 0, 0, 0⟩, ⟨20, 217, 2, 4452613, 5179295, 1241031563, 939302974, 0⟩, ⟨5, 267, 2, 5179296, 5746721, 44164759048, 43248796524, 0⟩, ⟨5, 269, 2, 5746722, 6000000, 0, 0, 0⟩]
private def mask_g9_3_30 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353420, 51640320, 18106420, 8961334740)
  | 20 => (226080, 25825560, 10754190, 3441600600)
  | 36 => (497880, 79395840, 29329050, 14954873400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_30 : checkProfileCanon false 30 9 3 ivs_g9_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_30) (mask := mask_g9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_30_20.symm | inr hi => subst hi; exact hst_g9_3_30_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_31_5 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_40
private theorem hst_g9_3_31_20 : statsWU 192 74 35 = (224640, 25547640, 10683480, 3387962040) := groupStats_192_74_35
private theorem hst_g9_3_31_36 : statsWU 274 91 44 = (495720, 78801840, 29198430, 14791523400) := groupStats_274_91_44
private def ivs_g9_3_31 : List AQInterval := [⟨36, 298, 3, 4047592, 4422809, 0, 0, 0⟩, ⟨20, 216, 2, 4422810, 5106175, 0, 0, 0⟩, ⟨5, 265, 2, 5106176, 5582264, 44014341137, 43322720338, 0⟩, ⟨5, 269, 2, 5582265, 6000000, 0, 0, 0⟩]
private def mask_g9_3_31 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36)))
private def pSt_g9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351780, 51223760, 18020320, 8855528500)
  | 20 => (224640, 25547640, 10683480, 3387962040)
  | 36 => (495720, 78801840, 29198430, 14791523400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_31 : checkProfileCanon false 31 9 3 ivs_g9_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_31) (mask := mask_g9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => subst hi; exact hpT_g9_3_36.symm)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_31_20.symm | inr hi => subst hi; exact hst_g9_3_31_36.symm)
    (by decide +kernel)

private theorem hst_g9_3_32_5 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_40
private theorem hst_g9_3_32_13 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) := groupStats_185_71_33
private theorem hst_g9_3_32_20 : statsWU 191 74 35 = (223200, 25271160, 10612770, 3334877880) := groupStats_191_74_35
private def ivs_g9_3_32 : List AQInterval := [⟨13, 210, 2, 4178663, 4741334, 5517203011, 5252344802, 0⟩, ⟨20, 221, 2, 4741335, 5361927, 0, 0, 0⟩, ⟨5, 269, 2, 5361928, 5997381, 18369304651, 17811528820, 0⟩, ⟨5, 269, 2, 5997382, 6000000, 0, 0, 0⟩]
private def mask_g9_3_32 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 20)))
private def pSt_g9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350140, 50808840, 17934220, 8750553740)
  | 13 => (199563, 21854027, 9096666, 2792017865)
  | 20 => (223200, 25271160, 10612770, 3334877880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_32 : checkProfileCanon false 32 9 3 ivs_g9_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_32) (mask := mask_g9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_13.symm | inr hi => subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_32_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_32_13.symm | inr hi => subst hi; exact hst_g9_3_32_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_33_5 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_40
private theorem hst_g9_3_33_20 : statsWU 190 74 35 = (221760, 24996120, 10542060, 3282345240) := groupStats_190_74_35
private theorem hst_g9_3_33_58 : statsWU 241 82 39 = (353760, 49621000, 18741500, 8203102600) := groupStats_241_82_39
private def ivs_g9_3_33 : List AQInterval := [⟨20, 216, 2, 4309734, 5035593, 3269226730, 2970159459, 0⟩, ⟨58, 258, 2, 5035594, 5646360, 43598683248, 42945556246, 0⟩, ⟨5, 269, 2, 5646361, 6000000, 0, 0, 0⟩]
private def mask_g9_3_33 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348500, 50395560, 17848120, 8646407180)
  | 20 => (221760, 24996120, 10542060, 3282345240)
  | 58 => (353760, 49621000, 18741500, 8203102600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_33 : checkProfileCanon false 33 9 3 ivs_g9_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_33) (mask := mask_g9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_33_20.symm | inr hi => subst hi; exact hst_g9_3_33_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_34_5 : statsWU 250 79 40 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_40
private theorem hst_g9_3_34_20 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) := groupStats_189_74_35
private def ivs_g9_3_34 : List AQInterval := [⟨20, 220, 2, 4440805, 5219996, 3782104107, 3479457716, 0⟩, ⟨5, 267, 2, 5219997, 5702605, 44555401629, 43523031858, 0⟩, ⟨5, 269, 2, 5702606, 6000000, 0, 0, 0⟩]
private def mask_g9_3_34 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346860, 49983920, 17762020, 8543085540)
  | 20 => (220320, 24722520, 10471350, 3230361240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_34 : checkProfileCanon false 34 9 3 ivs_g9_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_34) (mask := mask_g9_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_34_5.symm | inr hi => subst hi; exact hst_g9_3_34_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_35_5 : statsWU 249 79 40 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_40
private theorem hst_g9_3_35_20 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) := groupStats_188_74_35
private def ivs_g9_3_35 : List AQInterval := [⟨20, 222, 2, 4571876, 5289667, 0, 0, 0⟩, ⟨5, 268, 2, 5289668, 5808388, 37130478705, 35619919293, 0⟩, ⟨5, 269, 2, 5808389, 6000000, 0, 0, 0⟩]
private def mask_g9_3_35 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345220, 49573920, 17675920, 8440585540)
  | 20 => (218880, 24450360, 10400640, 3178923000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_35 : checkProfileCanon false 35 9 3 ivs_g9_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_35) (mask := mask_g9_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_35_5.symm | inr hi => subst hi; exact hst_g9_3_35_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_36_5 : statsWU 248 79 40 = (343580, 49165560, 17589820, 8338903900) := groupStats_248_79_40
private theorem hst_g9_3_36_20 : statsWU 187 74 35 = (217440, 24179640, 10329930, 3128027640) := groupStats_187_74_35
private def ivs_g9_3_36 : List AQInterval := [⟨20, 222, 2, 4702947, 5211030, 0, 0, 0⟩, ⟨5, 266, 2, 5211031, 5611814, 41963090812, 41130409651, 0⟩, ⟨5, 269, 2, 5611815, 6000000, 0, 0, 0⟩]
private def mask_g9_3_36 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g9_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (343580, 49165560, 17589820, 8338903900)
  | 20 => (217440, 24179640, 10329930, 3128027640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_36 : checkProfileCanon false 36 9 3 ivs_g9_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_36) (mask := mask_g9_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_20.symm)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_36_5.symm | inr hi => subst hi; exact hst_g9_3_36_20.symm)
    (by decide +kernel)

private theorem hst_g9_3_37_5 : statsWU 247 79 40 = (341940, 48758840, 17503720, 8238037340) := groupStats_247_79_40
private theorem hst_g9_3_37_20 : statsWU 186 74 35 = (216000, 23910360, 10259220, 3077672280) := groupStats_186_74_35
private theorem hst_g9_3_37_58 : statsWU 237 82 39 = (346720, 47934920, 18358220, 7799277640) := groupStats_237_82_39
private def ivs_g9_3_37 : List AQInterval := [⟨20, 220, 2, 4834018, 5109668, 0, 0, 0⟩, ⟨58, 259, 2, 5109669, 5721630, 39272844613, 38569877606, 0⟩, ⟨5, 269, 2, 5721631, 6000000, 0, 0, 0⟩]
private def mask_g9_3_37 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 58)))
private def pSt_g9_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (341940, 48758840, 17503720, 8238037340)
  | 20 => (216000, 23910360, 10259220, 3077672280)
  | 58 => (346720, 47934920, 18358220, 7799277640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_37 : checkProfileCanon false 37 9 3 ivs_g9_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_37) (mask := mask_g9_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_20.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_37_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_37_20.symm | inr hi => subst hi; exact hst_g9_3_37_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_38_5 : statsWU 246 79 40 = (340300, 48353760, 17417620, 8137982580) := groupStats_246_79_40
private theorem hst_g9_3_38_54 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) := groupStats_236_82_40
private def ivs_g9_3_38 : List AQInterval := [⟨54, 256, 2, 4965089, 5461623, 53463936430, 52614620895, 0⟩, ⟨5, 270, 2, 5461624, 6000000, 18893803443, 18304039567, 0⟩]
private def mask_g9_3_38 (i : Nat) : Bool := (i == 5) || ((i == 54))
private def pSt_g9_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340300, 48353760, 17417620, 8137982580)
  | 54 => (345548, 47599237, 18310026, 7713581617)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_38 : checkProfileCanon false 38 9 3 ivs_g9_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_38) (mask := mask_g9_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_54.symm)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_38_5.symm | inr hi => subst hi; exact hst_g9_3_38_54.symm)
    (by decide +kernel)

private theorem hst_g9_3_39_5 : statsWU 245 79 40 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_40
private theorem hst_g9_3_39_58 : statsWU 235 82 39 = (343200, 47102440, 18166580, 7602395240) := groupStats_235_82_39
private def ivs_g9_3_39 : List AQInterval := [⟨58, 260, 2, 5096160, 5730868, 50834607249, 49458188917, 0⟩, ⟨5, 270, 2, 5730869, 6000000, 0, 0, 0⟩]
private def mask_g9_3_39 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338660, 47950320, 17331520, 8038736340)
  | 58 => (343200, 47102440, 18166580, 7602395240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_39 : checkProfileCanon false 39 9 3 ivs_g9_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_39) (mask := mask_g9_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_39_5.symm | inr hi => subst hi; exact hst_g9_3_39_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_40_5 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_40
private theorem hst_g9_3_40_58 : statsWU 234 82 39 = (341440, 46688840, 18070760, 7505199240) := groupStats_234_82_39
private def ivs_g9_3_40 : List AQInterval := [⟨58, 263, 2, 5227231, 5993082, 39755657738, 38674927895, 0⟩, ⟨5, 270, 2, 5993083, 6000000, 0, 0, 0⟩]
private def mask_g9_3_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g9_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337020, 47548520, 17245420, 7940295340)
  | 58 => (341440, 46688840, 18070760, 7505199240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_40 : checkProfileCanon false 40 9 3 ivs_g9_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_40) (mask := mask_g9_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_5.symm | inr hi => subst hi; exact hpT_g9_3_58.symm)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_40_5.symm | inr hi => subst hi; exact hst_g9_3_40_58.symm)
    (by decide +kernel)

private theorem hst_g9_3_41_5 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_40
private def ivs_g9_3_41 : List AQInterval := [⟨5, 268, 2, 5358302, 5698457, 41286344369, 33921917060, 0⟩, ⟨5, 270, 2, 5698458, 6000000, 0, 0, 0⟩]
private def mask_g9_3_41 (i : Nat) : Bool := (i == 5)
private def pSt_g9_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_41 : checkProfileCanon false 41 9 3 ivs_g9_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_41) (mask := mask_g9_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_5.symm)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_41_5.symm)
    (by decide +kernel)

theorem groupLo_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 9 3 ivs = true := by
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
  | 33 => exact ⟨ivs_g9_3_33, hpr_g9_3_33⟩
  | 34 => exact ⟨ivs_g9_3_34, hpr_g9_3_34⟩
  | 35 => exact ⟨ivs_g9_3_35, hpr_g9_3_35⟩
  | 36 => exact ⟨ivs_g9_3_36, hpr_g9_3_36⟩
  | 37 => exact ⟨ivs_g9_3_37, hpr_g9_3_37⟩
  | 38 => exact ⟨ivs_g9_3_38, hpr_g9_3_38⟩
  | 39 => exact ⟨ivs_g9_3_39, hpr_g9_3_39⟩
  | 40 => exact ⟨ivs_g9_3_40, hpr_g9_3_40⟩
  | 41 => exact ⟨ivs_g9_3_41, hpr_g9_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
