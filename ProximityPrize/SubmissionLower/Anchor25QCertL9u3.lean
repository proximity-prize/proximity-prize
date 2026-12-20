import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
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

private abbrev pB_g9_3_0 := baseRank_91_44
private abbrev pT_g9_3_0 := tailRank_91_44
private theorem hpT_g9_3_0 : buildWUTables 91 44 = (pB_g9_3_0, pT_g9_3_0) := rank_eq_91_44
private abbrev pB_g9_3_2 := baseRank_84_40
private abbrev pT_g9_3_2 := tailRank_84_40
private theorem hpT_g9_3_2 : buildWUTables 84 40 = (pB_g9_3_2, pT_g9_3_2) := rank_eq_84_40
private abbrev pB_g9_3_7 := baseRank_74_35
private abbrev pT_g9_3_7 := tailRank_74_35
private theorem hpT_g9_3_7 : buildWUTables 74 35 = (pB_g9_3_7, pT_g9_3_7) := rank_eq_74_35
private abbrev pB_g9_3_8 := baseRank_71_33
private abbrev pT_g9_3_8 := tailRank_71_33
private theorem hpT_g9_3_8 : buildWUTables 71 33 = (pB_g9_3_8, pT_g9_3_8) := rank_eq_71_33
private abbrev pB_g9_3_11 := baseRank_79_40
private abbrev pT_g9_3_11 := tailRank_79_40
private theorem hpT_g9_3_11 : buildWUTables 79 40 = (pB_g9_3_11, pT_g9_3_11) := rank_eq_79_40
private abbrev pB_g9_3_14 := baseRank_70_33
private abbrev pT_g9_3_14 := tailRank_70_33
private theorem hpT_g9_3_14 : buildWUTables 70 33 = (pB_g9_3_14, pT_g9_3_14) := rank_eq_70_33
private abbrev pB_g9_3_16 := baseRank_75_35
private abbrev pT_g9_3_16 := tailRank_75_35
private theorem hpT_g9_3_16 : buildWUTables 75 35 = (pB_g9_3_16, pT_g9_3_16) := rank_eq_75_35
private abbrev pB_g9_3_21 := baseRank_82_39
private abbrev pT_g9_3_21 := tailRank_82_39
private theorem hpT_g9_3_21 : buildWUTables 82 39 = (pB_g9_3_21, pT_g9_3_21) := rank_eq_82_39
private def pTbl_g9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g9_3_0, pT_g9_3_0)
  | 2 => (pB_g9_3_2, pT_g9_3_2)
  | 7 => (pB_g9_3_7, pT_g9_3_7)
  | 8 => (pB_g9_3_8, pT_g9_3_8)
  | 11 => (pB_g9_3_11, pT_g9_3_11)
  | 14 => (pB_g9_3_14, pT_g9_3_14)
  | 16 => (pB_g9_3_16, pT_g9_3_16)
  | 21 => (pB_g9_3_21, pT_g9_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g9_3_6_2 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) := groupStats_294_84_40
private def ivs_g9_3_6 : List AQInterval := [⟨2, 249, 4, 770817, 1507069, 122675667243, 120114251304, 0⟩, ⟨2, 260, 4, 1507070, 2080999, 4452346363, 3502176877, 0⟩, ⟨2, 255, 3, 2081000, 2599874, 162426935625, 161407399657, 0⟩, ⟨2, 228, 1, 2599875, 6000000, 563246696165, 562940080727, 0⟩]
private def mask_g9_3_6 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (466785, 78135135, 25466740, 15640737195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_6 : checkProfileCanon false 6 9 3 ivs_g9_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_6) (mask := mask_g9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_6_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_7_2 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) := groupStats_293_84_40
private def ivs_g9_3_7 : List AQInterval := [⟨2, 253, 4, 901888, 1699640, 88466374689, 87244173983, 0⟩, ⟨2, 264, 4, 1699641, 2198676, 0, 0, 0⟩, ⟨2, 257, 3, 2198677, 2723317, 140054476976, 139106042798, 0⟩, ⟨2, 230, 1, 2723318, 6000000, 645852848947, 645529448618, 0⟩]
private def mask_g9_3_7 (i : Nat) : Bool := (i == 2)
private def pSt_g9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464940, 77592705, 25363830, 15481262775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_7 : checkProfileCanon false 7 9 3 ivs_g9_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_7) (mask := mask_g9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_2.symm)
    (by intro i hi; unfold mask_g9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_7_2.symm)
    (by decide +kernel)

private theorem hst_g9_3_8_0 : statsWU 297 91 44 = (545400, 93010320, 32202690, 18857334600) := groupStats_297_91_44
private theorem hst_g9_3_8_2 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) := groupStats_292_84_40
private theorem hst_g9_3_8_11 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) := groupStats_276_79_40
private def ivs_g9_3_8 : List AQInterval := [⟨2, 257, 4, 1032959, 1864972, 61933651342, 60552620826, 0⟩, ⟨0, 269, 4, 1864973, 2342044, 0, 0, 0⟩, ⟨11, 251, 3, 2342045, 3073210, 26902619764, 26211081241, 0⟩, ⟨11, 247, 2, 3073211, 6000000, 0, 0, 0⟩]
private def mask_g9_3_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545400, 93010320, 32202690, 18857334600)
  | 2 => (463095, 77052120, 25260920, 15322871370)
  | 11 => (389500, 61219560, 20000620, 11506075180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_8 : checkProfileCanon false 8 9 3 ivs_g9_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_8) (mask := mask_g9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_8_2.symm | inr hi => subst hi; exact hst_g9_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_9_2 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) := groupStats_291_84_40
private theorem hst_g9_3_9_11 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) := groupStats_275_79_40
private def ivs_g9_3_9 : List AQInterval := [⟨2, 260, 4, 1164030, 2006965, 30270444995, 29206406817, 0⟩, ⟨11, 243, 3, 2006966, 2534165, 58324373120, 56811474250, 0⟩, ⟨11, 254, 3, 2534166, 3284310, 0, 0, 0⟩, ⟨11, 248, 2, 3284311, 6000000, 0, 0, 0⟩]
private def mask_g9_3_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461250, 76513380, 25158010, 15165559290)
  | 11 => (387860, 60766920, 19914520, 11381146540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_9 : checkProfileCanon false 9 9 3 ivs_g9_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_9) (mask := mask_g9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_9_2.symm | inr hi => subst hi; exact hst_g9_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_10_2 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) := groupStats_290_84_40
private theorem hst_g9_3_10_11 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) := groupStats_274_79_40
private def ivs_g9_3_10 : List AQInterval := [⟨2, 263, 4, 1295101, 2130617, 3577478961, 2668132351, 0⟩, ⟨11, 246, 3, 2130618, 2700899, 53886716003, 52788771136, 0⟩, ⟨11, 258, 3, 2700900, 3454525, 4140633055, 3546330340, 0⟩, ⟨11, 250, 2, 3454526, 6000000, 0, 0, 0⟩]
private def mask_g9_3_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459405, 75976485, 25055100, 15009322845)
  | 11 => (386220, 60315920, 19828420, 11257121540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_10 : checkProfileCanon false 10 9 3 ivs_g9_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_10) (mask := mask_g9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_10_2.symm | inr hi => subst hi; exact hst_g9_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_11_2 : statsWU 289 84 40 = (457560, 75441435, 24952190, 14854158345) := groupStats_289_84_40
private theorem hst_g9_3_11_11 : statsWU 273 79 40 = (384580, 59866560, 19742320, 11133996900) := groupStats_273_79_40
private def ivs_g9_3_11 : List AQInterval := [⟨2, 268, 4, 1426172, 2221664, 759734708, 0, 0⟩, ⟨11, 247, 3, 2221665, 2807234, 32374113599, 31552237206, 0⟩, ⟨2, 270, 3, 2807235, 3532401, 48585356347, 47798095300, 0⟩, ⟨2, 259, 2, 3532402, 6000000, 0, 0, 0⟩]
private def mask_g9_3_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457560, 75441435, 24952190, 14854158345)
  | 11 => (384580, 59866560, 19742320, 11133996900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_11 : checkProfileCanon false 11 9 3 ivs_g9_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_11) (mask := mask_g9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_11_2.symm | inr hi => subst hi; exact hst_g9_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_12_0 : statsWU 293 91 44 = (536760, 90457200, 31680210, 18102876840) := groupStats_293_91_44
private theorem hst_g9_3_12_11 : statsWU 272 79 40 = (382940, 59418840, 19656220, 11011769340) := groupStats_272_79_40
private def ivs_g9_3_12 : List AQInterval := [⟨0, 270, 4, 1557243, 2197442, 77516279027, 75913563333, 0⟩, ⟨11, 247, 3, 2197443, 2737053, 50070476509, 48708041510, 0⟩, ⟨11, 258, 3, 2737054, 3441666, 0, 0, 0⟩, ⟨11, 248, 2, 3441667, 4700901, 120161068872, 119737525824, 0⟩, ⟨11, 252, 2, 4700902, 6000000, 0, 0, 0⟩]
private def mask_g9_3_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536760, 90457200, 31680210, 18102876840)
  | 11 => (382940, 59418840, 19656220, 11011769340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_12 : checkProfileCanon false 12 9 3 ivs_g9_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_12) (mask := mask_g9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_12_0.symm | inr hi => subst hi; exact hst_g9_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_13_0 : statsWU 292 91 44 = (534600, 89824320, 31549590, 17917443000) := groupStats_292_91_44
private theorem hst_g9_3_13_2 : statsWU 287 84 40 = (453870, 74376870, 24746370, 14547030420) := groupStats_287_84_40
private theorem hst_g9_3_13_11 : statsWU 271 79 40 = (381300, 58972760, 19570120, 10890435580) := groupStats_271_79_40
private def ivs_g9_3_13 : List AQInterval := [⟨0, 274, 4, 1688314, 2361853, 45102366476, 43807558772, 0⟩, ⟨11, 250, 3, 2361854, 2963321, 25727519137, 25032127763, 0⟩, ⟨2, 273, 3, 2963322, 3685502, 33861814922, 33006694440, 0⟩, ⟨0, 266, 2, 3685503, 5204211, 320897636264, 320298221791, 0⟩, ⟨0, 263, 2, 5204212, 6000000, 0, 0, 0⟩]
private def mask_g9_3_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534600, 89824320, 31549590, 17917443000)
  | 2 => (453870, 74376870, 24746370, 14547030420)
  | 11 => (381300, 58972760, 19570120, 10890435580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_13 : checkProfileCanon false 13 9 3 ivs_g9_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_13) (mask := mask_g9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_13_2.symm | inr hi => subst hi; exact hst_g9_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_14_0 : statsWU 291 91 44 = (532440, 89193600, 31418970, 17733272760) := groupStats_291_91_44
private theorem hst_g9_3_14_2 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) := groupStats_286_84_40
private theorem hst_g9_3_14_11 : statsWU 270 79 40 = (379660, 58528320, 19484020, 10769992340) := groupStats_270_79_40
private def ivs_g9_3_14 : List AQInterval := [⟨0, 277, 4, 1819385, 2504296, 8573528253, 7498695204, 0⟩, ⟨11, 253, 3, 2504297, 3136794, 15153313483, 14559962291, 0⟩, ⟨2, 276, 3, 3136795, 3874950, 0, 0, 0⟩, ⟨0, 268, 2, 3874951, 5489353, 264942002939, 264348135335, 0⟩, ⟨0, 264, 2, 5489354, 6000000, 0, 0, 0⟩]
private def mask_g9_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532440, 89193600, 31418970, 17733272760)
  | 2 => (452025, 73847355, 24643460, 14395059615)
  | 11 => (379660, 58528320, 19484020, 10769992340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_14 : checkProfileCanon false 14 9 3 ivs_g9_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_14) (mask := mask_g9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_14_2.symm | inr hi => subst hi; exact hst_g9_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_15_0 : statsWU 290 91 44 = (530280, 88565040, 31288350, 17550361800) := groupStats_290_91_44
private theorem hst_g9_3_15_2 : statsWU 285 84 40 = (450180, 73319685, 24540550, 14244145995) := groupStats_285_84_40
private theorem hst_g9_3_15_11 : statsWU 269 79 40 = (378020, 58085520, 19397920, 10650436340) := groupStats_269_79_40
private def ivs_g9_3_15 : List AQInterval := [⟨0, 279, 4, 1950456, 2526255, 0, 0, 0⟩, ⟨11, 254, 3, 2526256, 3138891, 24161253290, 23329419315, 0⟩, ⟨2, 276, 3, 3138892, 3857279, 5495776872, 4646442463, 0⟩, ⟨11, 252, 2, 3857280, 4987308, 94885739020, 94473652891, 0⟩, ⟨11, 256, 2, 4987309, 6000000, 0, 0, 0⟩]
private def mask_g9_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530280, 88565040, 31288350, 17550361800)
  | 2 => (450180, 73319685, 24540550, 14244145995)
  | 11 => (378020, 58085520, 19397920, 10650436340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_15 : checkProfileCanon false 15 9 3 ivs_g9_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_15) (mask := mask_g9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_15_2.symm | inr hi => subst hi; exact hst_g9_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_16_0 : statsWU 289 91 44 = (528120, 87938640, 31157730, 17368705800) := groupStats_289_91_44
private theorem hst_g9_3_16_2 : statsWU 284 84 40 = (448335, 72793860, 24437640, 14094285870) := groupStats_284_84_40
private theorem hst_g9_3_16_11 : statsWU 268 79 40 = (376380, 57644360, 19311820, 10531764300) := groupStats_268_79_40
private def ivs_g9_3_16 : List AQInterval := [⟨0, 278, 4, 2081527, 2479173, 0, 0, 0⟩, ⟨11, 253, 3, 2479174, 3075448, 24424305600, 23659165571, 0⟩, ⟨2, 275, 3, 3075449, 3750773, 33879033484, 32884986841, 0⟩, ⟨0, 292, 3, 3750774, 4545107, 13768934002, 12929728102, 0⟩, ⟨0, 267, 2, 4545108, 6000000, 0, 0, 0⟩]
private def mask_g9_3_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528120, 87938640, 31157730, 17368705800)
  | 2 => (448335, 72793860, 24437640, 14094285870)
  | 11 => (376380, 57644360, 19311820, 10531764300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_16 : checkProfileCanon false 16 9 3 ivs_g9_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_16) (mask := mask_g9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_16_2.symm | inr hi => subst hi; exact hst_g9_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_17_0 : statsWU 288 91 44 = (525960, 87314400, 31027110, 17188300440) := groupStats_288_91_44
private theorem hst_g9_3_17_11 : statsWU 267 79 40 = (374740, 57204840, 19225720, 10413972940) := groupStats_267_79_40
private def ivs_g9_3_17 : List AQInterval := [⟨11, 250, 3, 2212598, 2793815, 50999008313, 49526480598, 0⟩, ⟨11, 259, 3, 2793816, 3415186, 2813683771, 2214439056, 0⟩, ⟨0, 284, 3, 3415187, 4149886, 19987066142, 19046260301, 0⟩, ⟨11, 256, 2, 4149887, 5258848, 85084261526, 84601985791, 0⟩, ⟨11, 259, 2, 5258849, 6000000, 0, 0, 0⟩]
private def mask_g9_3_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525960, 87314400, 31027110, 17188300440)
  | 11 => (374740, 57204840, 19225720, 10413972940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_17 : checkProfileCanon false 17 9 3 ivs_g9_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_17) (mask := mask_g9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_17_0.symm | inr hi => subst hi; exact hst_g9_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_18_0 : statsWU 287 91 44 = (523800, 86692320, 30896490, 17009141400) := groupStats_287_91_44
private theorem hst_g9_3_18_2 : statsWU 282 84 40 = (444645, 71747745, 24231820, 13797711345) := groupStats_282_84_40
private theorem hst_g9_3_18_11 : statsWU 266 79 40 = (373100, 56766960, 19139620, 10297058980) := groupStats_266_79_40
private def ivs_g9_3_18 : List AQInterval := [⟨11, 254, 3, 2343669, 3028399, 37514391149, 36493259864, 0⟩, ⟨2, 273, 3, 3028400, 3646098, 22758895910, 22063562905, 0⟩, ⟨0, 289, 3, 3646099, 4412271, 181947753, 0, 0⟩, ⟨0, 274, 2, 4412272, 5737726, 248253171765, 247680283091, 0⟩, ⟨0, 270, 2, 5737727, 6000000, 0, 0, 0⟩]
private def mask_g9_3_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (523800, 86692320, 30896490, 17009141400)
  | 2 => (444645, 71747745, 24231820, 13797711345)
  | 11 => (373100, 56766960, 19139620, 10297058980)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_18 : checkProfileCanon false 18 9 3 ivs_g9_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_18) (mask := mask_g9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_18_2.symm | inr hi => subst hi; exact hst_g9_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_19_0 : statsWU 286 91 44 = (521640, 86072400, 30765870, 16831224360) := groupStats_286_91_44
private theorem hst_g9_3_19_2 : statsWU 281 84 40 = (442800, 71227455, 24128910, 13650989565) := groupStats_281_84_40
private theorem hst_g9_3_19_11 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) := groupStats_265_79_40
private def ivs_g9_3_19 : List AQInterval := [⟨11, 257, 3, 2474740, 3199859, 24904172558, 23990588365, 0⟩, ⟨2, 277, 3, 3199860, 3834356, 18981630241, 18078299096, 0⟩, ⟨0, 293, 3, 3834357, 4583101, 0, 0, 0⟩, ⟨0, 277, 2, 4583102, 5950178, 242276253069, 241566970703, 0⟩, ⟨0, 271, 2, 5950179, 6000000, 0, 0, 0⟩]
private def mask_g9_3_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521640, 86072400, 30765870, 16831224360)
  | 2 => (442800, 71227455, 24128910, 13650989565)
  | 11 => (371460, 56330720, 19053520, 10181019140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_19 : checkProfileCanon false 19 9 3 ivs_g9_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_19) (mask := mask_g9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_19_2.symm | inr hi => subst hi; exact hst_g9_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_20_0 : statsWU 285 91 44 = (519480, 85454640, 30635250, 16654545000) := groupStats_285_91_44
private theorem hst_g9_3_20_11 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) := groupStats_264_79_40
private def ivs_g9_3_20 : List AQInterval := [⟨11, 260, 3, 2605811, 3348705, 14838091017, 14113888226, 0⟩, ⟨0, 282, 3, 3348706, 3983891, 41309666198, 40289989573, 0⟩, ⟨0, 295, 3, 3983892, 4656382, 0, 0, 0⟩, ⟨0, 277, 2, 4656383, 5899773, 236886968436, 236228174493, 0⟩, ⟨0, 272, 2, 5899774, 6000000, 0, 0, 0⟩]
private def mask_g9_3_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519480, 85454640, 30635250, 16654545000)
  | 11 => (369820, 55896120, 18967420, 10065850140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_20 : checkProfileCanon false 20 9 3 ivs_g9_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_20) (mask := mask_g9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_20_0.symm | inr hi => subst hi; exact hst_g9_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_21_0 : statsWU 284 91 44 = (517320, 84839040, 30504630, 16479099000) := groupStats_284_91_44
private theorem hst_g9_3_21_11 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) := groupStats_263_79_40
private def ivs_g9_3_21 : List AQInterval := [⟨11, 263, 3, 2736882, 3480973, 6135517363, 5543791962, 0⟩, ⟨0, 285, 3, 3480974, 4145058, 28434215140, 27453710692, 0⟩, ⟨0, 298, 3, 4145059, 4753551, 0, 0, 0⟩, ⟨0, 277, 2, 4753552, 5924602, 207846481244, 207216655632, 0⟩, ⟨0, 274, 2, 5924603, 6000000, 0, 0, 0⟩]
private def mask_g9_3_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517320, 84839040, 30504630, 16479099000)
  | 11 => (368180, 55463160, 18881320, 9951548700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_21 : checkProfileCanon false 21 9 3 ivs_g9_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_21) (mask := mask_g9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_21_0.symm | inr hi => subst hi; exact hst_g9_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_22_0 : statsWU 283 91 44 = (515160, 84225600, 30374010, 16304882040) := groupStats_283_91_44
private theorem hst_g9_3_22_11 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) := groupStats_262_79_40
private def ivs_g9_3_22 : List AQInterval := [⟨11, 266, 3, 2867953, 3564329, 317314406, 0, 0⟩, ⟨0, 287, 3, 3564330, 4230789, 28134442510, 27067801981, 0⟩, ⟨0, 299, 3, 4230790, 4773485, 0, 0, 0⟩, ⟨11, 263, 2, 4773486, 5884994, 38405667780, 37901093750, 0⟩, ⟨11, 263, 2, 5884995, 6000000, 0, 0, 0⟩]
private def mask_g9_3_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (515160, 84225600, 30374010, 16304882040)
  | 11 => (366540, 55031840, 18795220, 9838111540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_22 : checkProfileCanon false 22 9 3 ivs_g9_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_22) (mask := mask_g9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_22_0.symm | inr hi => subst hi; exact hst_g9_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_23_0 : statsWU 282 91 44 = (513000, 83614320, 30243390, 16131889800) := groupStats_282_91_44
private theorem hst_g9_3_23_2 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) := groupStats_277_84_40
private theorem hst_g9_3_23_11 : statsWU 261 79 40 = (364900, 54602160, 18709120, 9725535380) := groupStats_261_79_40
private def ivs_g9_3_23 : List AQInterval := [⟨2, 277, 3, 2999024, 3693411, 53089647025, 52034601059, 0⟩, ⟨0, 289, 3, 3693412, 4358087, 0, 0, 0⟩, ⟨0, 301, 3, 4358088, 4817061, 0, 0, 0⟩, ⟨11, 264, 2, 4817062, 5902787, 44902832714, 44326083449, 0⟩, ⟨11, 263, 2, 5902788, 6000000, 0, 0, 0⟩]
private def mask_g9_3_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513000, 83614320, 30243390, 16131889800)
  | 2 => (435420, 69164745, 23717270, 13074452895)
  | 11 => (364900, 54602160, 18709120, 9725535380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_23 : checkProfileCanon false 23 9 3 ivs_g9_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_23) (mask := mask_g9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_23_2.symm | inr hi => subst hi; exact hst_g9_3_23_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_24_0 : statsWU 281 91 44 = (510840, 83005200, 30112770, 15960117960) := groupStats_281_91_44
private theorem hst_g9_3_24_2 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) := groupStats_276_84_40
private theorem hst_g9_3_24_11 : statsWU 260 79 40 = (363260, 54174120, 18623020, 9613816940) := groupStats_260_79_40
private def ivs_g9_3_24 : List AQInterval := [⟨2, 280, 3, 3130095, 3853247, 32863032718, 32016218050, 0⟩, ⟨0, 293, 3, 3853248, 4521825, 2578319183, 1690229461, 0⟩, ⟨11, 258, 2, 4521826, 5308466, 64354807048, 63679169431, 0⟩, ⟨11, 263, 2, 5308467, 6000000, 0, 0, 0⟩]
private def mask_g9_3_24 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510840, 83005200, 30112770, 15960117960)
  | 2 => (433575, 68653680, 23614360, 12932887890)
  | 11 => (363260, 54174120, 18623020, 9613816940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_24 : checkProfileCanon false 24 9 3 ivs_g9_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_24) (mask := mask_g9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_24_2.symm | inr hi => subst hi; exact hst_g9_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_25_0 : statsWU 280 91 44 = (508680, 82398240, 29982150, 15789562200) := groupStats_280_91_44
private theorem hst_g9_3_25_2 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) := groupStats_275_84_40
private theorem hst_g9_3_25_11 : statsWU 259 79 40 = (361620, 53747720, 18536920, 9502952940) := groupStats_259_79_40
private def ivs_g9_3_25 : List AQInterval := [⟨2, 283, 3, 3261166, 3997939, 15429451099, 14730874266, 0⟩, ⟨0, 295, 3, 3997940, 4594245, 0, 0, 0⟩, ⟨11, 259, 2, 4594246, 5411133, 58096923820, 57249392184, 0⟩, ⟨11, 264, 2, 5411134, 6000000, 0, 0, 0⟩]
private def mask_g9_3_25 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508680, 82398240, 29982150, 15789562200)
  | 2 => (431730, 68144460, 23511450, 12792343170)
  | 11 => (361620, 53747720, 18536920, 9502952940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_25 : checkProfileCanon false 25 9 3 ivs_g9_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_25) (mask := mask_g9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g9_3_2.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g9_3_25_2.symm | inr hi => subst hi; exact hst_g9_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_26_0 : statsWU 279 91 44 = (506520, 81793440, 29851530, 15620218200) := groupStats_279_91_44
private theorem hst_g9_3_26_11 : statsWU 258 79 40 = (359980, 53322960, 18450820, 9392940100) := groupStats_258_79_40
private def ivs_g9_3_26 : List AQInterval := [⟨0, 287, 3, 3392237, 4119644, 56164531286, 54849674167, 0⟩, ⟨0, 297, 3, 4119645, 4651409, 0, 0, 0⟩, ⟨11, 260, 2, 4651410, 5484655, 56761761248, 55767816651, 0⟩, ⟨11, 264, 2, 5484656, 6000000, 0, 0, 0⟩]
private def mask_g9_3_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506520, 81793440, 29851530, 15620218200)
  | 11 => (359980, 53322960, 18450820, 9392940100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_26 : checkProfileCanon false 26 9 3 ivs_g9_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_26) (mask := mask_g9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_26_0.symm | inr hi => subst hi; exact hst_g9_3_26_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_27_0 : statsWU 278 91 44 = (504360, 81190800, 29720910, 15452081640) := groupStats_278_91_44
private theorem hst_g9_3_27_11 : statsWU 257 79 40 = (358340, 52899840, 18364720, 9283775140) := groupStats_257_79_40
private def ivs_g9_3_27 : List AQInterval := [⟨0, 291, 3, 3523308, 4304439, 41152117542, 40133243861, 0⟩, ⟨0, 300, 3, 4304440, 4715717, 0, 0, 0⟩, ⟨11, 261, 2, 4715718, 5559898, 54491523320, 53799769878, 0⟩, ⟨11, 264, 2, 5559899, 6000000, 0, 0, 0⟩]
private def mask_g9_3_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504360, 81190800, 29720910, 15452081640)
  | 11 => (358340, 52899840, 18364720, 9283775140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_27 : checkProfileCanon false 27 9 3 ivs_g9_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_27) (mask := mask_g9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_27_0.symm | inr hi => subst hi; exact hst_g9_3_27_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_28_0 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) := groupStats_277_91_44
private theorem hst_g9_3_28_11 : statsWU 256 79 40 = (356700, 52478360, 18278620, 9175454780) := groupStats_256_79_40
private def ivs_g9_3_28 : List AQInterval := [⟨0, 294, 3, 3654379, 4466601, 16710994027, 15891881994, 0⟩, ⟨0, 301, 3, 4466602, 4705434, 0, 0, 0⟩, ⟨11, 260, 2, 4705435, 5479031, 51268649069, 50591549968, 0⟩, ⟨11, 264, 2, 5479032, 6000000, 0, 0, 0⟩]
private def mask_g9_3_28 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502200, 80590320, 29590290, 15285148200)
  | 11 => (356700, 52478360, 18278620, 9175454780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_28 : checkProfileCanon false 28 9 3 ivs_g9_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_28) (mask := mask_g9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_28_0.symm | inr hi => subst hi; exact hst_g9_3_28_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_29_0 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) := groupStats_276_91_44
private theorem hst_g9_3_29_11 : statsWU 255 79 40 = (355060, 52058520, 18192520, 9067975740) := groupStats_255_79_40
private def ivs_g9_3_29 : List AQInterval := [⟨0, 297, 3, 3785450, 4598223, 0, 0, 0⟩, ⟨11, 257, 2, 4598224, 5017410, 74957402337, 72674150094, 0⟩, ⟨11, 265, 2, 5017411, 6000000, 23432663813, 22997978957, 0⟩]
private def mask_g9_3_29 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500040, 79992000, 29459670, 15119413560)
  | 11 => (355060, 52058520, 18192520, 9067975740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_29 : checkProfileCanon false 29 9 3 ivs_g9_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_29) (mask := mask_g9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_29_0.symm | inr hi => subst hi; exact hst_g9_3_29_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_30_0 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) := groupStats_275_91_44
private theorem hst_g9_3_30_14 : statsWU 244 70 33 = (271320, 37709281, 12318812, 6267383149) := groupStats_244_70_33
private def ivs_g9_3_30 : List AQInterval := [⟨0, 300, 3, 3916521, 4625473, 0, 0, 0⟩, ⟨14, 251, 2, 4625474, 5408718, 24039337821, 23692903354, 0⟩, ⟨14, 258, 2, 5408719, 6000000, 0, 0, 0⟩]
private def mask_g9_3_30 (i : Nat) : Bool := (i == 0) || ((i == 14))
private def pSt_g9_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497880, 79395840, 29329050, 14954873400)
  | 14 => (271320, 37709281, 12318812, 6267383149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_30 : checkProfileCanon false 30 9 3 ivs_g9_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_30) (mask := mask_g9_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_0.symm | inr hi => subst hi; exact hpT_g9_3_14.symm)
    (by intro i hi; unfold mask_g9_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_30_0.symm | inr hi => subst hi; exact hst_g9_3_30_14.symm)
    (by decide +kernel)

private theorem hst_g9_3_31_8 : statsWU 186 71 33 = (200889, 22100663, 9159073, 2837892161) := groupStats_186_71_33
private theorem hst_g9_3_31_11 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) := groupStats_253_79_40
private def ivs_g9_3_31 : List AQInterval := [⟨8, 209, 2, 4047592, 4966828, 10109563445, 9879329529, 0⟩, ⟨11, 264, 2, 4966829, 5846684, 34155830750, 33650797343, 0⟩, ⟨11, 265, 2, 5846685, 6000000, 0, 0, 0⟩]
private def mask_g9_3_31 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (200889, 22100663, 9159073, 2837892161)
  | 11 => (351780, 51223760, 18020320, 8855528500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_31 : checkProfileCanon false 31 9 3 ivs_g9_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_31) (mask := mask_g9_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_8.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_31_8.symm | inr hi => subst hi; exact hst_g9_3_31_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_32_8 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) := groupStats_185_71_33
private theorem hst_g9_3_32_11 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) := groupStats_252_79_40
private def ivs_g9_3_32 : List AQInterval := [⟨8, 212, 2, 4178663, 5169624, 987215718, 768434467, 0⟩, ⟨11, 265, 2, 5169625, 6000000, 2517413808, 2131307739, 0⟩]
private def mask_g9_3_32 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199563, 21854027, 9096666, 2792017865)
  | 11 => (350140, 50808840, 17934220, 8750553740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_32 : checkProfileCanon false 32 9 3 ivs_g9_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_32) (mask := mask_g9_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_8.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_32_8.symm | inr hi => subst hi; exact hst_g9_3_32_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_33_8 : statsWU 184 71 33 = (198237, 21608717, 9034259, 2746635515) := groupStats_184_71_33
private theorem hst_g9_3_33_11 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) := groupStats_251_79_40
private def ivs_g9_3_33 : List AQInterval := [⟨8, 215, 2, 4309734, 5238122, 321526603, 100742234, 0⟩, ⟨11, 265, 2, 5238123, 6000000, 0, 0, 0⟩]
private def mask_g9_3_33 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g9_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198237, 21608717, 9034259, 2746635515)
  | 11 => (348500, 50395560, 17848120, 8646407180)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_33 : checkProfileCanon false 33 9 3 ivs_g9_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_33) (mask := mask_g9_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_8.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_33_8.symm | inr hi => subst hi; exact hst_g9_3_33_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_34_7 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) := groupStats_189_74_35
private theorem hst_g9_3_34_11 : statsWU 250 79 40 = (346860, 49983920, 17762020, 8543085540) := groupStats_250_79_40
private def ivs_g9_3_34 : List AQInterval := [⟨7, 221, 2, 4440805, 5555804, 0, 0, 0⟩, ⟨11, 265, 2, 5555805, 6000000, 0, 0, 0⟩]
private def mask_g9_3_34 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (220320, 24722520, 10471350, 3230361240)
  | 11 => (346860, 49983920, 17762020, 8543085540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_34 : checkProfileCanon false 34 9 3 ivs_g9_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_34) (mask := mask_g9_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_34_7.symm | inr hi => subst hi; exact hst_g9_3_34_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_35_7 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) := groupStats_188_74_35
private theorem hst_g9_3_35_11 : statsWU 249 79 40 = (345220, 49573920, 17675920, 8440585540) := groupStats_249_79_40
private def ivs_g9_3_35 : List AQInterval := [⟨7, 224, 2, 4571876, 5583414, 806939407, 602091854, 0⟩, ⟨11, 266, 2, 5583415, 6000000, 0, 0, 0⟩]
private def mask_g9_3_35 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g9_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218880, 24450360, 10400640, 3178923000)
  | 11 => (345220, 49573920, 17675920, 8440585540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_35 : checkProfileCanon false 35 9 3 ivs_g9_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_35) (mask := mask_g9_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g9_3_7.symm | inr hi => subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g9_3_35_7.symm | inr hi => subst hi; exact hst_g9_3_35_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_36_16 : statsWU 231 75 35 = (287082, 38357796, 13912320, 6065565666) := groupStats_231_75_35
private def ivs_g9_3_36 : List AQInterval := [⟨16, 248, 2, 4702947, 5396286, 60014412446, 59245193659, 0⟩, ⟨16, 253, 2, 5396287, 6000000, 0, 0, 0⟩]
private def mask_g9_3_36 (i : Nat) : Bool := (i == 16)
private def pSt_g9_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (287082, 38357796, 13912320, 6065565666)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_36 : checkProfileCanon false 36 9 3 ivs_g9_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_36) (mask := mask_g9_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_16.symm)
    (by intro i hi; unfold mask_g9_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_36_16.symm)
    (by decide +kernel)

private theorem hst_g9_3_37_16 : statsWU 230 75 35 = (285606, 38016840, 13838910, 5986804830) := groupStats_230_75_35
private def ivs_g9_3_37 : List AQInterval := [⟨16, 251, 2, 4834018, 5685947, 42281996318, 41727006847, 0⟩, ⟨16, 253, 2, 5685948, 6000000, 0, 0, 0⟩]
private def mask_g9_3_37 (i : Nat) : Bool := (i == 16)
private def pSt_g9_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285606, 38016840, 13838910, 5986804830)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_37 : checkProfileCanon false 37 9 3 ivs_g9_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_37) (mask := mask_g9_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_16.symm)
    (by intro i hi; unfold mask_g9_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_37_16.symm)
    (by decide +kernel)

private theorem hst_g9_3_38_21 : statsWU 236 82 39 = (344960, 47517800, 18262400, 7700420200) := groupStats_236_82_39
private def ivs_g9_3_38 : List AQInterval := [⟨21, 259, 2, 4965089, 5745089, 52639524037, 51931500731, 0⟩, ⟨21, 260, 2, 5745090, 6000000, 0, 0, 0⟩]
private def mask_g9_3_38 (i : Nat) : Bool := (i == 21)
private def pSt_g9_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (344960, 47517800, 18262400, 7700420200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_38 : checkProfileCanon false 38 9 3 ivs_g9_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_38) (mask := mask_g9_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_21.symm)
    (by intro i hi; unfold mask_g9_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_38_21.symm)
    (by decide +kernel)

private theorem hst_g9_3_39_11 : statsWU 245 79 40 = (338660, 47950320, 17331520, 8038736340) := groupStats_245_79_40
private def ivs_g9_3_39 : List AQInterval := [⟨11, 264, 2, 5096160, 5630512, 41511991538, 40414296848, 0⟩, ⟨11, 266, 2, 5630513, 6000000, 0, 0, 0⟩]
private def mask_g9_3_39 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338660, 47950320, 17331520, 8038736340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_39 : checkProfileCanon false 39 9 3 ivs_g9_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_39) (mask := mask_g9_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_39_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_40_11 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) := groupStats_244_79_40
private def ivs_g9_3_40 : List AQInterval := [⟨11, 267, 2, 5227231, 5942080, 28288257583, 27421092242, 0⟩, ⟨11, 267, 2, 5942081, 6000000, 0, 0, 0⟩]
private def mask_g9_3_40 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337020, 47548520, 17245420, 7940295340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_40 : checkProfileCanon false 40 9 3 ivs_g9_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_40) (mask := mask_g9_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_40_11.symm)
    (by decide +kernel)

private theorem hst_g9_3_41_11 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) := groupStats_243_79_40
private def ivs_g9_3_41 : List AQInterval := [⟨11, 267, 2, 5358302, 6000000, 8112346025, 7662111218, 0⟩]
private def mask_g9_3_41 (i : Nat) : Bool := (i == 11)
private def pSt_g9_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335380, 47148360, 17159320, 7842656300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g9_3_41 : checkProfileCanon false 41 9 3 ivs_g9_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g9_3) (ySt := yStLit) (pSt := pSt_g9_3_41) (mask := mask_g9_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g9_3_11.symm)
    (by intro i hi; unfold mask_g9_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g9_3_41_11.symm)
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
