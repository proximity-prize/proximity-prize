import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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

private abbrev pB_g10_3_0 := baseRank_90_44
private abbrev pT_g10_3_0 := tailRank_90_44
private theorem hpT_g10_3_0 : buildWUTables 90 44 = (pB_g10_3_0, pT_g10_3_0) := rank_eq_90_44
private abbrev pB_g10_3_2 := baseRank_83_40
private abbrev pT_g10_3_2 := tailRank_83_40
private theorem hpT_g10_3_2 : buildWUTables 83 40 = (pB_g10_3_2, pT_g10_3_2) := rank_eq_83_40
private abbrev pB_g10_3_7 := baseRank_73_35
private abbrev pT_g10_3_7 := tailRank_73_35
private theorem hpT_g10_3_7 : buildWUTables 73 35 = (pB_g10_3_7, pT_g10_3_7) := rank_eq_73_35
private abbrev pB_g10_3_11 := baseRank_78_40
private abbrev pT_g10_3_11 := tailRank_78_40
private theorem hpT_g10_3_11 : buildWUTables 78 40 = (pB_g10_3_11, pT_g10_3_11) := rank_eq_78_40
private abbrev pB_g10_3_12 := baseRank_67_35
private abbrev pT_g10_3_12 := tailRank_67_35
private theorem hpT_g10_3_12 : buildWUTables 67 35 = (pB_g10_3_12, pT_g10_3_12) := rank_eq_67_35
private abbrev pB_g10_3_14 := baseRank_69_33
private abbrev pT_g10_3_14 := tailRank_69_33
private theorem hpT_g10_3_14 : buildWUTables 69 33 = (pB_g10_3_14, pT_g10_3_14) := rank_eq_69_33
private abbrev pB_g10_3_16 := baseRank_74_35
private abbrev pT_g10_3_16 := tailRank_74_35
private theorem hpT_g10_3_16 : buildWUTables 74 35 = (pB_g10_3_16, pT_g10_3_16) := rank_eq_74_35
private abbrev pB_g10_3_20 := baseRank_64_31
private abbrev pT_g10_3_20 := tailRank_64_31
private theorem hpT_g10_3_20 : buildWUTables 64 31 = (pB_g10_3_20, pT_g10_3_20) := rank_eq_64_31
private abbrev pB_g10_3_22 := baseRank_64_33
private abbrev pT_g10_3_22 := tailRank_64_33
private theorem hpT_g10_3_22 : buildWUTables 64 33 = (pB_g10_3_22, pT_g10_3_22) := rank_eq_64_33
private def pTbl_g10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_3_0, pT_g10_3_0)
  | 2 => (pB_g10_3_2, pT_g10_3_2)
  | 7 => (pB_g10_3_7, pT_g10_3_7)
  | 11 => (pB_g10_3_11, pT_g10_3_11)
  | 12 => (pB_g10_3_12, pT_g10_3_12)
  | 14 => (pB_g10_3_14, pT_g10_3_14)
  | 16 => (pB_g10_3_16, pT_g10_3_16)
  | 20 => (pB_g10_3_20, pT_g10_3_20)
  | 22 => (pB_g10_3_22, pT_g10_3_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_3_7_0 : statsWU 298 90 44 = (537210, 91758570, 31391460, 18655537980) := groupStats_298_90_44
private theorem hst_g10_3_7_2 : statsWU 293 83 40 = (455510, 75912320, 24571710, 15139596450) := groupStats_293_83_40
private theorem hst_g10_3_7_11 : statsWU 277 78 40 = (382400, 60206000, 19396260, 11350041200) := groupStats_277_78_40
private def ivs_g10_3_7 : List AQInterval := [⟨0, 258, 4, 899287, 1678695, 77733796599, 76315003532, 0⟩, ⟨11, 240, 3, 1678696, 2376732, 31652661610, 30829729915, 0⟩, ⟨2, 264, 3, 2376733, 3179574, 23923194357, 23230601186, 0⟩, ⟨2, 257, 2, 3179575, 6000000, 0, 0, 0⟩]
private def mask_g10_3_7 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537210, 91758570, 31391460, 18655537980)
  | 2 => (455510, 75912320, 24571710, 15139596450)
  | 11 => (382400, 60206000, 19396260, 11350041200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_7 : checkProfileCanon false 7 10 3 ivs_g10_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_7) (mask := mask_g10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_7_2.symm | inr hi => subst hi; exact hst_g10_3_7_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_8_0 : statsWU 297 90 44 = (535095, 91128300, 31264935, 18467717520) := groupStats_297_90_44
private theorem hst_g10_3_8_2 : statsWU 292 83 40 = (453706, 75383748, 24472244, 14984724854) := groupStats_292_83_40
private theorem hst_g10_3_8_11 : statsWU 276 78 40 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_40
private def ivs_g10_3_8 : List AQInterval := [⟨0, 262, 4, 1030358, 1835329, 47922402864, 46321212601, 0⟩, ⟨11, 243, 3, 1835330, 2557023, 17819295791, 17117583149, 0⟩, ⟨2, 268, 3, 2557024, 3359609, 23093888573, 22265793698, 0⟩, ⟨2, 259, 2, 3359610, 6000000, 0, 0, 0⟩]
private def mask_g10_3_8 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (535095, 91128300, 31264935, 18467717520)
  | 2 => (453706, 75383748, 24472244, 14984724854)
  | 11 => (380800, 59762800, 19313320, 11227274800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_8 : checkProfileCanon false 8 10 3 ivs_g10_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_8) (mask := mask_g10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_8_2.symm | inr hi => subst hi; exact hst_g10_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_9_0 : statsWU 296 90 44 = (532980, 90500145, 31138410, 18281155485) := groupStats_296_90_44
private theorem hst_g10_3_9_2 : statsWU 291 83 40 = (451902, 74856980, 24372778, 14830908598) := groupStats_291_83_40
private theorem hst_g10_3_9_11 : statsWU 275 78 40 = (379200, 59321200, 19230380, 11105393200) := groupStats_275_78_40
private def ivs_g10_3_9 : List AQInterval := [⟨0, 265, 4, 1161429, 1970684, 13761170110, 12477587808, 0⟩, ⟨11, 246, 3, 1970685, 2707606, 12390392511, 11794945732, 0⟩, ⟨2, 270, 3, 2707607, 3480384, 0, 0, 0⟩, ⟨2, 260, 2, 3480385, 6000000, 0, 0, 0⟩]
private def mask_g10_3_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532980, 90500145, 31138410, 18281155485)
  | 2 => (451902, 74856980, 24372778, 14830908598)
  | 11 => (379200, 59321200, 19230380, 11105393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_9 : checkProfileCanon false 9 10 3 ivs_g10_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_9) (mask := mask_g10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_9_2.symm | inr hi => subst hi; exact hst_g10_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_10_0 : statsWU 295 90 44 = (530865, 89874105, 31011885, 18095847645) := groupStats_295_90_44
private theorem hst_g10_3_10_2 : statsWU 290 83 40 = (450098, 74332016, 24273312, 14678144074) := groupStats_290_83_40
private theorem hst_g10_3_10_11 : statsWU 274 78 40 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_40
private def ivs_g10_3_10 : List AQInterval := [⟨0, 268, 4, 1292500, 2029726, 0, 0, 0⟩, ⟨11, 247, 3, 2029727, 2757556, 7059073676, 6461824722, 0⟩, ⟨2, 271, 3, 2757557, 3514312, 0, 0, 0⟩, ⟨2, 262, 2, 3514313, 6000000, 0, 0, 0⟩]
private def mask_g10_3_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530865, 89874105, 31011885, 18095847645)
  | 2 => (450098, 74332016, 24273312, 14678144074)
  | 11 => (377600, 58881200, 19147440, 10984393200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_10 : checkProfileCanon false 10 10 3 ivs_g10_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_10) (mask := mask_g10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_10_2.symm | inr hi => subst hi; exact hst_g10_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_11_0 : statsWU 294 90 44 = (528750, 89250180, 30885360, 17911789770) := groupStats_294_90_44
private theorem hst_g10_3_11_11 : statsWU 273 78 40 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_40
private def ivs_g10_3_11 : List AQInterval := [⟨11, 240, 3, 1423571, 2194119, 60404594706, 59104187396, 0⟩, ⟨11, 250, 3, 2194120, 2902282, 0, 0, 0⟩, ⟨0, 276, 3, 2902283, 3664164, 16942638549, 15987705023, 0⟩, ⟨0, 264, 2, 3664165, 6000000, 0, 0, 0⟩]
private def mask_g10_3_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528750, 89250180, 30885360, 17911789770)
  | 11 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_11 : checkProfileCanon false 11 10 3 ivs_g10_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_11) (mask := mask_g10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_11_0.symm | inr hi => subst hi; exact hst_g10_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_12_0 : statsWU 293 90 44 = (526635, 88628370, 30758835, 17728977630) := groupStats_293_90_44
private theorem hst_g10_3_12_2 : statsWU 288 83 40 = (446490, 73287500, 24074380, 14375755790) := groupStats_288_83_40
private theorem hst_g10_3_12_11 : statsWU 272 78 40 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_40
private def ivs_g10_3_12 : List AQInterval := [⟨11, 244, 3, 1554642, 2406372, 49538087179, 48520808112, 0⟩, ⟨2, 264, 3, 2406373, 3108369, 35405187094, 34561953076, 0⟩, ⟨0, 280, 3, 3108370, 3873306, 0, 0, 0⟩, ⟨0, 265, 2, 3873307, 6000000, 0, 0, 0⟩]
private def mask_g10_3_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (526635, 88628370, 30758835, 17728977630)
  | 2 => (446490, 73287500, 24074380, 14375755790)
  | 11 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_12 : checkProfileCanon false 12 10 3 ivs_g10_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_12) (mask := mask_g10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_12_2.symm | inr hi => subst hi; exact hst_g10_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_13_0 : statsWU 292 90 44 = (524520, 88008675, 30632310, 17547406995) := groupStats_292_90_44
private theorem hst_g10_3_13_2 : statsWU 287 83 40 = (444686, 72767948, 23974914, 14226124814) := groupStats_287_83_40
private theorem hst_g10_3_13_11 : statsWU 271 78 40 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_40
private def ivs_g10_3_13 : List AQInterval := [⟨11, 247, 3, 1685713, 2583672, 36400682686, 35573032360, 0⟩, ⟨2, 267, 3, 2583673, 3301007, 393445446, 0, 0⟩, ⟨0, 284, 3, 3301008, 4047671, 0, 0, 0⟩, ⟨0, 267, 2, 4047672, 6000000, 0, 0, 0⟩]
private def mask_g10_3_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (524520, 88008675, 30632310, 17547406995)
  | 2 => (444686, 72767948, 23974914, 14226124814)
  | 11 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_13 : checkProfileCanon false 13 10 3 ivs_g10_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_13) (mask := mask_g10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_13_2.symm | inr hi => subst hi; exact hst_g10_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_14_0 : statsWU 291 90 44 = (522405, 87391095, 30505785, 17367073635) := groupStats_291_90_44
private theorem hst_g10_3_14_2 : statsWU 286 83 40 = (442882, 72250200, 23875448, 14077531138) := groupStats_286_83_40
private theorem hst_g10_3_14_11 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_40
private def ivs_g10_3_14 : List AQInterval := [⟨11, 250, 3, 1816784, 2735938, 25900182109, 25109239406, 0⟩, ⟨2, 270, 3, 2735939, 3429409, 0, 0, 0⟩, ⟨0, 287, 3, 3429410, 4151938, 4391322761, 3545187206, 0⟩, ⟨0, 268, 2, 4151939, 6000000, 0, 0, 0⟩]
private def mask_g10_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (522405, 87391095, 30505785, 17367073635)
  | 2 => (442882, 72250200, 23875448, 14077531138)
  | 11 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_14 : checkProfileCanon false 14 10 3 ivs_g10_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_14) (mask := mask_g10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_14_2.symm | inr hi => subst hi; exact hst_g10_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_15_0 : statsWU 290 90 44 = (520290, 86775630, 30379260, 17187973320) := groupStats_290_90_44
private theorem hst_g10_3_15_2 : statsWU 285 83 40 = (441078, 71734256, 23775982, 13929971154) := groupStats_285_83_40
private theorem hst_g10_3_15_11 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_40
private def ivs_g10_3_15 : List AQInterval := [⟨11, 252, 3, 1947855, 2871033, 11577318874, 10900188887, 0⟩, ⟨2, 273, 3, 2871034, 3544426, 0, 0, 0⟩, ⟨0, 288, 3, 3544427, 4184944, 0, 0, 0⟩, ⟨0, 272, 2, 4184945, 5745385, 160519900992, 159944629351, 0⟩, ⟨0, 269, 2, 5745386, 6000000, 0, 0, 0⟩]
private def mask_g10_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520290, 86775630, 30379260, 17187973320)
  | 2 => (441078, 71734256, 23775982, 13929971154)
  | 11 => (369600, 56705200, 18732740, 10392505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_15 : checkProfileCanon false 15 10 3 ivs_g10_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_15) (mask := mask_g10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_15_2.symm | inr hi => subst hi; exact hst_g10_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_16_0 : statsWU 289 90 44 = (518175, 86162280, 30252735, 17010101820) := groupStats_289_90_44
private theorem hst_g10_3_16_11 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_40
private def ivs_g10_3_16 : List AQInterval := [⟨11, 255, 3, 2078926, 2994235, 3761739585, 3175258686, 0⟩, ⟨0, 277, 3, 2994236, 3668101, 13354103960, 12546388521, 0⟩, ⟨0, 290, 3, 3668102, 4242705, 0, 0, 0⟩, ⟨0, 273, 2, 4242706, 5579186, 213276066030, 212704574783, 0⟩, ⟨0, 271, 2, 5579187, 6000000, 0, 0, 0⟩]
private def mask_g10_3_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518175, 86162280, 30252735, 17010101820)
  | 11 => (368000, 56274800, 18649800, 10276727600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_16 : checkProfileCanon false 16 10 3 ivs_g10_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_16) (mask := mask_g10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_16_0.symm | inr hi => subst hi; exact hst_g10_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_17_0 : statsWU 288 90 44 = (516060, 85551045, 30126210, 16833454905) := groupStats_288_90_44
private theorem hst_g10_3_17_11 : statsWU 267 78 40 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_40
private def ivs_g10_3_17 : List AQInterval := [⟨11, 258, 3, 2209997, 3047590, 0, 0, 0⟩, ⟨0, 278, 3, 3047591, 3711738, 8755770409, 7943235413, 0⟩, ⟨0, 291, 3, 3711739, 4261598, 0, 0, 0⟩, ⟨11, 258, 2, 4261599, 5439924, 34276678959, 33878008445, 0⟩, ⟨11, 263, 2, 5439925, 6000000, 0, 0, 0⟩]
private def mask_g10_3_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516060, 85551045, 30126210, 16833454905)
  | 11 => (366400, 55846000, 18566860, 10161809200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_17 : checkProfileCanon false 17 10 3 ivs_g10_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_17) (mask := mask_g10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_17_0.symm | inr hi => subst hi; exact hst_g10_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_18_0 : statsWU 287 90 44 = (513945, 84941925, 29999685, 16658028345) := groupStats_287_90_44
private theorem hst_g10_3_18_2 : statsWU 282 83 40 = (435666, 70197248, 23477584, 13493457274) := groupStats_282_83_40
private theorem hst_g10_3_18_11 : statsWU 266 78 40 = (364800, 55418800, 18483920, 10047746800) := groupStats_266_78_40
private def ivs_g10_3_18 : List AQInterval := [⟨2, 269, 3, 2341068, 3199535, 57555632845, 56630135556, 0⟩, ⟨0, 282, 3, 3199536, 3858376, 26502098288, 25663387881, 0⟩, ⟨11, 250, 2, 3858377, 4516728, 74928233511, 74116738707, 0⟩, ⟨0, 276, 2, 4516729, 5818996, 177004032185, 176442271577, 0⟩, ⟨0, 273, 2, 5818997, 6000000, 0, 0, 0⟩]
private def mask_g10_3_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (513945, 84941925, 29999685, 16658028345)
  | 2 => (435666, 70197248, 23477584, 13493457274)
  | 11 => (364800, 55418800, 18483920, 10047746800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_18 : checkProfileCanon false 18 10 3 ivs_g10_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_18) (mask := mask_g10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_18_2.symm | inr hi => subst hi; exact hst_g10_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_19_0 : statsWU 286 90 44 = (511830, 84334920, 29873160, 16483817910) := groupStats_286_90_44
private theorem hst_g10_3_19_2 : statsWU 281 83 40 = (433862, 69688520, 23378118, 13349995978) := groupStats_281_83_40
private theorem hst_g10_3_19_11 : statsWU 265 78 40 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_40
private def ivs_g10_3_19 : List AQInterval := [⟨2, 272, 3, 2472139, 3350595, 39079140416, 38021704019, 0⟩, ⟨0, 284, 3, 3350596, 3981982, 0, 0, 0⟩, ⟨11, 252, 2, 3981983, 4762071, 60605266806, 59868571258, 0⟩, ⟨11, 264, 2, 4762072, 6000000, 0, 0, 0⟩]
private def mask_g10_3_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511830, 84334920, 29873160, 16483817910)
  | 2 => (433862, 69688520, 23378118, 13349995978)
  | 11 => (363200, 54993200, 18400980, 9934537200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_19 : checkProfileCanon false 19 10 3 ivs_g10_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_19) (mask := mask_g10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_19_2.symm | inr hi => subst hi; exact hst_g10_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_20_0 : statsWU 285 90 44 = (509715, 83730030, 29746635, 16310819370) := groupStats_285_90_44
private theorem hst_g10_3_20_2 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) := groupStats_280_83_40
private theorem hst_g10_3_20_11 : statsWU 264 78 40 = (361600, 54569200, 18318040, 9822177200) := groupStats_264_78_40
private def ivs_g10_3_20 : List AQInterval := [⟨2, 274, 3, 2603210, 3486094, 13040091769, 12346325641, 0⟩, ⟨0, 287, 3, 3486095, 4088067, 0, 0, 0⟩, ⟨11, 254, 2, 4088068, 4950974, 54428881977, 53808871945, 0⟩, ⟨11, 265, 2, 4950975, 6000000, 0, 0, 0⟩]
private def mask_g10_3_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509715, 83730030, 29746635, 16310819370)
  | 2 => (432058, 69181596, 23278652, 13207550334)
  | 11 => (361600, 54569200, 18318040, 9822177200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_20 : checkProfileCanon false 20 10 3 ivs_g10_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_20) (mask := mask_g10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_20_2.symm | inr hi => subst hi; exact hst_g10_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_21_0 : statsWU 284 90 44 = (507600, 83127255, 29620110, 16139028495) := groupStats_284_90_44
private theorem hst_g10_3_21_2 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) := groupStats_279_83_40
private theorem hst_g10_3_21_11 : statsWU 263 78 40 = (360000, 54146800, 18235100, 9710663600) := groupStats_263_78_40
private def ivs_g10_3_21 : List AQInterval := [⟨2, 277, 3, 2734281, 3592785, 2084378528, 1397067969, 0⟩, ⟨0, 289, 3, 3592786, 4141347, 0, 0, 0⟩, ⟨11, 255, 2, 4141348, 5009492, 55242809988, 54583484778, 0⟩, ⟨11, 265, 2, 5009493, 6000000, 0, 0, 0⟩]
private def mask_g10_3_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507600, 83127255, 29620110, 16139028495)
  | 2 => (430254, 68676476, 23179186, 13066116734)
  | 11 => (360000, 54146800, 18235100, 9710663600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_21 : checkProfileCanon false 21 10 3 ivs_g10_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_21) (mask := mask_g10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_2.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_21_2.symm | inr hi => subst hi; exact hst_g10_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_22_0 : statsWU 283 90 44 = (505485, 82526595, 29493585, 15968441055) := groupStats_283_90_44
private theorem hst_g10_3_22_11 : statsWU 262 78 40 = (358400, 53726000, 18152160, 9599993200) := groupStats_262_78_40
private def ivs_g10_3_22 : List AQInterval := [⟨0, 280, 3, 2865352, 3637281, 59286953345, 57946342449, 0⟩, ⟨0, 289, 3, 3637282, 4124520, 0, 0, 0⟩, ⟨11, 254, 2, 4124521, 4917270, 54089398509, 53446477387, 0⟩, ⟨11, 265, 2, 4917271, 6000000, 0, 0, 0⟩]
private def mask_g10_3_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505485, 82526595, 29493585, 15968441055)
  | 11 => (358400, 53726000, 18152160, 9599993200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_22 : checkProfileCanon false 22 10 3 ivs_g10_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_22) (mask := mask_g10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_22_0.symm | inr hi => subst hi; exact hst_g10_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_23_0 : statsWU 282 90 44 = (503370, 81928050, 29367060, 15799052820) := groupStats_282_90_44
private theorem hst_g10_3_23_11 : statsWU 261 78 40 = (356800, 53306800, 18069220, 9490162800) := groupStats_261_78_40
private def ivs_g10_3_23 : List AQInterval := [⟨0, 283, 3, 2996423, 3812565, 32051589849, 31027126249, 0⟩, ⟨0, 291, 3, 3812566, 4157159, 0, 0, 0⟩, ⟨11, 254, 2, 4157160, 4916850, 50524592394, 49857351711, 0⟩, ⟨11, 265, 2, 4916851, 6000000, 0, 0, 0⟩]
private def mask_g10_3_23 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503370, 81928050, 29367060, 15799052820)
  | 11 => (356800, 53306800, 18069220, 9490162800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_23 : checkProfileCanon false 23 10 3 ivs_g10_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_23) (mask := mask_g10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_23_0.symm | inr hi => subst hi; exact hst_g10_3_23_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_24_0 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) := groupStats_281_90_44
private theorem hst_g10_3_24_11 : statsWU 260 78 40 = (355200, 52889200, 17986280, 9381169200) := groupStats_260_78_40
private def ivs_g10_3_24 : List AQInterval := [⟨0, 286, 3, 3127494, 3964135, 10182596982, 9367024985, 0⟩, ⟨0, 292, 3, 3964136, 4144389, 0, 0, 0⟩, ⟨11, 254, 2, 4144390, 4830250, 61327092695, 60214919454, 0⟩, ⟨11, 265, 2, 4830251, 5975577, 4646470354, 4252006273, 0⟩, ⟨11, 266, 2, 5975578, 6000000, 0, 0, 0⟩]
private def mask_g10_3_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501255, 81331620, 29240535, 15630859560)
  | 11 => (355200, 52889200, 17986280, 9381169200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_24 : checkProfileCanon false 24 10 3 ivs_g10_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_24) (mask := mask_g10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_24_0.symm | inr hi => subst hi; exact hst_g10_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_25_0 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) := groupStats_280_90_44
private theorem hst_g10_3_25_11 : statsWU 259 78 40 = (353600, 52473200, 17903340, 9273009200) := groupStats_259_78_40
private def ivs_g10_3_25 : List AQInterval := [⟨0, 290, 3, 3258565, 4068498, 5511835636, 4704398298, 0⟩, ⟨0, 291, 3, 4068499, 4102213, 0, 0, 0⟩, ⟨11, 252, 2, 4102214, 4600732, 64967832962, 64022521427, 0⟩, ⟨11, 262, 2, 4600733, 5622346, 29237038308, 28730621942, 0⟩, ⟨11, 266, 2, 5622347, 6000000, 0, 0, 0⟩]
private def mask_g10_3_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499140, 80737305, 29114010, 15463857045)
  | 11 => (353600, 52473200, 17903340, 9273009200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_25 : checkProfileCanon false 25 10 3 ivs_g10_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_25) (mask := mask_g10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_25_0.symm | inr hi => subst hi; exact hst_g10_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_26_0 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) := groupStats_279_90_44
private theorem hst_g10_3_26_16 : statsWU 241 74 35 = (295200, 40859160, 14148270, 6724673880) := groupStats_241_74_35
private def ivs_g10_3_26 : List AQInterval := [⟨0, 291, 3, 3389636, 4061199, 0, 0, 0⟩, ⟨16, 241, 2, 4061200, 4977689, 51149010793, 50575951069, 0⟩, ⟨16, 253, 2, 4977690, 6000000, 0, 0, 0⟩]
private def mask_g10_3_26 (i : Nat) : Bool := (i == 0) || ((i == 16))
private def pSt_g10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497025, 80145105, 28987485, 15298041045)
  | 16 => (295200, 40859160, 14148270, 6724673880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_26 : checkProfileCanon false 26 10 3 ivs_g10_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_26) (mask := mask_g10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_0.symm | inr hi => subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_26_0.symm | inr hi => subst hi; exact hst_g10_3_26_16.symm)
    (by decide +kernel)

private theorem hst_g10_3_27_16 : statsWU 240 74 35 = (293760, 40512120, 14077560, 6641037240) := groupStats_240_74_35
private theorem hst_g10_3_27_22 : statsWU 232 64 33 = (218889, 28794612, 9106416, 4544627868) := groupStats_232_64_33
private def ivs_g10_3_27 : List AQInterval := [⟨22, 231, 2, 3520707, 4223528, 24016851326, 23699681371, 0⟩, ⟨16, 243, 2, 4223529, 5209948, 26605856997, 26230172461, 0⟩, ⟨16, 253, 2, 5209949, 6000000, 0, 0, 0⟩]
private def mask_g10_3_27 (i : Nat) : Bool := (i == 16) || ((i == 22))
private def pSt_g10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (293760, 40512120, 14077560, 6641037240)
  | 22 => (218889, 28794612, 9106416, 4544627868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_27 : checkProfileCanon false 27 10 3 ivs_g10_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_27) (mask := mask_g10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_16.symm | inr hi => subst hi; exact hpT_g10_3_22.symm)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_27_16.symm | inr hi => subst hi; exact hst_g10_3_27_22.symm)
    (by decide +kernel)

private theorem hst_g10_3_28_11 : statsWU 256 78 40 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_40
private theorem hst_g10_3_28_14 : statsWU 246 69 33 = (267325, 37360084, 11978268, 6255233912) := groupStats_246_69_33
private theorem hst_g10_3_28_20 : statsWU 227 64 31 = (213248, 27516880, 8862432, 4252662064) := groupStats_227_64_31
private def ivs_g10_3_28 : List AQInterval := [⟨20, 230, 2, 3651778, 4362950, 20231488962, 19720532717, 0⟩, ⟨14, 250, 2, 4362951, 5254285, 5403596314, 5039781615, 0⟩, ⟨11, 266, 2, 5254286, 6000000, 0, 0, 0⟩]
private def mask_g10_3_28 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 20)))
private def pSt_g10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348800, 51234800, 17654520, 8953498800)
  | 14 => (267325, 37360084, 11978268, 6255233912)
  | 20 => (213248, 27516880, 8862432, 4252662064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_28 : checkProfileCanon false 28 10 3 ivs_g10_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_28) (mask := mask_g10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_14.symm | inr hi => subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_28_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_28_14.symm | inr hi => subst hi; exact hst_g10_3_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_29_11 : statsWU 255 78 40 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_40
private theorem hst_g10_3_29_20 : statsWU 226 64 31 = (212160, 27269904, 8816208, 4196598512) := groupStats_226_64_31
private def ivs_g10_3_29 : List AQInterval := [⟨20, 231, 2, 3782849, 4493230, 6943393684, 6602610660, 0⟩, ⟨11, 259, 2, 4493231, 5289387, 38095568103, 37515119201, 0⟩, ⟨11, 267, 2, 5289388, 6000000, 0, 0, 0⟩]
private def mask_g10_3_29 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (347200, 50825200, 17571580, 8848641200)
  | 20 => (212160, 27269904, 8816208, 4196598512)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_29 : checkProfileCanon false 29 10 3 ivs_g10_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_29) (mask := mask_g10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_11.symm | inr hi => subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_29_11.symm | inr hi => subst hi; exact hst_g10_3_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_30_11 : statsWU 254 78 40 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_40
private theorem hst_g10_3_30_20 : statsWU 225 64 31 = (211072, 27024016, 8769984, 4141027824) := groupStats_225_64_31
private def ivs_g10_3_30 : List AQInterval := [⟨20, 233, 2, 3913920, 4598855, 1853238604, 1603519313, 0⟩, ⟨11, 260, 2, 4598856, 5419934, 25338346534, 24837700906, 0⟩, ⟨11, 267, 2, 5419935, 6000000, 0, 0, 0⟩]
private def mask_g10_3_30 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345600, 50417200, 17488640, 8744601200)
  | 20 => (211072, 27024016, 8769984, 4141027824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_30 : checkProfileCanon false 30 10 3 ivs_g10_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_30) (mask := mask_g10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_11.symm | inr hi => subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_30_11.symm | inr hi => subst hi; exact hst_g10_3_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_31_11 : statsWU 253 78 40 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_40
private theorem hst_g10_3_31_12 : statsWU 238 67 35 = (244545, 33079025, 10646335, 5359284595) := groupStats_238_67_35
private def ivs_g10_3_31 : List AQInterval := [⟨12, 243, 2, 4044991, 4657163, 16643937372, 15989179113, 0⟩, ⟨11, 261, 2, 4657164, 5472875, 26163863135, 25642442231, 0⟩, ⟨11, 267, 2, 5472876, 6000000, 0, 0, 0⟩]
private def mask_g10_3_31 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (344000, 50010800, 17405700, 8641375600)
  | 12 => (244545, 33079025, 10646335, 5359284595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_31 : checkProfileCanon false 31 10 3 ivs_g10_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_31) (mask := mask_g10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_11.symm | inr hi => subst hi; exact hpT_g10_3_12.symm)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_31_11.symm | inr hi => subst hi; exact hst_g10_3_31_12.symm)
    (by decide +kernel)

private theorem hst_g10_3_32_7 : statsWU 191 73 35 = (218322, 24669450, 10251798, 3252930408) := groupStats_191_73_35
private theorem hst_g10_3_32_11 : statsWU 252 78 40 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_40
private def ivs_g10_3_32 : List AQInterval := [⟨7, 216, 2, 4176062, 4843367, 0, 0, 0⟩, ⟨11, 264, 2, 4843368, 5721545, 17424062629, 16960333550, 0⟩, ⟨11, 267, 2, 5721546, 6000000, 0, 0, 0⟩]
private def mask_g10_3_32 (i : Nat) : Bool := (i == 7) || ((i == 11))
private def pSt_g10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218322, 24669450, 10251798, 3252930408)
  | 11 => (342400, 49606000, 17322760, 8538961200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_32 : checkProfileCanon false 32 10 3 ivs_g10_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_32) (mask := mask_g10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_7.symm | inr hi => subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_32_7.symm | inr hi => subst hi; exact hst_g10_3_32_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_33_16 : statsWU 234 74 35 = (285120, 38460120, 13653300, 6153662040) := groupStats_234_74_35
private def ivs_g10_3_33 : List AQInterval := [⟨16, 246, 2, 4307133, 5101110, 55165744428, 54487091221, 0⟩, ⟨16, 256, 2, 5101111, 6000000, 0, 0, 0⟩]
private def mask_g10_3_33 (i : Nat) : Bool := (i == 16)
private def pSt_g10_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (285120, 38460120, 13653300, 6153662040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_33 : checkProfileCanon false 33 10 3 ivs_g10_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_33) (mask := mask_g10_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_3_34_16 : statsWU 233 74 35 = (283680, 38123160, 13582590, 6074813400) := groupStats_233_74_35
private def ivs_g10_3_34 : List AQInterval := [⟨16, 249, 2, 4438204, 5333161, 43516638157, 42997660948, 0⟩, ⟨16, 256, 2, 5333162, 6000000, 0, 0, 0⟩]
private def mask_g10_3_34 (i : Nat) : Bool := (i == 16)
private def pSt_g10_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (283680, 38123160, 13582590, 6074813400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_34 : checkProfileCanon false 34 10 3 ivs_g10_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_34) (mask := mask_g10_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_16.symm)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_3_35_11 : statsWU 249 78 40 = (337600, 48401200, 17073940, 8236553200) := groupStats_249_78_40
private def ivs_g10_3_35 : List AQInterval := [⟨11, 259, 2, 4569275, 5072064, 48164056588, 46771023354, 0⟩, ⟨11, 267, 2, 5072065, 5949247, 4755722061, 4353188231, 0⟩, ⟨11, 268, 2, 5949248, 6000000, 0, 0, 0⟩]
private def mask_g10_3_35 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337600, 48401200, 17073940, 8236553200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_35 : checkProfileCanon false 35 10 3 ivs_g10_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_35) (mask := mask_g10_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_35_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_36_11 : statsWU 248 78 40 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_40
private def ivs_g10_3_36 : List AQInterval := [⟨11, 262, 2, 4700346, 5397219, 33074421051, 32165918360, 0⟩, ⟨11, 268, 2, 5397220, 6000000, 0, 0, 0⟩]
private def mask_g10_3_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336000, 48002800, 16991000, 8137351600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_36 : checkProfileCanon false 36 10 3 ivs_g10_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_36) (mask := mask_g10_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_37_11 : statsWU 247 78 40 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_40
private def ivs_g10_3_37 : List AQInterval := [⟨11, 265, 2, 4831417, 5633573, 25978557807, 25322710081, 0⟩, ⟨11, 268, 2, 5633574, 6000000, 0, 0, 0⟩]
private def mask_g10_3_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_37 : checkProfileCanon false 37 10 3 ivs_g10_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_37) (mask := mask_g10_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_38_11 : statsWU 246 78 40 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_40
private def ivs_g10_3_38 : List AQInterval := [⟨11, 267, 2, 4962488, 5826807, 14798658102, 14294135856, 0⟩, ⟨11, 269, 2, 5826808, 6000000, 0, 0, 0⟩]
private def mask_g10_3_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_38 : checkProfileCanon false 38 10 3 ivs_g10_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_38) (mask := mask_g10_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_11.symm)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_3_39_2 : statsWU 261 83 40 = (397782, 59892800, 21388798, 10689258338) := groupStats_261_83_40
private def ivs_g10_3_39 : List AQInterval := [⟨2, 274, 2, 5093559, 5413691, 96921090559, 95418233271, 0⟩, ⟨2, 278, 2, 5413692, 6000000, 4543657914, 4091397288, 0⟩]
private def mask_g10_3_39 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (397782, 59892800, 21388798, 10689258338)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_39 : checkProfileCanon false 39 10 3 ivs_g10_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_39) (mask := mask_g10_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_39_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_40_2 : statsWU 260 83 40 = (395978, 59421956, 21289332, 10566368054) := groupStats_260_83_40
private def ivs_g10_3_40 : List AQInterval := [⟨2, 279, 2, 5224630, 5890544, 82493576160, 81474402809, 0⟩, ⟨2, 278, 2, 5890545, 6000000, 0, 0, 0⟩]
private def mask_g10_3_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395978, 59421956, 21289332, 10566368054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_40 : checkProfileCanon false 40 10 3 ivs_g10_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_40) (mask := mask_g10_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_3_41_2 : statsWU 259 83 40 = (394174, 58952916, 21189866, 10444417654) := groupStats_259_83_40
private def ivs_g10_3_41 : List AQInterval := [⟨2, 279, 2, 5355701, 6000000, 36861476841, 36327434306, 0⟩]
private def mask_g10_3_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394174, 58952916, 21189866, 10444417654)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_41 : checkProfileCanon false 41 10 3 ivs_g10_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_41) (mask := mask_g10_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_2.symm)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_41_2.symm)
    (by decide +kernel)

theorem groupLo_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g10_3_7, hpr_g10_3_7⟩
  | 8 => exact ⟨ivs_g10_3_8, hpr_g10_3_8⟩
  | 9 => exact ⟨ivs_g10_3_9, hpr_g10_3_9⟩
  | 10 => exact ⟨ivs_g10_3_10, hpr_g10_3_10⟩
  | 11 => exact ⟨ivs_g10_3_11, hpr_g10_3_11⟩
  | 12 => exact ⟨ivs_g10_3_12, hpr_g10_3_12⟩
  | 13 => exact ⟨ivs_g10_3_13, hpr_g10_3_13⟩
  | 14 => exact ⟨ivs_g10_3_14, hpr_g10_3_14⟩
  | 15 => exact ⟨ivs_g10_3_15, hpr_g10_3_15⟩
  | 16 => exact ⟨ivs_g10_3_16, hpr_g10_3_16⟩
  | 17 => exact ⟨ivs_g10_3_17, hpr_g10_3_17⟩
  | 18 => exact ⟨ivs_g10_3_18, hpr_g10_3_18⟩
  | 19 => exact ⟨ivs_g10_3_19, hpr_g10_3_19⟩
  | 20 => exact ⟨ivs_g10_3_20, hpr_g10_3_20⟩
  | 21 => exact ⟨ivs_g10_3_21, hpr_g10_3_21⟩
  | 22 => exact ⟨ivs_g10_3_22, hpr_g10_3_22⟩
  | 23 => exact ⟨ivs_g10_3_23, hpr_g10_3_23⟩
  | 24 => exact ⟨ivs_g10_3_24, hpr_g10_3_24⟩
  | 25 => exact ⟨ivs_g10_3_25, hpr_g10_3_25⟩
  | 26 => exact ⟨ivs_g10_3_26, hpr_g10_3_26⟩
  | 27 => exact ⟨ivs_g10_3_27, hpr_g10_3_27⟩
  | 28 => exact ⟨ivs_g10_3_28, hpr_g10_3_28⟩
  | 29 => exact ⟨ivs_g10_3_29, hpr_g10_3_29⟩
  | 30 => exact ⟨ivs_g10_3_30, hpr_g10_3_30⟩
  | 31 => exact ⟨ivs_g10_3_31, hpr_g10_3_31⟩
  | 32 => exact ⟨ivs_g10_3_32, hpr_g10_3_32⟩
  | 33 => exact ⟨ivs_g10_3_33, hpr_g10_3_33⟩
  | 34 => exact ⟨ivs_g10_3_34, hpr_g10_3_34⟩
  | 35 => exact ⟨ivs_g10_3_35, hpr_g10_3_35⟩
  | 36 => exact ⟨ivs_g10_3_36, hpr_g10_3_36⟩
  | 37 => exact ⟨ivs_g10_3_37, hpr_g10_3_37⟩
  | 38 => exact ⟨ivs_g10_3_38, hpr_g10_3_38⟩
  | 39 => exact ⟨ivs_g10_3_39, hpr_g10_3_39⟩
  | 40 => exact ⟨ivs_g10_3_40, hpr_g10_3_40⟩
  | 41 => exact ⟨ivs_g10_3_41, hpr_g10_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
