import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g10_3_4 := baseRank_64_33
private abbrev pT_g10_3_4 := tailRank_64_33
private theorem hpT_g10_3_4 : buildWUTables 64 33 = (pB_g10_3_4, pT_g10_3_4) := rank_eq_64_33
private abbrev pB_g10_3_5 := baseRank_78_40
private abbrev pT_g10_3_5 := tailRank_78_40
private theorem hpT_g10_3_5 : buildWUTables 78 40 = (pB_g10_3_5, pT_g10_3_5) := rank_eq_78_40
private abbrev pB_g10_3_17 := baseRank_59_28
private abbrev pT_g10_3_17 := tailRank_59_28
private theorem hpT_g10_3_17 : buildWUTables 59 28 = (pB_g10_3_17, pT_g10_3_17) := rank_eq_59_28
private abbrev pB_g10_3_19 := baseRank_74_35
private abbrev pT_g10_3_19 := tailRank_74_35
private theorem hpT_g10_3_19 : buildWUTables 74 35 = (pB_g10_3_19, pT_g10_3_19) := rank_eq_74_35
private abbrev pB_g10_3_20 := baseRank_73_35
private abbrev pT_g10_3_20 := tailRank_73_35
private theorem hpT_g10_3_20 : buildWUTables 73 35 = (pB_g10_3_20, pT_g10_3_20) := rank_eq_73_35
private abbrev pB_g10_3_36 := baseRank_90_44
private abbrev pT_g10_3_36 := tailRank_90_44
private theorem hpT_g10_3_36 : buildWUTables 90 44 = (pB_g10_3_36, pT_g10_3_36) := rank_eq_90_44
private abbrev pB_g10_3_38 := baseRank_102_51
private abbrev pT_g10_3_38 := tailRank_102_51
private theorem hpT_g10_3_38 : buildWUTables 102 51 = (pB_g10_3_38, pT_g10_3_38) := rank_eq_102_51
private abbrev pB_g10_3_40 := baseRank_64_31
private abbrev pT_g10_3_40 := tailRank_64_31
private theorem hpT_g10_3_40 : buildWUTables 64 31 = (pB_g10_3_40, pT_g10_3_40) := rank_eq_64_31
private abbrev pB_g10_3_51 := baseRank_83_40
private abbrev pT_g10_3_51 := tailRank_83_40
private theorem hpT_g10_3_51 : buildWUTables 83 40 = (pB_g10_3_51, pT_g10_3_51) := rank_eq_83_40
private abbrev pB_g10_3_53 := baseRank_108_54
private abbrev pT_g10_3_53 := tailRank_108_54
private theorem hpT_g10_3_53 : buildWUTables 108 54 = (pB_g10_3_53, pT_g10_3_53) := rank_eq_108_54
private abbrev pB_g10_3_57 := baseRank_80_41
private abbrev pT_g10_3_57 := tailRank_80_41
private theorem hpT_g10_3_57 : buildWUTables 80 41 = (pB_g10_3_57, pT_g10_3_57) := rank_eq_80_41
private abbrev pB_g10_3_58 := baseRank_81_39
private abbrev pT_g10_3_58 := tailRank_81_39
private theorem hpT_g10_3_58 : buildWUTables 81 39 = (pB_g10_3_58, pT_g10_3_58) := rank_eq_81_39
private abbrev pB_g10_3_59 := baseRank_102_51
private abbrev pT_g10_3_59 := tailRank_102_51
private theorem hpT_g10_3_59 : buildWUTables 102 51 = (pB_g10_3_59, pT_g10_3_59) := rank_eq_102_51
private abbrev pB_g10_3_60 := baseRank_81_40
private abbrev pT_g10_3_60 := tailRank_81_40
private theorem hpT_g10_3_60 : buildWUTables 81 40 = (pB_g10_3_60, pT_g10_3_60) := rank_eq_81_40
private abbrev pB_g10_3_61 := baseRank_112_52
private abbrev pT_g10_3_61 := tailRank_112_52
private theorem hpT_g10_3_61 : buildWUTables 112 52 = (pB_g10_3_61, pT_g10_3_61) := rank_eq_112_52
private def pTbl_g10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 4 => (pB_g10_3_4, pT_g10_3_4)
  | 5 => (pB_g10_3_5, pT_g10_3_5)
  | 17 => (pB_g10_3_17, pT_g10_3_17)
  | 19 => (pB_g10_3_19, pT_g10_3_19)
  | 20 => (pB_g10_3_20, pT_g10_3_20)
  | 36 => (pB_g10_3_36, pT_g10_3_36)
  | 38 => (pB_g10_3_38, pT_g10_3_38)
  | 40 => (pB_g10_3_40, pT_g10_3_40)
  | 51 => (pB_g10_3_51, pT_g10_3_51)
  | 53 => (pB_g10_3_53, pT_g10_3_53)
  | 57 => (pB_g10_3_57, pT_g10_3_57)
  | 58 => (pB_g10_3_58, pT_g10_3_58)
  | 59 => (pB_g10_3_59, pT_g10_3_59)
  | 60 => (pB_g10_3_60, pT_g10_3_60)
  | 61 => (pB_g10_3_61, pT_g10_3_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_3_7_5 : statsWU 277 78 40 = (382400, 60206000, 19396260, 11350041200) := groupStats_277_78_40
private theorem hst_g10_3_7_51 : statsWU 293 83 40 = (455510, 75912320, 24571710, 15139596450) := groupStats_293_83_40
private def ivs_g10_3_7 : List AQInterval := [⟨51, 256, 4, 899287, 1585425, 0, 0, 0⟩, ⟨5, 238, 3, 1585426, 2045887, 59580937159, 58259315325, 0⟩, ⟨5, 247, 3, 2045888, 2611939, 9116679144, 8388377593, 0⟩, ⟨51, 268, 3, 2611940, 3199949, 5051552407, 4006432642, 0⟩, ⟨5, 253, 2, 3199950, 6000000, 0, 0, 0⟩]
private def mask_g10_3_7 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (382400, 60206000, 19396260, 11350041200)
  | 51 => (455510, 75912320, 24571710, 15139596450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_7 : checkProfileCanon false 7 10 3 ivs_g10_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_7) (mask := mask_g10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_7_5.symm | inr hi => subst hi; exact hst_g10_3_7_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_8_5 : statsWU 276 78 40 = (380800, 59762800, 19313320, 11227274800) := groupStats_276_78_40
private theorem hst_g10_3_8_36 : statsWU 297 90 44 = (535095, 91128300, 31264935, 18467717520) := groupStats_297_90_44
private theorem hst_g10_3_8_51 : statsWU 292 83 40 = (453706, 75383748, 24472244, 14984724854) := groupStats_292_83_40
private def ivs_g10_3_8 : List AQInterval := [⟨36, 260, 4, 1030358, 1694654, 34194802969, 32221053773, 0⟩, ⟨5, 240, 3, 1694655, 2188354, 42499424169, 41475863548, 0⟩, ⟨5, 250, 3, 2188355, 2723394, 12372420280, 11344750673, 0⟩, ⟨51, 270, 3, 2723395, 3294194, 0, 0, 0⟩, ⟨5, 217, 1, 3294195, 6000000, 0, 0, 0⟩]
private def mask_g10_3_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (380800, 59762800, 19313320, 11227274800)
  | 36 => (535095, 91128300, 31264935, 18467717520)
  | 51 => (453706, 75383748, 24472244, 14984724854)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_8 : checkProfileCanon false 8 10 3 ivs_g10_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_8) (mask := mask_g10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_8_36.symm | inr hi => subst hi; exact hst_g10_3_8_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_9_5 : statsWU 275 78 40 = (379200, 59321200, 19230380, 11105393200) := groupStats_275_78_40
private theorem hst_g10_3_9_36 : statsWU 296 90 44 = (532980, 90500145, 31138410, 18281155485) := groupStats_296_90_44
private theorem hst_g10_3_9_51 : statsWU 291 83 40 = (451902, 74856980, 24372778, 14830908598) := groupStats_291_83_40
private def ivs_g10_3_9 : List AQInterval := [⟨36, 263, 4, 1161429, 1829925, 9074745641, 7492390428, 0⟩, ⟨5, 243, 3, 1829926, 2350774, 34437065633, 33115923280, 0⟩, ⟨51, 263, 3, 2350775, 2877711, 40094664285, 38612860672, 0⟩, ⟨51, 273, 3, 2877712, 3413503, 0, 0, 0⟩, ⟨5, 221, 1, 3413504, 6000000, 0, 0, 0⟩]
private def mask_g10_3_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (379200, 59321200, 19230380, 11105393200)
  | 36 => (532980, 90500145, 31138410, 18281155485)
  | 51 => (451902, 74856980, 24372778, 14830908598)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_9 : checkProfileCanon false 9 10 3 ivs_g10_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_9) (mask := mask_g10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_9_36.symm | inr hi => subst hi; exact hst_g10_3_9_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_10_5 : statsWU 274 78 40 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_40
private theorem hst_g10_3_10_36 : statsWU 295 90 44 = (530865, 89874105, 31011885, 18095847645) := groupStats_295_90_44
private theorem hst_g10_3_10_51 : statsWU 290 83 40 = (450098, 74332016, 24273312, 14678144074) := groupStats_290_83_40
private def ivs_g10_3_10 : List AQInterval := [⟨36, 267, 4, 1292500, 1906718, 0, 0, 0⟩, ⟨5, 244, 3, 1906719, 2430118, 19107860443, 18209085787, 0⟩, ⟨51, 264, 3, 2430119, 2956415, 22367870118, 21322892594, 0⟩, ⟨36, 277, 3, 2956416, 3478656, 33812589261, 32600046853, 0⟩, ⟨5, 226, 1, 3478657, 6000000, 324678638693, 324348341974, 0⟩]
private def mask_g10_3_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (377600, 58881200, 19147440, 10984393200)
  | 36 => (530865, 89874105, 31011885, 18095847645)
  | 51 => (450098, 74332016, 24273312, 14678144074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_10 : checkProfileCanon false 10 10 3 ivs_g10_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_10) (mask := mask_g10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_10_36.symm | inr hi => subst hi; exact hst_g10_3_10_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_11_5 : statsWU 273 78 40 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_40
private theorem hst_g10_3_11_36 : statsWU 294 90 44 = (528750, 89250180, 30885360, 17911789770) := groupStats_294_90_44
private theorem hst_g10_3_11_51 : statsWU 289 83 40 = (448294, 73808856, 24173846, 14526427674) := groupStats_289_83_40
private def ivs_g10_3_11 : List AQInterval := [⟨5, 238, 3, 1423571, 1949533, 76010902115, 74418727577, 0⟩, ⟨5, 245, 3, 1949534, 2485018, 14787026797, 13908403682, 0⟩, ⟨51, 265, 3, 2485019, 3012493, 16816613562, 15965630888, 0⟩, ⟨36, 278, 3, 3012494, 3531467, 27849480597, 26573086851, 0⟩, ⟨5, 249, 2, 3531468, 4379736, 104785795999, 104274302123, 0⟩, ⟨5, 259, 2, 4379737, 6000000, 0, 0, 0⟩]
private def mask_g10_3_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376000, 58442800, 19064500, 10864271600)
  | 36 => (528750, 89250180, 30885360, 17911789770)
  | 51 => (448294, 73808856, 24173846, 14526427674)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_11 : checkProfileCanon false 11 10 3 ivs_g10_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_11) (mask := mask_g10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_11_36.symm | inr hi => subst hi; exact hst_g10_3_11_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_12_5 : statsWU 272 78 40 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_40
private theorem hst_g10_3_12_36 : statsWU 293 90 44 = (526635, 88628370, 30758835, 17728977630) := groupStats_293_90_44
private theorem hst_g10_3_12_51 : statsWU 288 83 40 = (446490, 73287500, 24074380, 14375755790) := groupStats_288_83_40
private def ivs_g10_3_12 : List AQInterval := [⟨5, 243, 3, 1554642, 2207111, 64608974474, 63361135476, 0⟩, ⟨5, 250, 3, 2207112, 2737777, 172269738, 0, 0⟩, ⟨51, 270, 3, 2737778, 3273752, 0, 0, 0⟩, ⟨36, 283, 3, 3273753, 3813501, 0, 0, 0⟩, ⟨36, 267, 2, 3813502, 5208506, 136445557535, 135709303516, 0⟩, ⟨5, 260, 2, 5208507, 6000000, 0, 0, 0⟩]
private def mask_g10_3_12 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (374400, 58006000, 18981560, 10745025200)
  | 36 => (526635, 88628370, 30758835, 17728977630)
  | 51 => (446490, 73287500, 24074380, 14375755790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_12 : checkProfileCanon false 12 10 3 ivs_g10_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_12) (mask := mask_g10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_12_36.symm | inr hi => subst hi; exact hst_g10_3_12_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_13_5 : statsWU 271 78 40 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_40
private theorem hst_g10_3_13_36 : statsWU 292 90 44 = (524520, 88008675, 30632310, 17547406995) := groupStats_292_90_44
private theorem hst_g10_3_13_51 : statsWU 287 83 40 = (444686, 72767948, 23974914, 14226124814) := groupStats_287_83_40
private def ivs_g10_3_13 : List AQInterval := [⟨5, 246, 3, 1685713, 2396764, 47527660220, 46512203520, 0⟩, ⟨51, 263, 3, 2396765, 2875411, 28803574267, 27782967878, 0⟩, ⟨51, 273, 3, 2875412, 3373981, 7536710706, 6672381778, 0⟩, ⟨36, 285, 3, 3373982, 3894679, 0, 0, 0⟩, ⟨36, 268, 2, 3894680, 4832660, 206993673616, 206271564362, 0⟩, ⟨5, 262, 2, 4832661, 6000000, 0, 0, 0⟩]
private def mask_g10_3_13 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372800, 57570800, 18898620, 10626650800)
  | 36 => (524520, 88008675, 30632310, 17547406995)
  | 51 => (444686, 72767948, 23974914, 14226124814)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_13 : checkProfileCanon false 13 10 3 ivs_g10_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_13) (mask := mask_g10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_13_36.symm | inr hi => subst hi; exact hst_g10_3_13_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_14_5 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_40
private theorem hst_g10_3_14_36 : statsWU 291 90 44 = (522405, 87391095, 30505785, 17367073635) := groupStats_291_90_44
private theorem hst_g10_3_14_51 : statsWU 286 83 40 = (442882, 72250200, 23875448, 14077531138) := groupStats_286_83_40
private def ivs_g10_3_14 : List AQInterval := [⟨5, 249, 3, 1816784, 2560038, 33795277896, 32856970015, 0⟩, ⟨51, 266, 3, 2560039, 3056613, 9097428168, 8243463987, 0⟩, ⟨36, 278, 3, 3056614, 3549796, 8913521417, 7921641593, 0⟩, ⟨36, 288, 3, 3549797, 3995035, 0, 0, 0⟩, ⟨5, 254, 2, 3995036, 4744136, 74902769376, 74401976212, 0⟩, ⟨5, 263, 2, 4744137, 6000000, 0, 0, 0⟩]
private def mask_g10_3_14 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371200, 57137200, 18815680, 10509145200)
  | 36 => (522405, 87391095, 30505785, 17367073635)
  | 51 => (442882, 72250200, 23875448, 14077531138)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_14 : checkProfileCanon false 14 10 3 ivs_g10_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_14) (mask := mask_g10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_14_36.symm | inr hi => subst hi; exact hst_g10_3_14_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_15_5 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) := groupStats_269_78_40
private theorem hst_g10_3_15_36 : statsWU 290 90 44 = (520290, 86775630, 30379260, 17187973320) := groupStats_290_90_44
private theorem hst_g10_3_15_51 : statsWU 285 83 40 = (441078, 71734256, 23775982, 13929971154) := groupStats_285_83_40
private def ivs_g10_3_15 : List AQInterval := [⟨5, 251, 3, 1947855, 2697610, 16724673396, 15893984036, 0⟩, ⟨51, 269, 3, 2697611, 3209984, 2857934505, 2006981893, 0⟩, ⟨36, 281, 3, 3209985, 3704596, 0, 0, 0⟩, ⟨36, 290, 3, 3704597, 4046448, 0, 0, 0⟩, ⟨5, 254, 2, 4046449, 4634881, 82362329794, 81070055074, 0⟩, ⟨5, 264, 2, 4634882, 6000000, 0, 0, 0⟩]
private def mask_g10_3_15 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 56705200, 18732740, 10392505200)
  | 36 => (520290, 86775630, 30379260, 17187973320)
  | 51 => (441078, 71734256, 23775982, 13929971154)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_15 : checkProfileCanon false 15 10 3 ivs_g10_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_15) (mask := mask_g10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_15_36.symm | inr hi => subst hi; exact hst_g10_3_15_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_16_4 : statsWU 243 64 33 = (230868, 31645614, 9615584, 5223286134) := groupStats_243_64_33
private theorem hst_g10_3_16_5 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) := groupStats_268_78_40
private theorem hst_g10_3_16_17 : statsWU 223 59 28 = (180496, 22715584, 6917834, 3441761296) := groupStats_223_59_28
private theorem hst_g10_3_16_20 : statsWU 207 73 35 = (240786, 29151018, 11340534, 4147480584) := groupStats_207_73_35
private def ivs_g10_3_16 : List AQInterval := [⟨5, 253, 3, 2078926, 2818547, 1646281811, 925679882, 0⟩, ⟨17, 208, 2, 2818548, 3347186, 17346894653, 16975508280, 0⟩, ⟨4, 229, 2, 3347187, 3944395, 24677447190, 24214248447, 0⟩, ⟨20, 211, 2, 3944396, 4720678, 0, 0, 0⟩, ⟨5, 266, 2, 4720679, 6000000, 0, 0, 0⟩]
private def mask_g10_3_16 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 17) || ((i == 20))))
private def pSt_g10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (230868, 31645614, 9615584, 5223286134)
  | 5 => (368000, 56274800, 18649800, 10276727600)
  | 17 => (180496, 22715584, 6917834, 3441761296)
  | 20 => (240786, 29151018, 11340534, 4147480584)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_16 : checkProfileCanon false 16 10 3 ivs_g10_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_16) (mask := mask_g10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_17.symm | inr hi => subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_16_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_16_17.symm | inr hi => subst hi; exact hst_g10_3_16_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_17_4 : statsWU 242 64 33 = (229779, 31380987, 9569296, 5158981773) := groupStats_242_64_33
private theorem hst_g10_3_17_5 : statsWU 267 78 40 = (366400, 55846000, 18566860, 10161809200) := groupStats_267_78_40
private theorem hst_g10_3_17_17 : statsWU 222 59 28 = (179568, 22508640, 6881526, 3395612784) := groupStats_222_59_28
private theorem hst_g10_3_17_20 : statsWU 206 73 35 = (239382, 28860390, 11272488, 4087320588) := groupStats_206_73_35
private def ivs_g10_3_17 : List AQInterval := [⟨5, 256, 3, 2209997, 2885647, 0, 0, 0⟩, ⟨17, 209, 2, 2885648, 3388594, 18162653118, 17740163791, 0⟩, ⟨4, 229, 2, 3388595, 3976372, 18223004119, 17730174385, 0⟩, ⟨20, 211, 2, 3976373, 4709076, 0, 0, 0⟩, ⟨5, 232, 1, 4709077, 6000000, 279242133947, 278931190331, 0⟩]
private def mask_g10_3_17 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 17) || ((i == 20))))
private def pSt_g10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (229779, 31380987, 9569296, 5158981773)
  | 5 => (366400, 55846000, 18566860, 10161809200)
  | 17 => (179568, 22508640, 6881526, 3395612784)
  | 20 => (239382, 28860390, 11272488, 4087320588)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_17 : checkProfileCanon false 17 10 3 ivs_g10_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_17) (mask := mask_g10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_17.symm | inr hi => subst hi; exact hpT_g10_3_20.symm)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_17_17.symm | inr hi => subst hi; exact hst_g10_3_17_20.symm)
    (by decide +kernel)

private theorem hst_g10_3_18_17 : statsWU 221 59 28 = (178640, 22302624, 6845218, 3349877232) := groupStats_221_59_28
private theorem hst_g10_3_18_19 : statsWU 249 74 35 = (306720, 43687320, 14713950, 7419047640) := groupStats_249_74_35
private theorem hst_g10_3_18_36 : statsWU 287 90 44 = (513945, 84941925, 29999685, 16658028345) := groupStats_287_90_44
private theorem hst_g10_3_18_40 : statsWU 237 64 31 = (224128, 30046480, 9324672, 4840883824) := groupStats_237_64_31
private theorem hst_g10_3_18_51 : statsWU 282 83 40 = (435666, 70197248, 23477584, 13493457274) := groupStats_282_83_40
private def ivs_g10_3_18 : List AQInterval := [⟨51, 267, 3, 2341068, 2999669, 41941559228, 40807788046, 0⟩, ⟨17, 210, 2, 2999670, 3512341, 9329028059, 9020673329, 0⟩, ⟨40, 228, 2, 3512342, 4101296, 19880253628, 19434791521, 0⟩, ⟨19, 243, 2, 4101297, 4851157, 36034773420, 35500520008, 0⟩, ⟨36, 276, 2, 4851158, 6000000, 0, 0, 0⟩]
private def mask_g10_3_18 (i : Nat) : Bool := (i == 17) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 51)))))
private def pSt_g10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (178640, 22302624, 6845218, 3349877232)
  | 19 => (306720, 43687320, 14713950, 7419047640)
  | 36 => (513945, 84941925, 29999685, 16658028345)
  | 40 => (224128, 30046480, 9324672, 4840883824)
  | 51 => (435666, 70197248, 23477584, 13493457274)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_18 : checkProfileCanon false 18 10 3 ivs_g10_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_18) (mask := mask_g10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_40.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_18_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_18_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_18_40.symm | inr hi => subst hi; exact hst_g10_3_18_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_19_5 : statsWU 265 78 40 = (363200, 54993200, 18400980, 9934537200) := groupStats_265_78_40
private theorem hst_g10_3_19_17 : statsWU 220 59 28 = (177712, 22097536, 6808910, 3304552784) := groupStats_220_59_28
private theorem hst_g10_3_19_19 : statsWU 248 74 35 = (305280, 43328760, 14643240, 7329766200) := groupStats_248_74_35
private theorem hst_g10_3_19_40 : statsWU 236 64 31 = (223040, 29788624, 9278448, 4779771952) := groupStats_236_64_31
private theorem hst_g10_3_19_51 : statsWU 281 83 40 = (433862, 69688520, 23378118, 13349995978) := groupStats_281_83_40
private def ivs_g10_3_19 : List AQInterval := [⟨51, 270, 3, 2472139, 3153372, 28536618925, 27235769048, 0⟩, ⟨17, 212, 2, 3153373, 3662870, 4418338714, 4173591525, 0⟩, ⟨40, 229, 2, 3662871, 4258203, 3333146708, 2967851184, 0⟩, ⟨19, 245, 2, 4258204, 5060539, 21224262852, 20755748061, 0⟩, ⟨5, 234, 1, 5060540, 6000000, 256574153303, 256268653803, 0⟩]
private def mask_g10_3_19 (i : Nat) : Bool := (i == 5) || ((i == 17) || ((i == 19) || ((i == 40) || ((i == 51)))))
private def pSt_g10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363200, 54993200, 18400980, 9934537200)
  | 17 => (177712, 22097536, 6808910, 3304552784)
  | 19 => (305280, 43328760, 14643240, 7329766200)
  | 40 => (223040, 29788624, 9278448, 4779771952)
  | 51 => (433862, 69688520, 23378118, 13349995978)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_19 : checkProfileCanon false 19 10 3 ivs_g10_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_19) (mask := mask_g10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_40.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_19_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_19_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_19_40.symm | inr hi => subst hi; exact hst_g10_3_19_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_20_17 : statsWU 219 59 28 = (176784, 21893376, 6772602, 3259637584) := groupStats_219_59_28
private theorem hst_g10_3_20_19 : statsWU 247 74 35 = (303840, 42971640, 14572530, 7241200440) := groupStats_247_74_35
private theorem hst_g10_3_20_36 : statsWU 285 90 44 = (509715, 83730030, 29746635, 16310819370) := groupStats_285_90_44
private theorem hst_g10_3_20_40 : statsWU 235 64 31 = (221952, 29531856, 9232224, 4719174704) := groupStats_235_64_31
private theorem hst_g10_3_20_51 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) := groupStats_280_83_40
private def ivs_g10_3_20 : List AQInterval := [⟨51, 273, 3, 2603210, 3286287, 17652272289, 16620569446, 0⟩, ⟨17, 213, 2, 3286288, 3741172, 0, 0, 0⟩, ⟨40, 230, 2, 3741173, 4320973, 1377704418, 1074666008, 0⟩, ⟨19, 246, 2, 4320974, 5128549, 19926791721, 19378493519, 0⟩, ⟨36, 279, 2, 5128550, 6000000, 11687088426, 11024196208, 0⟩]
private def mask_g10_3_20 (i : Nat) : Bool := (i == 17) || ((i == 19) || ((i == 36) || ((i == 40) || ((i == 51)))))
private def pSt_g10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 17 => (176784, 21893376, 6772602, 3259637584)
  | 19 => (303840, 42971640, 14572530, 7241200440)
  | 36 => (509715, 83730030, 29746635, 16310819370)
  | 40 => (221952, 29531856, 9232224, 4719174704)
  | 51 => (432058, 69181596, 23278652, 13207550334)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_20 : checkProfileCanon false 20 10 3 ivs_g10_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_20) (mask := mask_g10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_40.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_20_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_20_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_20_40.symm | inr hi => subst hi; exact hst_g10_3_20_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_21_19 : statsWU 246 74 35 = (302400, 42615960, 14501820, 7153347480) := groupStats_246_74_35
private theorem hst_g10_3_21_36 : statsWU 284 90 44 = (507600, 83127255, 29620110, 16139028495) := groupStats_284_90_44
private theorem hst_g10_3_21_40 : statsWU 234 64 31 = (220864, 29276176, 9186000, 4659089904) := groupStats_234_64_31
private theorem hst_g10_3_21_51 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) := groupStats_279_83_40
private def ivs_g10_3_21 : List AQInterval := [⟨51, 275, 3, 2734281, 3407268, 460071173, 0, 0⟩, ⟨36, 285, 3, 3407269, 3843162, 0, 0, 0⟩, ⟨40, 232, 2, 3843163, 4380420, 8241935330, 7765945292, 0⟩, ⟨19, 247, 2, 4380421, 5187375, 20034310005, 19453545524, 0⟩, ⟨36, 281, 2, 5187376, 6000000, 44725018097, 44059073903, 0⟩]
private def mask_g10_3_21 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 40) || ((i == 51))))
private def pSt_g10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (302400, 42615960, 14501820, 7153347480)
  | 36 => (507600, 83127255, 29620110, 16139028495)
  | 40 => (220864, 29276176, 9186000, 4659089904)
  | 51 => (430254, 68676476, 23179186, 13066116734)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_21 : checkProfileCanon false 21 10 3 ivs_g10_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_21) (mask := mask_g10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_40.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_21_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_21_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_21_40.symm | inr hi => subst hi; exact hst_g10_3_21_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_22_19 : statsWU 245 74 35 = (300960, 42261720, 14431110, 7066204440) := groupStats_245_74_35
private theorem hst_g10_3_22_36 : statsWU 283 90 44 = (505485, 82526595, 29493585, 15968441055) := groupStats_283_90_44
private theorem hst_g10_3_22_40 : statsWU 233 64 31 = (219776, 29021584, 9139776, 4599515376) := groupStats_233_64_31
private theorem hst_g10_3_22_51 : statsWU 278 83 40 = (428450, 68173160, 23079720, 12925691570) := groupStats_278_83_40
private def ivs_g10_3_22 : List AQInterval := [⟨51, 278, 3, 2865352, 3451814, 0, 0, 0⟩, ⟨36, 286, 3, 3451815, 3873258, 0, 0, 0⟩, ⟨40, 232, 2, 3873259, 4400376, 3778300835, 3475666702, 0⟩, ⟨19, 247, 2, 4400377, 5194785, 16757762545, 16234770363, 0⟩, ⟨36, 282, 2, 5194786, 6000000, 67501857146, 66837311910, 0⟩]
private def mask_g10_3_22 (i : Nat) : Bool := (i == 19) || ((i == 36) || ((i == 40) || ((i == 51))))
private def pSt_g10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (300960, 42261720, 14431110, 7066204440)
  | 36 => (505485, 82526595, 29493585, 15968441055)
  | 40 => (219776, 29021584, 9139776, 4599515376)
  | 51 => (428450, 68173160, 23079720, 12925691570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_22 : checkProfileCanon false 22 10 3 ivs_g10_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_22) (mask := mask_g10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_40.symm | inr hi => subst hi; exact hpT_g10_3_51.symm)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_22_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_22_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_22_40.symm | inr hi => subst hi; exact hst_g10_3_22_51.symm)
    (by decide +kernel)

private theorem hst_g10_3_23_5 : statsWU 261 78 40 = (356800, 53306800, 18069220, 9490162800) := groupStats_261_78_40
private theorem hst_g10_3_23_19 : statsWU 244 74 35 = (299520, 41908920, 14360400, 6979768440) := groupStats_244_74_35
private theorem hst_g10_3_23_20 : statsWU 200 73 35 = (230958, 27146106, 10864212, 3738439224) := groupStats_200_73_35
private theorem hst_g10_3_23_36 : statsWU 282 90 44 = (503370, 81928050, 29367060, 15799052820) := groupStats_282_90_44
private theorem hst_g10_3_23_40 : statsWU 232 64 31 = (218688, 28768080, 9093552, 4540448944) := groupStats_232_64_31
private def ivs_g10_3_23 : List AQInterval := [⟨36, 282, 3, 2996423, 3582372, 37983077108, 36728807849, 0⟩, ⟨40, 227, 2, 3582373, 3985658, 13361663412, 12866419789, 0⟩, ⟨20, 210, 2, 3985659, 4541005, 1512354275, 1223433147, 0⟩, ⟨19, 249, 2, 4541006, 5352772, 9880182078, 9389062114, 0⟩, ⟨5, 270, 2, 5352773, 6000000, 0, 0, 0⟩]
private def mask_g10_3_23 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 40)))))
private def pSt_g10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356800, 53306800, 18069220, 9490162800)
  | 19 => (299520, 41908920, 14360400, 6979768440)
  | 20 => (230958, 27146106, 10864212, 3738439224)
  | 36 => (503370, 81928050, 29367060, 15799052820)
  | 40 => (218688, 28768080, 9093552, 4540448944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_23 : checkProfileCanon false 23 10 3 ivs_g10_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_23) (mask := mask_g10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_40.symm)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_23_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_23_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_23_36.symm | inr hi => subst hi; exact hst_g10_3_23_40.symm)
    (by decide +kernel)

private theorem hst_g10_3_24_5 : statsWU 260 78 40 = (355200, 52889200, 17986280, 9381169200) := groupStats_260_78_40
private theorem hst_g10_3_24_20 : statsWU 199 73 35 = (229554, 26865306, 10796166, 3682279224) := groupStats_199_73_35
private theorem hst_g10_3_24_36 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) := groupStats_281_90_44
private theorem hst_g10_3_24_40 : statsWU 231 64 31 = (217600, 28515664, 9047328, 4481888432) := groupStats_231_64_31
private def ivs_g10_3_24 : List AQInterval := [⟨36, 285, 3, 3127494, 3750767, 18820961019, 17822600057, 0⟩, ⟨40, 229, 2, 3750768, 4170147, 3301542119, 2909426453, 0⟩, ⟨20, 213, 2, 4170148, 4739146, 0, 0, 0⟩, ⟨5, 263, 2, 4739147, 5380534, 35258571007, 34569129164, 0⟩, ⟨5, 271, 2, 5380535, 6000000, 0, 0, 0⟩]
private def mask_g10_3_24 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 40))))
private def pSt_g10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (355200, 52889200, 17986280, 9381169200)
  | 20 => (229554, 26865306, 10796166, 3682279224)
  | 36 => (501255, 81331620, 29240535, 15630859560)
  | 40 => (217600, 28515664, 9047328, 4481888432)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_24 : checkProfileCanon false 24 10 3 ivs_g10_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_24) (mask := mask_g10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_40.symm)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_24_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_24_36.symm | inr hi => subst hi; exact hst_g10_3_24_40.symm)
    (by decide +kernel)

private theorem hst_g10_3_25_5 : statsWU 259 78 40 = (353600, 52473200, 17903340, 9273009200) := groupStats_259_78_40
private theorem hst_g10_3_25_19 : statsWU 242 74 35 = (296640, 41207640, 14218980, 6809006040) := groupStats_242_74_35
private theorem hst_g10_3_25_36 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) := groupStats_280_90_44
private theorem hst_g10_3_25_40 : statsWU 230 64 31 = (216512, 28264336, 9001104, 4423831664) := groupStats_230_64_31
private def ivs_g10_3_25 : List AQInterval := [⟨36, 288, 3, 3258565, 3880061, 4621582702, 3242414018, 0⟩, ⟨40, 231, 2, 3880062, 4294320, 1916764396, 1615114419, 0⟩, ⟨19, 245, 2, 4294321, 4926997, 32442398617, 31771037837, 0⟩, ⟨5, 265, 2, 4926998, 5626065, 10175532413, 9692363249, 0⟩, ⟨5, 271, 2, 5626066, 6000000, 0, 0, 0⟩]
private def mask_g10_3_25 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353600, 52473200, 17903340, 9273009200)
  | 19 => (296640, 41207640, 14218980, 6809006040)
  | 36 => (499140, 80737305, 29114010, 15463857045)
  | 40 => (216512, 28264336, 9001104, 4423831664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_25 : checkProfileCanon false 25 10 3 ivs_g10_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_25) (mask := mask_g10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_40.symm)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_25_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_25_36.symm | inr hi => subst hi; exact hst_g10_3_25_40.symm)
    (by decide +kernel)

private theorem hst_g10_3_26_5 : statsWU 258 78 40 = (352000, 52058800, 17820400, 9165679600) := groupStats_258_78_40
private theorem hst_g10_3_26_19 : statsWU 241 74 35 = (295200, 40859160, 14148270, 6724673880) := groupStats_241_74_35
private theorem hst_g10_3_26_36 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) := groupStats_279_90_44
private theorem hst_g10_3_26_40 : statsWU 229 64 31 = (215424, 28014096, 8954880, 4366276464) := groupStats_229_64_31
private def ivs_g10_3_26 : List AQInterval := [⟨36, 289, 3, 3389636, 3894524, 0, 0, 0⟩, ⟨40, 231, 2, 3894525, 4265550, 3242621658, 2941094417, 0⟩, ⟨19, 244, 2, 4265551, 4835807, 32486891560, 31854086888, 0⟩, ⟨5, 264, 2, 4835808, 5489727, 24106059370, 23542361095, 0⟩, ⟨5, 271, 2, 5489728, 6000000, 0, 0, 0⟩]
private def mask_g10_3_26 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (352000, 52058800, 17820400, 9165679600)
  | 19 => (295200, 40859160, 14148270, 6724673880)
  | 36 => (497025, 80145105, 28987485, 15298041045)
  | 40 => (215424, 28014096, 8954880, 4366276464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_26 : checkProfileCanon false 26 10 3 ivs_g10_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_26) (mask := mask_g10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_40.symm)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_26_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_26_36.symm | inr hi => subst hi; exact hst_g10_3_26_40.symm)
    (by decide +kernel)

private theorem hst_g10_3_27_5 : statsWU 257 78 40 = (350400, 51646000, 17737460, 9059177200) := groupStats_257_78_40
private theorem hst_g10_3_27_19 : statsWU 240 74 35 = (293760, 40512120, 14077560, 6641037240) := groupStats_240_74_35
private theorem hst_g10_3_27_20 : statsWU 196 73 35 = (225342, 26031330, 10592028, 3517149168) := groupStats_196_73_35
private theorem hst_g10_3_27_36 : statsWU 278 90 44 = (494910, 79555020, 28860960, 15133407330) := groupStats_278_90_44
private theorem hst_g10_3_27_40 : statsWU 228 64 31 = (214336, 27764944, 8908656, 4309220656) := groupStats_228_64_31
private def ivs_g10_3_27 : List AQInterval := [⟨36, 289, 3, 3520707, 3868221, 0, 0, 0⟩, ⟨40, 230, 2, 3868222, 4174985, 3004308627, 2703294175, 0⟩, ⟨20, 212, 2, 4174986, 4614287, 0, 0, 0⟩, ⟨19, 249, 2, 4614288, 5338021, 2953193134, 2545121916, 0⟩, ⟨5, 271, 2, 5338022, 6000000, 0, 0, 0⟩]
private def mask_g10_3_27 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 40)))))
private def pSt_g10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350400, 51646000, 17737460, 9059177200)
  | 19 => (293760, 40512120, 14077560, 6641037240)
  | 20 => (225342, 26031330, 10592028, 3517149168)
  | 36 => (494910, 79555020, 28860960, 15133407330)
  | 40 => (214336, 27764944, 8908656, 4309220656)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_27 : checkProfileCanon false 27 10 3 ivs_g10_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_27) (mask := mask_g10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_40.symm)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_27_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_27_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_27_36.symm | inr hi => subst hi; exact hst_g10_3_27_40.symm)
    (by decide +kernel)

private theorem hst_g10_3_28_5 : statsWU 256 78 40 = (348800, 51234800, 17654520, 8953498800) := groupStats_256_78_40
private theorem hst_g10_3_28_19 : statsWU 239 74 35 = (292320, 40166520, 14006850, 6558093240) := groupStats_239_74_35
private theorem hst_g10_3_28_36 : statsWU 277 90 44 = (492795, 78967050, 28734435, 14969951670) := groupStats_277_90_44
private theorem hst_g10_3_28_40 : statsWU 227 64 31 = (213248, 27516880, 8862432, 4252662064) := groupStats_227_64_31
private def ivs_g10_3_28 : List AQInterval := [⟨36, 288, 3, 3651778, 3842998, 0, 0, 0⟩, ⟨40, 229, 2, 3842999, 4022751, 8182190344, 7707664009, 0⟩, ⟨40, 232, 2, 4022752, 4284609, 755674805, 462411073, 0⟩, ⟨19, 244, 2, 4284610, 4775392, 37280855459, 36624980005, 0⟩, ⟨19, 252, 2, 4775393, 5499808, 7039686146, 6625043567, 0⟩, ⟨5, 271, 2, 5499809, 6000000, 0, 0, 0⟩]
private def mask_g10_3_28 (i : Nat) : Bool := (i == 5) || ((i == 19) || ((i == 36) || ((i == 40))))
private def pSt_g10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (348800, 51234800, 17654520, 8953498800)
  | 19 => (292320, 40166520, 14006850, 6558093240)
  | 36 => (492795, 78967050, 28734435, 14969951670)
  | 40 => (213248, 27516880, 8862432, 4252662064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_28 : checkProfileCanon false 28 10 3 ivs_g10_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_28) (mask := mask_g10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_40.symm)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_28_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_28_36.symm | inr hi => subst hi; exact hst_g10_3_28_40.symm)
    (by decide +kernel)

private theorem hst_g10_3_29_5 : statsWU 255 78 40 = (347200, 50825200, 17571580, 8848641200) := groupStats_255_78_40
private theorem hst_g10_3_29_38 : statsWU 295 102 51 = (662480, 113999964, 43722198, 23079572204) := groupStats_295_102_51
private theorem hst_g10_3_29_57 : statsWU 230 80 41 = (321071, 43109245, 16600900, 6808982955) := groupStats_230_80_41
private def ivs_g10_3_29 : List AQInterval := [⟨38, 309, 3, 3782849, 4494495, 29319593949, 27551410786, 0⟩, ⟨57, 242, 2, 4494496, 5238038, 20133628235, 19614497668, 0⟩, ⟨5, 269, 2, 5238039, 5901495, 0, 0, 0⟩, ⟨5, 271, 2, 5901496, 6000000, 0, 0, 0⟩]
private def mask_g10_3_29 (i : Nat) : Bool := (i == 5) || ((i == 38) || ((i == 57)))
private def pSt_g10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347200, 50825200, 17571580, 8848641200)
  | 38 => (662480, 113999964, 43722198, 23079572204)
  | 57 => (321071, 43109245, 16600900, 6808982955)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_29 : checkProfileCanon false 29 10 3 ivs_g10_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_29) (mask := mask_g10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_38.symm | inr hi => subst hi; exact hpT_g10_3_57.symm)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_29_38.symm | inr hi => subst hi; exact hst_g10_3_29_57.symm)
    (by decide +kernel)

private theorem hst_g10_3_30_5 : statsWU 254 78 40 = (345600, 50417200, 17488640, 8744601200) := groupStats_254_78_40
private theorem hst_g10_3_30_59 : statsWU 304 102 51 = (686816, 121300764, 45373068, 25269974444) := groupStats_304_102_51
private theorem hst_g10_3_30_60 : statsWU 244 81 40 = (352149, 49846160, 18463284, 8333211460) := groupStats_244_81_40
private def ivs_g10_3_30 : List AQInterval := [⟨59, 319, 3, 3913920, 4674189, 23972959057, 22208525972, 0⟩, ⟨60, 254, 2, 4674190, 5392137, 30991737000, 30341080488, 0⟩, ⟨5, 271, 2, 5392138, 6000000, 0, 0, 0⟩]
private def mask_g10_3_30 (i : Nat) : Bool := (i == 5) || ((i == 59) || ((i == 60)))
private def pSt_g10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (345600, 50417200, 17488640, 8744601200)
  | 59 => (686816, 121300764, 45373068, 25269974444)
  | 60 => (352149, 49846160, 18463284, 8333211460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_30 : checkProfileCanon false 30 10 3 ivs_g10_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_30) (mask := mask_g10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_59.symm | inr hi => subst hi; exact hpT_g10_3_60.symm)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_30_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_30_59.symm | inr hi => subst hi; exact hst_g10_3_30_60.symm)
    (by decide +kernel)

private theorem hst_g10_3_31_5 : statsWU 253 78 40 = (344000, 50010800, 17405700, 8641375600) := groupStats_253_78_40
private theorem hst_g10_3_31_58 : statsWU 243 81 39 = (350020, 49368300, 18337820, 8221108080) := groupStats_243_81_39
private theorem hst_g10_3_31_59 : statsWU 303 102 51 = (684112, 120478748, 45189638, 25020081580) := groupStats_303_102_51
private def ivs_g10_3_31 : List AQInterval := [⟨59, 322, 3, 4044991, 4834520, 2323873750, 949614814, 0⟩, ⟨58, 257, 2, 4834521, 5447024, 34925315933, 34114634971, 0⟩, ⟨5, 271, 2, 5447025, 6000000, 0, 0, 0⟩]
private def mask_g10_3_31 (i : Nat) : Bool := (i == 5) || ((i == 58) || ((i == 59)))
private def pSt_g10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344000, 50010800, 17405700, 8641375600)
  | 58 => (350020, 49368300, 18337820, 8221108080)
  | 59 => (684112, 120478748, 45189638, 25020081580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_31 : checkProfileCanon false 31 10 3 ivs_g10_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_31) (mask := mask_g10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_58.symm | inr hi => subst hi; exact hpT_g10_3_59.symm)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_31_58.symm | inr hi => subst hi; exact hst_g10_3_31_59.symm)
    (by decide +kernel)

private theorem hst_g10_3_32_5 : statsWU 252 78 40 = (342400, 49606000, 17322760, 8538961200) := groupStats_252_78_40
private theorem hst_g10_3_32_53 : statsWU 302 108 54 = (753225, 133311750, 52584345, 27675277300) := groupStats_302_108_54
private def ivs_g10_3_32 : List AQInterval := [⟨53, 325, 3, 4176062, 5011353, 31992860353, 30218846538, 0⟩, ⟨5, 266, 2, 5011354, 5602255, 17585814440, 16938814490, 0⟩, ⟨5, 272, 2, 5602256, 6000000, 0, 0, 0⟩]
private def mask_g10_3_32 (i : Nat) : Bool := (i == 5) || ((i == 53))
private def pSt_g10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (342400, 49606000, 17322760, 8538961200)
  | 53 => (753225, 133311750, 52584345, 27675277300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_32 : checkProfileCanon false 32 10 3 ivs_g10_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_32) (mask := mask_g10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_53.symm)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_32_5.symm | inr hi => subst hi; exact hst_g10_3_32_53.symm)
    (by decide +kernel)

private theorem hst_g10_3_33_5 : statsWU 251 78 40 = (340800, 49202800, 17239820, 8437354800) := groupStats_251_78_40
private theorem hst_g10_3_33_53 : statsWU 301 108 54 = (750200, 132398200, 52367040, 27399385200) := groupStats_301_108_54
private def ivs_g10_3_33 : List AQInterval := [⟨53, 328, 3, 4307133, 5183481, 4302081936, 2816091230, 0⟩, ⟨5, 268, 2, 5183482, 5805676, 0, 0, 0⟩, ⟨5, 272, 2, 5805677, 6000000, 0, 0, 0⟩]
private def mask_g10_3_33 (i : Nat) : Bool := (i == 5) || ((i == 53))
private def pSt_g10_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340800, 49202800, 17239820, 8437354800)
  | 53 => (750200, 132398200, 52367040, 27399385200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_33 : checkProfileCanon false 33 10 3 ivs_g10_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_33) (mask := mask_g10_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_53.symm)
    (by intro i hi; unfold mask_g10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_33_5.symm | inr hi => subst hi; exact hst_g10_3_33_53.symm)
    (by decide +kernel)

private theorem hst_g10_3_34_5 : statsWU 250 78 40 = (339200, 48801200, 17156880, 8336553200) := groupStats_250_78_40
private theorem hst_g10_3_34_36 : statsWU 271 90 44 = (480105, 75483645, 27975285, 14013719985) := groupStats_271_90_44
private theorem hst_g10_3_34_61 : statsWU 302 112 52 = (798551, 142061253, 57595842, 29548595139) := groupStats_302_112_52
private def ivs_g10_3_34 : List AQInterval := [⟨61, 331, 3, 4438204, 5353329, 26532686372, 24553109865, 0⟩, ⟨36, 284, 2, 5353330, 5985389, 86982436218, 85556960244, 0⟩, ⟨5, 272, 2, 5985390, 6000000, 0, 0, 0⟩]
private def mask_g10_3_34 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 61)))
private def pSt_g10_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (339200, 48801200, 17156880, 8336553200)
  | 36 => (480105, 75483645, 27975285, 14013719985)
  | 61 => (798551, 142061253, 57595842, 29548595139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_34 : checkProfileCanon false 34 10 3 ivs_g10_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_34) (mask := mask_g10_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g10_3_36.symm | inr hi => subst hi; exact hpT_g10_3_61.symm)
    (by intro i hi; unfold mask_g10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_34_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g10_3_34_36.symm | inr hi => subst hi; exact hst_g10_3_34_61.symm)
    (by decide +kernel)

private theorem hst_g10_3_35_5 : statsWU 249 78 40 = (337600, 48401200, 17073940, 8236553200) := groupStats_249_78_40
private theorem hst_g10_3_35_19 : statsWU 232 74 35 = (282240, 37787640, 13511880, 5996637240) := groupStats_232_74_35
private def ivs_g10_3_35 : List AQInterval := [⟨19, 248, 2, 4569275, 5028776, 22503575684, 21536944525, 0⟩, ⟨5, 266, 2, 5028777, 5543266, 23048551627, 22382601126, 0⟩, ⟨5, 272, 2, 5543267, 6000000, 0, 0, 0⟩]
private def mask_g10_3_35 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337600, 48401200, 17073940, 8236553200)
  | 19 => (282240, 37787640, 13511880, 5996637240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_35 : checkProfileCanon false 35 10 3 ivs_g10_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_35) (mask := mask_g10_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_19.symm)
    (by intro i hi; unfold mask_g10_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_35_5.symm | inr hi => subst hi; exact hst_g10_3_35_19.symm)
    (by decide +kernel)

private theorem hst_g10_3_36_5 : statsWU 248 78 40 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_40
private theorem hst_g10_3_36_19 : statsWU 231 74 35 = (280800, 37453560, 13441170, 5919130680) := groupStats_231_74_35
private def ivs_g10_3_36 : List AQInterval := [⟨19, 251, 2, 4700346, 5245668, 16191302387, 15596442930, 0⟩, ⟨5, 269, 2, 5245669, 5805916, 7368497570, 6649305181, 0⟩, ⟨5, 272, 2, 5805917, 6000000, 0, 0, 0⟩]
private def mask_g10_3_36 (i : Nat) : Bool := (i == 5) || ((i == 19))
private def pSt_g10_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (336000, 48002800, 16991000, 8137351600)
  | 19 => (280800, 37453560, 13441170, 5919130680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_36 : checkProfileCanon false 36 10 3 ivs_g10_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_36) (mask := mask_g10_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_5.symm | inr hi => subst hi; exact hpT_g10_3_19.symm)
    (by intro i hi; unfold mask_g10_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_36_5.symm | inr hi => subst hi; exact hst_g10_3_36_19.symm)
    (by decide +kernel)

private theorem hst_g10_3_37_5 : statsWU 247 78 40 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_40
private def ivs_g10_3_37 : List AQInterval := [⟨5, 261, 2, 4831417, 5078289, 31442140973, 30658615205, 0⟩, ⟨5, 266, 2, 5078290, 5585750, 10671080979, 10183444208, 0⟩, ⟨5, 273, 2, 5585751, 6000000, 0, 0, 0⟩]
private def mask_g10_3_37 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_37 : checkProfileCanon false 37 10 3 ivs_g10_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_37) (mask := mask_g10_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_37_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_38_5 : statsWU 246 78 40 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_40
private def ivs_g10_3_38 : List AQInterval := [⟨5, 265, 2, 4962488, 5433934, 24583933447, 23972429189, 0⟩, ⟨5, 271, 2, 5433935, 5934691, 0, 0, 0⟩, ⟨5, 273, 2, 5934692, 6000000, 0, 0, 0⟩]
private def mask_g10_3_38 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_38 : checkProfileCanon false 38 10 3 ivs_g10_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_38) (mask := mask_g10_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_38_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_39_5 : statsWU 245 78 40 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_40
private def ivs_g10_3_39 : List AQInterval := [⟨5, 267, 2, 5093559, 5625801, 11764959313, 11275120122, 0⟩, ⟨5, 273, 2, 5625802, 6000000, 0, 0, 0⟩]
private def mask_g10_3_39 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_39 : checkProfileCanon false 39 10 3 ivs_g10_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_39) (mask := mask_g10_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_39_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_40_5 : statsWU 244 78 40 = (329600, 46425200, 16659240, 7748465200) := groupStats_244_78_40
private def ivs_g10_3_40 : List AQInterval := [⟨5, 269, 2, 5224630, 5793074, 1760876609, 1274647157, 0⟩, ⟨5, 273, 2, 5793075, 6000000, 0, 0, 0⟩]
private def mask_g10_3_40 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329600, 46425200, 16659240, 7748465200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_40 : checkProfileCanon false 40 10 3 ivs_g10_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_40) (mask := mask_g10_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_40_5.symm)
    (by decide +kernel)

private theorem hst_g10_3_41_5 : statsWU 243 78 40 = (328000, 46034800, 16576300, 7653207600) := groupStats_243_78_40
private def ivs_g10_3_41 : List AQInterval := [⟨5, 272, 2, 5355701, 5925660, 3379540599, 2888431674, 0⟩, ⟨5, 274, 2, 5925661, 6000000, 0, 0, 0⟩]
private def mask_g10_3_41 (i : Nat) : Bool := (i == 5)
private def pSt_g10_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328000, 46034800, 16576300, 7653207600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_41 : checkProfileCanon false 41 10 3 ivs_g10_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_41) (mask := mask_g10_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_5.symm)
    (by intro i hi; unfold mask_g10_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_41_5.symm)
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
