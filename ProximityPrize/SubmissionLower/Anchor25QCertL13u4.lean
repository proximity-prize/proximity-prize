import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup42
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

private abbrev pB_g13_4_0 := baseRank_58_28
private abbrev pT_g13_4_0 := tailRank_58_28
private theorem hpT_g13_4_0 : buildWUTables 58 28 = (pB_g13_4_0, pT_g13_4_0) := rank_eq_58_28
private abbrev pB_g13_4_3 := baseRank_42_21
private abbrev pT_g13_4_3 := tailRank_42_21
private theorem hpT_g13_4_3 : buildWUTables 42 21 = (pB_g13_4_3, pT_g13_4_3) := rank_eq_42_21
private abbrev pB_g13_4_5 := baseRank_75_39
private abbrev pT_g13_4_5 := tailRank_75_39
private theorem hpT_g13_4_5 : buildWUTables 75 39 = (pB_g13_4_5, pT_g13_4_5) := rank_eq_75_39
private abbrev pB_g13_4_6 := baseRank_64_34
private abbrev pT_g13_4_6 := tailRank_64_34
private theorem hpT_g13_4_6 : buildWUTables 64 34 = (pB_g13_4_6, pT_g13_4_6) := rank_eq_64_34
private abbrev pB_g13_4_14 := baseRank_66_32
private abbrev pT_g13_4_14 := tailRank_66_32
private theorem hpT_g13_4_14 : buildWUTables 66 32 = (pB_g13_4_14, pT_g13_4_14) := rank_eq_66_32
private abbrev pB_g13_4_18 := baseRank_53_26
private abbrev pT_g13_4_18 := tailRank_53_26
private theorem hpT_g13_4_18 : buildWUTables 53 26 = (pB_g13_4_18, pT_g13_4_18) := rank_eq_53_26
private abbrev pB_g13_4_19 := baseRank_71_34
private abbrev pT_g13_4_19 := tailRank_71_34
private theorem hpT_g13_4_19 : buildWUTables 71 34 = (pB_g13_4_19, pT_g13_4_19) := rank_eq_71_34
private abbrev pB_g13_4_36 := baseRank_87_43
private abbrev pT_g13_4_36 := tailRank_87_43
private theorem hpT_g13_4_36 : buildWUTables 87 43 = (pB_g13_4_36, pT_g13_4_36) := rank_eq_87_43
private abbrev pB_g13_4_51 := baseRank_80_39
private abbrev pT_g13_4_51 := tailRank_80_39
private theorem hpT_g13_4_51 : buildWUTables 80 39 = (pB_g13_4_51, pT_g13_4_51) := rank_eq_80_39
private abbrev pB_g13_4_55 := baseRank_58_27
private abbrev pT_g13_4_55 := tailRank_58_27
private theorem hpT_g13_4_55 : buildWUTables 58 27 = (pB_g13_4_55, pT_g13_4_55) := rank_eq_58_27
private def pTbl_g13_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_4_0, pT_g13_4_0)
  | 3 => (pB_g13_4_3, pT_g13_4_3)
  | 5 => (pB_g13_4_5, pT_g13_4_5)
  | 6 => (pB_g13_4_6, pT_g13_4_6)
  | 14 => (pB_g13_4_14, pT_g13_4_14)
  | 18 => (pB_g13_4_18, pT_g13_4_18)
  | 19 => (pB_g13_4_19, pT_g13_4_19)
  | 36 => (pB_g13_4_36, pT_g13_4_36)
  | 51 => (pB_g13_4_51, pT_g13_4_51)
  | 55 => (pB_g13_4_55, pT_g13_4_55)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_4_9_14 : statsWU 265 66 32 = (269115, 39986870, 11569833, 7184866150) := groupStats_265_66_32
private def ivs_g13_4_9 : List AQInterval := [⟨14, 221, 2, 1153626, 2181982, 73525683030, 72548956499, 0⟩, ⟨14, 231, 2, 2181983, 3258154, 13912082668, 13494573748, 0⟩, ⟨14, 243, 2, 3258155, 3836094, 0, 0, 0⟩, ⟨14, 216, 1, 3836095, 6000000, 123199776812, 123033112835, 0⟩]
private def mask_g13_4_9 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (269115, 39986870, 11569833, 7184866150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_9 : checkProfileCanon false 9 13 4 ivs_g13_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_9) (mask := mask_g13_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_9_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_10_14 : statsWU 264 66 32 = (267960, 39680795, 11519222, 7103756275) := groupStats_264_66_32
private def ivs_g13_4_10 : List AQInterval := [⟨14, 223, 2, 1284697, 2411745, 61517268195, 60690413222, 0⟩, ⟨14, 234, 2, 2411746, 3450360, 8079634337, 7634664115, 0⟩, ⟨14, 243, 2, 3450361, 3822106, 0, 0, 0⟩, ⟨14, 221, 1, 3822107, 6000000, 166361690611, 166144876254, 0⟩]
private def mask_g13_4_10 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (267960, 39680795, 11519222, 7103756275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_10 : checkProfileCanon false 10 13 4 ivs_g13_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_10) (mask := mask_g13_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_10_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_11_5 : statsWU 273 75 39 = (350493, 54231073, 17100304, 10067865977) := groupStats_273_75_39
private theorem hst_g13_4_11_36 : statsWU 294 87 43 = (497970, 83705820, 28146030, 16777153470) := groupStats_294_87_43
private def ivs_g13_4_11 : List AQInterval := [⟨36, 264, 3, 1415768, 2332996, 0, 0, 0⟩, ⟨5, 234, 2, 2332997, 2651582, 79350650291, 77950597546, 0⟩, ⟨5, 241, 2, 2651583, 3397788, 51946189460, 50889664692, 0⟩, ⟨5, 251, 2, 3397789, 4287623, 0, 0, 0⟩, ⟨5, 226, 1, 4287624, 6000000, 0, 0, 0⟩]
private def mask_g13_4_11 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (350493, 54231073, 17100304, 10067865977)
  | 36 => (497970, 83705820, 28146030, 16777153470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_11 : checkProfileCanon false 11 13 4 ivs_g13_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_11) (mask := mask_g13_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_11_5.symm | inr hi => subst hi; exact hst_g13_4_11_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_12_3 : statsWU 179 42 21 = (76956, 7676119, 2103563, 930881919) := groupStats_179_42_21
private theorem hst_g13_4_12_5 : statsWU 272 75 39 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_39
private theorem hst_g13_4_12_6 : statsWU 257 64 34 = (246114, 35464737, 10263616, 6180224193) := groupStats_257_64_34
private theorem hst_g13_4_12_19 : statsWU 255 71 34 = (293265, 42448945, 13526450, 7365024625) := groupStats_255_71_34
private def ivs_g13_4_12 : List AQInterval := [⟨6, 226, 2, 1546839, 2937390, 15166121567, 14750014120, 0⟩, ⟨19, 233, 2, 2937391, 3842123, 3630170786, 3220362866, 0⟩, ⟨3, 163, 1, 3842124, 4975003, 587660581, 525349467, 0⟩, ⟨5, 219, 1, 4975004, 6000000, 0, 0, 0⟩]
private def mask_g13_4_12 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76956, 7676119, 2103563, 930881919)
  | 5 => (349011, 53826487, 17026451, 9957413999)
  | 6 => (246114, 35464737, 10263616, 6180224193)
  | 19 => (293265, 42448945, 13526450, 7365024625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_12 : checkProfileCanon false 12 13 4 ivs_g13_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_12) (mask := mask_g13_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_6.symm | inr hi => subst hi; exact hpT_g13_4_19.symm)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_12_6.symm | inr hi => subst hi; exact hst_g13_4_12_19.symm)
    (by decide +kernel)

private theorem hst_g13_4_13_3 : statsWU 178 42 21 = (76472, 7589483, 2090088, 915374075) := groupStats_178_42_21
private theorem hst_g13_4_13_5 : statsWU 271 75 39 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_39
private theorem hst_g13_4_13_6 : statsWU 256 64 34 = (245025, 35184864, 10217328, 6108296832) := groupStats_256_64_34
private theorem hst_g13_4_13_19 : statsWU 254 71 34 = (291935, 42109795, 13463765, 7278541375) := groupStats_254_71_34
private def ivs_g13_4_13 : List AQInterval := [⟨6, 227, 2, 1677910, 3048353, 6561135756, 6181220847, 0⟩, ⟨19, 234, 2, 3048354, 3908630, 0, 0, 0⟩, ⟨3, 164, 1, 3908631, 5025671, 1646539433, 1584166422, 0⟩, ⟨5, 221, 1, 5025672, 6000000, 0, 0, 0⟩]
private def mask_g13_4_13 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (76472, 7589483, 2090088, 915374075)
  | 5 => (347529, 53423383, 16952598, 9847769711)
  | 6 => (245025, 35184864, 10217328, 6108296832)
  | 19 => (291935, 42109795, 13463765, 7278541375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_13 : checkProfileCanon false 13 13 4 ivs_g13_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_13) (mask := mask_g13_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_6.symm | inr hi => subst hi; exact hpT_g13_4_19.symm)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_13_6.symm | inr hi => subst hi; exact hst_g13_4_13_19.symm)
    (by decide +kernel)

private theorem hst_g13_4_14_3 : statsWU 177 42 21 = (75988, 7503331, 2076613, 900039019) := groupStats_177_42_21
private theorem hst_g13_4_14_5 : statsWU 270 75 39 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_39
private theorem hst_g13_4_14_6 : statsWU 255 64 34 = (243936, 34906080, 10171040, 6036928128) := groupStats_255_64_34
private theorem hst_g13_4_14_19 : statsWU 253 71 34 = (290605, 41771975, 13401080, 7192735095) := groupStats_253_71_34
private def ivs_g13_4_14 : List AQInterval := [⟨6, 229, 2, 1808981, 3154662, 2740067484, 2392158764, 0⟩, ⟨19, 236, 2, 3154663, 4012684, 443626024, 32669964, 0⟩, ⟨3, 165, 1, 4012685, 5081220, 1986647699, 1924870937, 0⟩, ⟨5, 224, 1, 5081221, 6000000, 0, 0, 0⟩]
private def mask_g13_4_14 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6) || ((i == 19))))
private def pSt_g13_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75988, 7503331, 2076613, 900039019)
  | 5 => (346047, 53021761, 16878745, 9738930149)
  | 6 => (243936, 34906080, 10171040, 6036928128)
  | 19 => (290605, 41771975, 13401080, 7192735095)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_14 : checkProfileCanon false 14 13 4 ivs_g13_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_14) (mask := mask_g13_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_6.symm | inr hi => subst hi; exact hpT_g13_4_19.symm)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_14_6.symm | inr hi => subst hi; exact hst_g13_4_14_19.symm)
    (by decide +kernel)

private theorem hst_g13_4_15_3 : statsWU 176 42 21 = (75504, 7417663, 2063138, 884875783) := groupStats_176_42_21
private theorem hst_g13_4_15_5 : statsWU 269 75 39 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_39
private theorem hst_g13_4_15_6 : statsWU 254 64 34 = (242847, 34628385, 10124752, 5966115903) := groupStats_254_64_34
private def ivs_g13_4_15 : List AQInterval := [⟨6, 231, 2, 1940052, 3229654, 149525077, 0, 0⟩, ⟨5, 249, 2, 3229655, 4062135, 17550824684, 16984538910, 0⟩, ⟨3, 165, 1, 4062136, 5105843, 696863101, 635770729, 0⟩, ⟨5, 227, 1, 5105844, 6000000, 0, 0, 0⟩]
private def mask_g13_4_15 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 6)))
private def pSt_g13_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75504, 7417663, 2063138, 884875783)
  | 5 => (344565, 52621621, 16804892, 9630892349)
  | 6 => (242847, 34628385, 10124752, 5966115903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_15 : checkProfileCanon false 15 13 4 ivs_g13_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_15) (mask := mask_g13_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => subst hi; exact hpT_g13_4_6.symm)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_15_5.symm | inr hi => subst hi; exact hst_g13_4_15_6.symm)
    (by decide +kernel)

private theorem hst_g13_4_16_3 : statsWU 175 42 21 = (75020, 7332479, 2049663, 869883399) := groupStats_175_42_21
private theorem hst_g13_4_16_5 : statsWU 268 75 39 = (343083, 52222963, 16731039, 9523653347) := groupStats_268_75_39
private theorem hst_g13_4_16_14 : statsWU 258 66 32 = (261030, 37868600, 11215556, 6629847070) := groupStats_258_66_32
private def ivs_g13_4_16 : List AQInterval := [⟨14, 234, 2, 2071123, 3341155, 14640314415, 14231889628, 0⟩, ⟨5, 250, 2, 3341156, 4175745, 4912950100, 4427618481, 0⟩, ⟨3, 166, 1, 4175746, 5147817, 1097422068, 1034232348, 0⟩, ⟨5, 231, 1, 5147818, 6000000, 126153551791, 125930178683, 0⟩]
private def mask_g13_4_16 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g13_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (75020, 7332479, 2049663, 869883399)
  | 5 => (343083, 52222963, 16731039, 9523653347)
  | 14 => (261030, 37868600, 11215556, 6629847070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_16 : checkProfileCanon false 16 13 4 ivs_g13_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_16) (mask := mask_g13_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_16_5.symm | inr hi => subst hi; exact hst_g13_4_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_17_3 : statsWU 174 42 21 = (74536, 7247779, 2036188, 855060899) := groupStats_174_42_21
private theorem hst_g13_4_17_5 : statsWU 267 75 39 = (341601, 51825787, 16657186, 9417210179) := groupStats_267_75_39
private theorem hst_g13_4_17_14 : statsWU 257 66 32 = (259875, 37570610, 11164945, 6552965650) := groupStats_257_66_32
private def ivs_g13_4_17 : List AQInterval := [⟨14, 236, 2, 2202194, 3455740, 10102455329, 9690614476, 0⟩, ⟨5, 252, 2, 3455741, 4252901, 10511314446, 10023524729, 0⟩, ⟨3, 166, 1, 4252902, 5169731, 0, 0, 0⟩, ⟨5, 234, 1, 5169732, 6000000, 189338220259, 189056113651, 0⟩]
private def mask_g13_4_17 (i : Nat) : Bool := (i == 3) || ((i == 5) || ((i == 14)))
private def pSt_g13_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (74536, 7247779, 2036188, 855060899)
  | 5 => (341601, 51825787, 16657186, 9417210179)
  | 14 => (259875, 37570610, 11164945, 6552965650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_17 : checkProfileCanon false 17 13 4 ivs_g13_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_17) (mask := mask_g13_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_17_5.symm | inr hi => subst hi; exact hst_g13_4_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_18_5 : statsWU 266 75 39 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_39
private theorem hst_g13_4_18_14 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) := groupStats_256_66_32
private theorem hst_g13_4_18_36 : statsWU 287 87 43 = (484110, 79672560, 27344460, 15603419370) := groupStats_287_87_43
private def ivs_g13_4_18 : List AQInterval := [⟨14, 237, 2, 2333265, 3561761, 1331409936, 963697860, 0⟩, ⟨5, 253, 2, 3561762, 4354785, 0, 0, 0⟩, ⟨36, 276, 2, 4354786, 5185319, 38164870472, 37239819921, 0⟩, ⟨36, 288, 2, 5185320, 6000000, 0, 0, 0⟩]
private def mask_g13_4_18 (i : Nat) : Bool := (i == 5) || ((i == 14) || ((i == 36)))
private def pSt_g13_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (340119, 51430093, 16583333, 9311559881)
  | 14 => (258720, 37273775, 11114334, 6476679055)
  | 36 => (484110, 79672560, 27344460, 15603419370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_18 : checkProfileCanon false 18 13 4 ivs_g13_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_18) (mask := mask_g13_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_14.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_18_14.symm | inr hi => subst hi; exact hst_g13_4_18_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_19_5 : statsWU 265 75 39 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_39
private theorem hst_g13_4_19_36 : statsWU 286 87 43 = (482130, 79104300, 27229950, 15440328750) := groupStats_286_87_43
private theorem hst_g13_4_19_51 : statsWU 281 80 39 = (406560, 65017540, 21139920, 12438609820) := groupStats_281_80_39
private def ivs_g13_4_19 : List AQInterval := [⟨5, 239, 2, 2464336, 2955922, 81947026970, 77593101062, 0⟩, ⟨5, 245, 2, 2955923, 3709558, 32739707107, 31943602298, 0⟩, ⟨51, 265, 2, 3709559, 4475537, 41591901296, 40592868532, 0⟩, ⟨36, 277, 2, 4475538, 5332585, 14409631528, 13747045366, 0⟩, ⟨36, 288, 2, 5332586, 6000000, 0, 0, 0⟩]
private def mask_g13_4_19 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (338637, 51035881, 16509480, 9206699489)
  | 36 => (482130, 79104300, 27229950, 15440328750)
  | 51 => (406560, 65017540, 21139920, 12438609820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_19 : checkProfileCanon false 19 13 4 ivs_g13_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_19) (mask := mask_g13_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_19_36.symm | inr hi => subst hi; exact hst_g13_4_19_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_20_5 : statsWU 264 75 39 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_39
private theorem hst_g13_4_20_36 : statsWU 285 87 43 = (480150, 78538020, 27115440, 15278372670) := groupStats_285_87_43
private theorem hst_g13_4_20_51 : statsWU 280 80 39 = (404880, 64545460, 21050620, 12305955340) := groupStats_280_80_39
private def ivs_g13_4_20 : List AQInterval := [⟨5, 243, 2, 2595407, 3365751, 64518108878, 63522897796, 0⟩, ⟨5, 250, 2, 3365752, 4151290, 4347016771, 3861355186, 0⟩, ⟨51, 271, 2, 4151291, 4974251, 11160355573, 10487234746, 0⟩, ⟨36, 285, 2, 4974252, 5850816, 4472807931, 3792015495, 0⟩, ⟨5, 235, 1, 5850817, 6000000, 84645064313, 84420817490, 0⟩]
private def mask_g13_4_20 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (337155, 50643151, 16435627, 9102626039)
  | 36 => (480150, 78538020, 27115440, 15278372670)
  | 51 => (404880, 64545460, 21050620, 12305955340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_20 : checkProfileCanon false 20 13 4 ivs_g13_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_20) (mask := mask_g13_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_20_36.symm | inr hi => subst hi; exact hst_g13_4_20_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_21_5 : statsWU 263 75 39 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_39
private theorem hst_g13_4_21_36 : statsWU 284 87 43 = (478170, 77973720, 27000930, 15117547170) := groupStats_284_87_43
private theorem hst_g13_4_21_51 : statsWU 279 80 39 = (403200, 64075060, 20961320, 12174243340) := groupStats_279_80_39
private def ivs_g13_4_21 : List AQInterval := [⟨5, 245, 2, 2726478, 3582948, 50288752442, 49455254688, 0⟩, ⟨5, 253, 2, 3582949, 4333820, 0, 0, 0⟩, ⟨51, 273, 2, 4333821, 5126863, 0, 0, 0⟩, ⟨36, 287, 2, 5126864, 5964706, 0, 0, 0⟩, ⟨5, 236, 1, 5964707, 6000000, 144400184627, 144146437923, 0⟩]
private def mask_g13_4_21 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335673, 50251903, 16361774, 8999336567)
  | 36 => (478170, 77973720, 27000930, 15117547170)
  | 51 => (403200, 64075060, 20961320, 12174243340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_21 : checkProfileCanon false 21 13 4 ivs_g13_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_21) (mask := mask_g13_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_21_36.symm | inr hi => subst hi; exact hst_g13_4_21_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_22_5 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_39
private theorem hst_g13_4_22_36 : statsWU 283 87 43 = (476190, 77411400, 26886420, 14957848290) := groupStats_283_87_43
private theorem hst_g13_4_22_51 : statsWU 278 80 39 = (401520, 63606340, 20872020, 12043470460) := groupStats_278_80_39
private def ivs_g13_4_22 : List AQInterval := [⟨5, 248, 2, 2857549, 3776876, 44398666582, 43685314225, 0⟩, ⟨51, 265, 2, 3776877, 4519843, 26397665136, 25636507239, 0⟩, ⟨36, 278, 2, 4519844, 5351784, 23283658337, 22488876794, 0⟩, ⟨36, 288, 2, 5351785, 6000000, 0, 0, 0⟩]
private def mask_g13_4_22 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 49862137, 16287921, 8896828109)
  | 36 => (476190, 77411400, 26886420, 14957848290)
  | 51 => (401520, 63606340, 20872020, 12043470460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_22 : checkProfileCanon false 22 13 4 ivs_g13_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_22) (mask := mask_g13_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_22_36.symm | inr hi => subst hi; exact hst_g13_4_22_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_23_5 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_39
private theorem hst_g13_4_23_36 : statsWU 282 87 43 = (474210, 76851060, 26771910, 14799272070) := groupStats_282_87_43
private theorem hst_g13_4_23_51 : statsWU 277 80 39 = (399840, 63139300, 20782720, 11913633340) := groupStats_277_80_39
private def ivs_g13_4_23 : List AQInterval := [⟨5, 250, 2, 2988620, 3944173, 34253412358, 33633745588, 0⟩, ⟨51, 268, 2, 3944174, 4712703, 26041978535, 25374727087, 0⟩, ⟨36, 281, 2, 4712704, 5559501, 16524153018, 15723564465, 0⟩, ⟨36, 289, 2, 5559502, 6000000, 0, 0, 0⟩]
private def mask_g13_4_23 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | 36 => (474210, 76851060, 26771910, 14799272070)
  | 51 => (399840, 63139300, 20782720, 11913633340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_23 : checkProfileCanon false 23 13 4 ivs_g13_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_23) (mask := mask_g13_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_23_36.symm | inr hi => subst hi; exact hst_g13_4_23_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_24_5 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_39
private theorem hst_g13_4_24_36 : statsWU 281 87 43 = (472230, 76292700, 26657400, 14641814550) := groupStats_281_87_43
private theorem hst_g13_4_24_51 : statsWU 276 80 39 = (398160, 62673940, 20693420, 11784728620) := groupStats_276_80_39
private def ivs_g13_4_24 : List AQInterval := [⟨5, 251, 2, 3119691, 4089624, 19851938221, 19306975172, 0⟩, ⟨51, 269, 2, 4089625, 4864813, 1909977570, 1338821299, 0⟩, ⟨36, 283, 2, 4864814, 5717468, 5147412626, 4473914929, 0⟩, ⟨36, 289, 2, 5717469, 6000000, 0, 0, 0⟩]
private def mask_g13_4_24 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | 36 => (472230, 76292700, 26657400, 14641814550)
  | 51 => (398160, 62673940, 20693420, 11784728620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_24 : checkProfileCanon false 24 13 4 ivs_g13_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_24) (mask := mask_g13_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_24_36.symm | inr hi => subst hi; exact hst_g13_4_24_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_25_5 : statsWU 259 75 39 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_39
private theorem hst_g13_4_25_36 : statsWU 280 87 43 = (470250, 75736320, 26542890, 14485471770) := groupStats_280_87_43
private theorem hst_g13_4_25_51 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) := groupStats_275_80_39
private def ivs_g13_4_25 : List AQInterval := [⟨5, 253, 2, 3250762, 4231416, 11838047530, 11354619274, 0⟩, ⟨51, 271, 2, 4231417, 4990553, 0, 0, 0⟩, ⟨36, 284, 2, 4990554, 5785380, 0, 0, 0⟩, ⟨36, 289, 2, 5785381, 6000000, 0, 0, 0⟩]
private def mask_g13_4_25 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | 36 => (470250, 75736320, 26542890, 14485471770)
  | 51 => (396480, 62210260, 20604120, 11656752940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_25 : checkProfileCanon false 25 13 4 ivs_g13_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_25) (mask := mask_g13_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_25_36.symm | inr hi => subst hi; exact hst_g13_4_25_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_26_5 : statsWU 258 75 39 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_39
private theorem hst_g13_4_26_36 : statsWU 279 87 43 = (468270, 75181920, 26428380, 14330239770) := groupStats_279_87_43
private theorem hst_g13_4_26_51 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private def ivs_g13_4_26 : List AQInterval := [⟨5, 254, 2, 3381833, 4343150, 0, 0, 0⟩, ⟨51, 273, 2, 4343151, 5087043, 2137575960, 1563696870, 0⟩, ⟨36, 286, 2, 5087044, 5884075, 0, 0, 0⟩, ⟨36, 289, 2, 5884076, 6000000, 0, 0, 0⟩]
private def mask_g13_4_26 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g13_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328263, 48317893, 15992509, 8494545137)
  | 36 => (468270, 75181920, 26428380, 14330239770)
  | 51 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_26 : checkProfileCanon false 26 13 4 ivs_g13_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_26) (mask := mask_g13_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_26_36.symm | inr hi => subst hi; exact hst_g13_4_26_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_27_5 : statsWU 257 75 39 = (326781, 47935537, 15918656, 8395897289) := groupStats_257_75_39
private theorem hst_g13_4_27_36 : statsWU 278 87 43 = (466290, 74629500, 26313870, 14176114590) := groupStats_278_87_43
private def ivs_g13_4_27 : List AQInterval := [⟨5, 257, 2, 3512904, 4433503, 793418313, 316139890, 0⟩, ⟨36, 276, 2, 4433504, 5161089, 29314414295, 28552314288, 0⟩, ⟨36, 287, 2, 5161090, 5920109, 1599299996, 802344574, 0⟩, ⟨36, 289, 2, 5920110, 6000000, 0, 0, 0⟩]
private def mask_g13_4_27 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (326781, 47935537, 15918656, 8395897289)
  | 36 => (466290, 74629500, 26313870, 14176114590)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_27 : checkProfileCanon false 27 13 4 ivs_g13_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_27) (mask := mask_g13_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_5.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_27_5.symm | inr hi => subst hi; exact hst_g13_4_27_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_28_36 : statsWU 277 87 43 = (464310, 74079060, 26199360, 14023092270) := groupStats_277_87_43
private theorem hst_g13_4_28_51 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private def ivs_g13_4_28 : List AQInterval := [⟨51, 267, 2, 3643975, 4462670, 52085919689, 51181402789, 0⟩, ⟨36, 276, 2, 4462671, 5173431, 22713028098, 21943879607, 0⟩, ⟨36, 287, 2, 5173432, 5918838, 0, 0, 0⟩, ⟨36, 290, 2, 5918839, 6000000, 0, 0, 0⟩]
private def mask_g13_4_28 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (464310, 74079060, 26199360, 14023092270)
  | 51 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_28 : checkProfileCanon false 28 13 4 ivs_g13_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_28) (mask := mask_g13_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_28_36.symm | inr hi => subst hi; exact hst_g13_4_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_29_36 : statsWU 276 87 43 = (462330, 73530600, 26084850, 13871168850) := groupStats_276_87_43
private theorem hst_g13_4_29_51 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private def ivs_g13_4_29 : List AQInterval := [⟨51, 269, 2, 3775046, 4646335, 39130265472, 38367072644, 0⟩, ⟨36, 279, 2, 4646336, 5413251, 12146773893, 11376013267, 0⟩, ⟨36, 289, 2, 5413252, 5988646, 0, 0, 0⟩, ⟨36, 290, 2, 5988647, 6000000, 0, 0, 0⟩]
private def mask_g13_4_29 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (462330, 73530600, 26084850, 13871168850)
  | 51 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_29 : checkProfileCanon false 29 13 4 ivs_g13_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_29) (mask := mask_g13_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_29_36.symm | inr hi => subst hi; exact hst_g13_4_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_30_36 : statsWU 275 87 43 = (460350, 72984120, 25970340, 13720340370) := groupStats_275_87_43
private theorem hst_g13_4_30_51 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private def ivs_g13_4_30 : List AQInterval := [⟨51, 271, 2, 3906117, 4807648, 28311762785, 27574970012, 0⟩, ⟨36, 281, 2, 4807649, 5576905, 0, 0, 0⟩, ⟨36, 290, 2, 5576906, 6000000, 0, 0, 0⟩]
private def mask_g13_4_30 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (460350, 72984120, 25970340, 13720340370)
  | 51 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_30 : checkProfileCanon false 30 13 4 ivs_g13_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_30) (mask := mask_g13_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_30_36.symm | inr hi => subst hi; exact hst_g13_4_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_31_36 : statsWU 274 87 43 = (458370, 72439620, 25855830, 13570602870) := groupStats_274_87_43
private theorem hst_g13_4_31_51 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) := groupStats_269_80_39
private def ivs_g13_4_31 : List AQInterval := [⟨51, 273, 2, 4037188, 4950614, 19115236997, 18299397338, 0⟩, ⟨36, 283, 2, 4950615, 5690268, 0, 0, 0⟩, ⟨36, 291, 2, 5690269, 6000000, 0, 0, 0⟩]
private def mask_g13_4_31 (i : Nat) : Bool := (i == 36) || ((i == 51))
private def pSt_g13_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (458370, 72439620, 25855830, 13570602870)
  | 51 => (386400, 59463460, 20068320, 10908220540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_31 : checkProfileCanon false 31 13 4 ivs_g13_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_31) (mask := mask_g13_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_31_36.symm | inr hi => subst hi; exact hst_g13_4_31_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_32_36 : statsWU 273 87 43 = (456390, 71897100, 25741320, 13421952390) := groupStats_273_87_43
private def ivs_g13_4_32 : List AQInterval := [⟨36, 274, 2, 4168259, 4733577, 77738738412, 75881218666, 0⟩, ⟨36, 280, 2, 4733578, 5491488, 3382340756, 2574164294, 0⟩, ⟨36, 290, 2, 5491489, 5987301, 0, 0, 0⟩, ⟨36, 291, 2, 5987302, 6000000, 0, 0, 0⟩]
private def mask_g13_4_32 (i : Nat) : Bool := (i == 36)
private def pSt_g13_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (456390, 71897100, 25741320, 13421952390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_32 : checkProfileCanon false 32 13 4 ivs_g13_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_32) (mask := mask_g13_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_32_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_33_36 : statsWU 272 87 43 = (454410, 71356560, 25626810, 13274384970) := groupStats_272_87_43
private theorem hst_g13_4_33_51 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) := groupStats_267_80_39
private theorem hst_g13_4_33_55 : statsWU 177 58 27 = (133504, 13683488, 4994626, 1659483168) := groupStats_177_58_27
private def ivs_g13_4_33 : List AQInterval := [⟨51, 276, 2, 4299330, 5171632, 0, 0, 0⟩, ⟨36, 286, 2, 5171633, 5832913, 0, 0, 0⟩, ⟨36, 291, 2, 5832914, 5989621, 0, 0, 0⟩, ⟨55, 186, 1, 5989622, 6000000, 17237934194, 16947660882, 0⟩]
private def mask_g13_4_33 (i : Nat) : Bool := (i == 36) || ((i == 51) || ((i == 55)))
private def pSt_g13_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (454410, 71356560, 25626810, 13274384970)
  | 51 => (383040, 58561300, 19889720, 10665989740)
  | 55 => (133504, 13683488, 4994626, 1659483168)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_33 : checkProfileCanon false 33 13 4 ivs_g13_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_33) (mask := mask_g13_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_51.symm | inr hi => subst hi; exact hpT_g13_4_55.symm)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_33_36.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_33_51.symm | inr hi => subst hi; exact hst_g13_4_33_55.symm)
    (by decide +kernel)

private theorem hst_g13_4_34_36 : statsWU 271 87 43 = (452430, 70818000, 25512300, 13127896650) := groupStats_271_87_43
private theorem hst_g13_4_34_55 : statsWU 176 58 27 = (132608, 13524896, 4960200, 1631412384) := groupStats_176_58_27
private def ivs_g13_4_34 : List AQInterval := [⟨36, 279, 2, 4430401, 5276818, 35882510597, 34825796396, 0⟩, ⟨36, 287, 2, 5276819, 5870072, 0, 0, 0⟩, ⟨36, 291, 2, 5870073, 5974659, 0, 0, 0⟩, ⟨55, 187, 1, 5974660, 6000000, 18349519019, 18077191181, 0⟩]
private def mask_g13_4_34 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (452430, 70818000, 25512300, 13127896650)
  | 55 => (132608, 13524896, 4960200, 1631412384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_34 : checkProfileCanon false 34 13 4 ivs_g13_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_34) (mask := mask_g13_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_55.symm)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_34_36.symm | inr hi => subst hi; exact hst_g13_4_34_55.symm)
    (by decide +kernel)

private theorem hst_g13_4_35_0 : statsWU 156 58 28 = (115072, 10576735, 4293566, 1137843623) := groupStats_156_58_28
private theorem hst_g13_4_35_36 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_43
private def ivs_g13_4_35 : List AQInterval := [⟨36, 281, 2, 4561472, 5456675, 21210123286, 20458291473, 0⟩, ⟨36, 289, 2, 5456676, 5930051, 0, 0, 0⟩, ⟨0, 170, 1, 5930052, 6000000, 0, 0, 0⟩]
private def mask_g13_4_35 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (115072, 10576735, 4293566, 1137843623)
  | 36 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_35 : checkProfileCanon false 35 13 4 ivs_g13_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_35) (mask := mask_g13_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_35_0.symm | inr hi => subst hi; exact hst_g13_4_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_36_0 : statsWU 155 58 28 = (114173, 10436491, 4258969, 1115965559) := groupStats_155_58_28
private theorem hst_g13_4_36_36 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_43
private def ivs_g13_4_36 : List AQInterval := [⟨36, 283, 2, 4692543, 5618340, 8639049096, 7851191926, 0⟩, ⟨36, 290, 2, 5618341, 5935511, 0, 0, 0⟩, ⟨0, 170, 1, 5935512, 6000000, 0, 0, 0⟩]
private def mask_g13_4_36 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (114173, 10436491, 4258969, 1115965559)
  | 36 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_36 : checkProfileCanon false 36 13 4 ivs_g13_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_36) (mask := mask_g13_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_36_0.symm | inr hi => subst hi; exact hst_g13_4_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_37_0 : statsWU 154 58 28 = (113274, 10297146, 4224372, 1094367084) := groupStats_154_58_28
private theorem hst_g13_4_37_36 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_43
private def ivs_g13_4_37 : List AQInterval := [⟨36, 286, 2, 4823614, 5764012, 5935786900, 5269997702, 0⟩, ⟨36, 290, 2, 5764013, 5920015, 0, 0, 0⟩, ⟨0, 170, 1, 5920016, 6000000, 0, 0, 0⟩]
private def mask_g13_4_37 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (113274, 10297146, 4224372, 1094367084)
  | 36 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_37 : checkProfileCanon false 37 13 4 ivs_g13_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_37) (mask := mask_g13_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_37_0.symm | inr hi => subst hi; exact hst_g13_4_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_38_0 : statsWU 153 58 28 = (112375, 10158700, 4189775, 1073046400) := groupStats_153_58_28
private theorem hst_g13_4_38_36 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_43
private def ivs_g13_4_38 : List AQInterval := [⟨36, 288, 2, 4954685, 5861601, 0, 0, 0⟩, ⟨0, 170, 1, 5861602, 6000000, 0, 0, 0⟩]
private def mask_g13_4_38 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (112375, 10158700, 4189775, 1073046400)
  | 36 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_38 : checkProfileCanon false 38 13 4 ivs_g13_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_38) (mask := mask_g13_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_38_0.symm | inr hi => subst hi; exact hst_g13_4_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_39_0 : statsWU 152 58 28 = (111476, 10021153, 4155178, 1052001709) := groupStats_152_58_28
private theorem hst_g13_4_39_36 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_43
private def ivs_g13_4_39 : List AQInterval := [⟨36, 290, 2, 5085756, 5879532, 0, 0, 0⟩, ⟨0, 171, 1, 5879533, 6000000, 0, 0, 0⟩]
private def mask_g13_4_39 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (111476, 10021153, 4155178, 1052001709)
  | 36 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_39 : checkProfileCanon false 39 13 4 ivs_g13_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_39) (mask := mask_g13_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_39_0.symm | inr hi => subst hi; exact hst_g13_4_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_40_0 : statsWU 151 58 28 = (110577, 9884505, 4120581, 1031231213) := groupStats_151_58_28
private theorem hst_g13_4_40_36 : statsWU 265 87 43 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_43
private def ivs_g13_4_40 : List AQInterval := [⟨36, 290, 2, 5216827, 5852269, 0, 0, 0⟩, ⟨0, 171, 1, 5852270, 6000000, 784093677, 705864585, 0⟩]
private def mask_g13_4_40 (i : Nat) : Bool := (i == 0) || ((i == 36))
private def pSt_g13_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (110577, 9884505, 4120581, 1031231213)
  | 36 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_40 : checkProfileCanon false 40 13 4 ivs_g13_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_40) (mask := mask_g13_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_40_0.symm | inr hi => subst hi; exact hst_g13_4_40_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_41_18 : statsWU 150 53 26 = (94122, 8258670, 3214764, 852121368) := groupStats_150_53_26
private theorem hst_g13_4_41_36 : statsWU 264 87 43 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_43
private def ivs_g13_4_41 : List AQInterval := [⟨36, 289, 2, 5347898, 5826330, 0, 0, 0⟩, ⟨18, 172, 1, 5826331, 6000000, 0, 0, 0⟩]
private def mask_g13_4_41 (i : Nat) : Bool := (i == 18) || ((i == 36))
private def pSt_g13_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 18 => (94122, 8258670, 3214764, 852121368)
  | 36 => (438570, 67103520, 24710730, 12132360570)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_41 : checkProfileCanon false 41 13 4 ivs_g13_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_41) (mask := mask_g13_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_18.symm | inr hi => subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_41_18.symm | inr hi => subst hi; exact hst_g13_4_41_36.symm)
    (by decide +kernel)

theorem groupLo_13_4_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 13 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => exact ⟨ivs_g13_4_9, hpr_g13_4_9⟩
  | 10 => exact ⟨ivs_g13_4_10, hpr_g13_4_10⟩
  | 11 => exact ⟨ivs_g13_4_11, hpr_g13_4_11⟩
  | 12 => exact ⟨ivs_g13_4_12, hpr_g13_4_12⟩
  | 13 => exact ⟨ivs_g13_4_13, hpr_g13_4_13⟩
  | 14 => exact ⟨ivs_g13_4_14, hpr_g13_4_14⟩
  | 15 => exact ⟨ivs_g13_4_15, hpr_g13_4_15⟩
  | 16 => exact ⟨ivs_g13_4_16, hpr_g13_4_16⟩
  | 17 => exact ⟨ivs_g13_4_17, hpr_g13_4_17⟩
  | 18 => exact ⟨ivs_g13_4_18, hpr_g13_4_18⟩
  | 19 => exact ⟨ivs_g13_4_19, hpr_g13_4_19⟩
  | 20 => exact ⟨ivs_g13_4_20, hpr_g13_4_20⟩
  | 21 => exact ⟨ivs_g13_4_21, hpr_g13_4_21⟩
  | 22 => exact ⟨ivs_g13_4_22, hpr_g13_4_22⟩
  | 23 => exact ⟨ivs_g13_4_23, hpr_g13_4_23⟩
  | 24 => exact ⟨ivs_g13_4_24, hpr_g13_4_24⟩
  | 25 => exact ⟨ivs_g13_4_25, hpr_g13_4_25⟩
  | 26 => exact ⟨ivs_g13_4_26, hpr_g13_4_26⟩
  | 27 => exact ⟨ivs_g13_4_27, hpr_g13_4_27⟩
  | 28 => exact ⟨ivs_g13_4_28, hpr_g13_4_28⟩
  | 29 => exact ⟨ivs_g13_4_29, hpr_g13_4_29⟩
  | 30 => exact ⟨ivs_g13_4_30, hpr_g13_4_30⟩
  | 31 => exact ⟨ivs_g13_4_31, hpr_g13_4_31⟩
  | 32 => exact ⟨ivs_g13_4_32, hpr_g13_4_32⟩
  | 33 => exact ⟨ivs_g13_4_33, hpr_g13_4_33⟩
  | 34 => exact ⟨ivs_g13_4_34, hpr_g13_4_34⟩
  | 35 => exact ⟨ivs_g13_4_35, hpr_g13_4_35⟩
  | 36 => exact ⟨ivs_g13_4_36, hpr_g13_4_36⟩
  | 37 => exact ⟨ivs_g13_4_37, hpr_g13_4_37⟩
  | 38 => exact ⟨ivs_g13_4_38, hpr_g13_4_38⟩
  | 39 => exact ⟨ivs_g13_4_39, hpr_g13_4_39⟩
  | 40 => exact ⟨ivs_g13_4_40, hpr_g13_4_40⟩
  | 41 => exact ⟨ivs_g13_4_41, hpr_g13_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
