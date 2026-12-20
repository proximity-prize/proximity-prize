import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup2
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

private abbrev pB_g13_4_0 := baseRank_87_43
private abbrev pT_g13_4_0 := tailRank_87_43
private theorem hpT_g13_4_0 : buildWUTables 87 43 = (pB_g13_4_0, pT_g13_4_0) := rank_eq_87_43
private abbrev pB_g13_4_2 := baseRank_80_39
private abbrev pT_g13_4_2 := tailRank_80_39
private theorem hpT_g13_4_2 : buildWUTables 80 39 = (pB_g13_4_2, pT_g13_4_2) := rank_eq_80_39
private abbrev pB_g13_4_11 := baseRank_75_39
private abbrev pT_g13_4_11 := tailRank_75_39
private theorem hpT_g13_4_11 : buildWUTables 75 39 = (pB_g13_4_11, pT_g13_4_11) := rank_eq_75_39
private abbrev pB_g13_4_1 := baseRank_58_27
private abbrev pT_g13_4_1 := tailRank_58_27
private theorem hpT_g13_4_1 : buildWUTables 58 27 = (pB_g13_4_1, pT_g13_4_1) := rank_eq_58_27
private abbrev pB_g13_4_14 := baseRank_66_32
private abbrev pT_g13_4_14 := tailRank_66_32
private theorem hpT_g13_4_14 : buildWUTables 66 32 = (pB_g13_4_14, pT_g13_4_14) := rank_eq_66_32
private def pTbl_g13_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 1 => (pB_g13_4_1, pT_g13_4_1)
  | 14 => (pB_g13_4_14, pT_g13_4_14)
  | 0 => (pB_g13_4_0, pT_g13_4_0)
  | 2 => (pB_g13_4_2, pT_g13_4_2)
  | 11 => (pB_g13_4_11, pT_g13_4_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_4_9_0 : statsWU 296 87 43 = (501930, 84876000, 28375050, 17122942650) := groupStats_296_87_43
private theorem hst_g13_4_9_11 : statsWU 275 75 39 = (353457, 55044691, 17248010, 10291204859) := groupStats_275_75_39
private def ivs_g13_4_9 : List AQInterval := [⟨0, 261, 3, 1153626, 2241364, 47195359120, 46617474407, 0⟩, ⟨0, 259, 3, 2241365, 2362538, 0, 0, 0⟩, ⟨11, 237, 2, 2362539, 3291362, 60345334374, 60069102171, 0⟩, ⟨11, 236, 2, 3291363, 3387793, 17091370545, 16838084148, 0⟩, ⟨11, 251, 2, 3387794, 4589523, 0, 0, 0⟩, ⟨11, 212, 1, 4589524, 6000000, 0, 0, 0⟩]
private def mask_g13_4_9 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501930, 84876000, 28375050, 17122942650)
  | 11 => (353457, 55044691, 17248010, 10291204859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_9 : checkProfileCanon false 9 13 4 ivs_g13_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_9) (mask := mask_g13_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_9_0.symm | inr hi => subst hi; exact hst_g13_4_9_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_10_0 : statsWU 295 87 43 = (499950, 84289920, 28260540, 16949462970) := groupStats_295_87_43
private theorem hst_g13_4_10_2 : statsWU 290 80 39 = (421680, 69341860, 21943620, 13675466140) := groupStats_290_80_39
private theorem hst_g13_4_10_11 : statsWU 274 75 39 = (351975, 54637141, 17174157, 10179128609) := groupStats_274_75_39
private def ivs_g13_4_10 : List AQInterval := [⟨0, 261, 3, 1284697, 2412954, 0, 0, 0⟩, ⟨0, 262, 3, 2412955, 2440810, 0, 0, 0⟩, ⟨11, 238, 2, 2440811, 3416723, 50545338366, 50272636287, 0⟩, ⟨11, 238, 2, 3416724, 3578030, 8199370545, 7947849210, 0⟩, ⟨2, 263, 2, 3578031, 4876756, 0, 0, 0⟩, ⟨2, 281, 2, 4876757, 6000000, 0, 0, 0⟩]
private def mask_g13_4_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499950, 84289920, 28260540, 16949462970)
  | 2 => (421680, 69341860, 21943620, 13675466140)
  | 11 => (351975, 54637141, 17174157, 10179128609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_10 : checkProfileCanon false 10 13 4 ivs_g13_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_10) (mask := mask_g13_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_10_2.symm | inr hi => subst hi; exact hst_g13_4_10_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_11_0 : statsWU 294 87 43 = (497970, 83705820, 28146030, 16777153470) := groupStats_294_87_43
private theorem hst_g13_4_11_2 : statsWU 289 80 39 = (420000, 68854660, 21854320, 13534178140) := groupStats_289_80_39
private theorem hst_g13_4_11_11 : statsWU 273 75 39 = (350493, 54231073, 17100304, 10067865977) := groupStats_273_75_39
private def ivs_g13_4_11 : List AQInterval := [⟨0, 265, 3, 1415768, 2464998, 0, 0, 0⟩, ⟨11, 238, 2, 2464999, 3401874, 50545338366, 50272636287, 0⟩, ⟨11, 239, 2, 3401875, 3662542, 0, 0, 0⟩, ⟨2, 263, 2, 3662543, 4836270, 0, 0, 0⟩, ⟨2, 282, 2, 4836271, 5997195, 0, 0, 0⟩, ⟨2, 283, 2, 5997196, 6000000, 0, 0, 0⟩]
private def mask_g13_4_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497970, 83705820, 28146030, 16777153470)
  | 2 => (420000, 68854660, 21854320, 13534178140)
  | 11 => (350493, 54231073, 17100304, 10067865977)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_11 : checkProfileCanon false 11 13 4 ivs_g13_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_11) (mask := mask_g13_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_11_2.symm | inr hi => subst hi; exact hst_g13_4_11_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_12_0 : statsWU 293 87 43 = (495990, 83123700, 28031520, 16606010190) := groupStats_293_87_43
private theorem hst_g13_4_12_11 : statsWU 272 75 39 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_39
private def ivs_g13_4_12 : List AQInterval := [⟨0, 264, 3, 1546839, 2434523, 0, 0, 0⟩, ⟨11, 237, 2, 2434524, 3314269, 49653342366, 49382405349, 0⟩, ⟨11, 238, 2, 3314270, 3540339, 0, 0, 0⟩, ⟨11, 254, 2, 3540340, 4722230, 0, 0, 0⟩, ⟨11, 220, 1, 4722231, 6000000, 0, 0, 0⟩]
private def mask_g13_4_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495990, 83123700, 28031520, 16606010190)
  | 11 => (349011, 53826487, 17026451, 9957413999)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_12 : checkProfileCanon false 12 13 4 ivs_g13_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_12) (mask := mask_g13_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_12_0.symm | inr hi => subst hi; exact hst_g13_4_12_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_13_0 : statsWU 292 87 43 = (494010, 82543560, 27917010, 16436029170) := groupStats_292_87_43
private theorem hst_g13_4_13_11 : statsWU 271 75 39 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_39
private def ivs_g13_4_13 : List AQInterval := [⟨0, 264, 3, 1677910, 2402413, 0, 0, 0⟩, ⟨11, 236, 2, 2402414, 3219588, 48777346374, 48508174419, 0⟩, ⟨11, 237, 2, 3219589, 3418355, 7393374588, 7143618315, 0⟩, ⟨11, 252, 2, 3418356, 4600854, 0, 0, 0⟩, ⟨11, 225, 1, 4600855, 6000000, 0, 0, 0⟩]
private def mask_g13_4_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494010, 82543560, 27917010, 16436029170)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_13 : checkProfileCanon false 13 13 4 ivs_g13_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_13) (mask := mask_g13_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_13_0.symm | inr hi => subst hi; exact hst_g13_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_14_0 : statsWU 291 87 43 = (492030, 81965400, 27802500, 16267206450) := groupStats_291_87_43
private theorem hst_g13_4_14_11 : statsWU 270 75 39 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_39
private def ivs_g13_4_14 : List AQInterval := [⟨0, 263, 3, 1808981, 2369126, 0, 0, 0⟩, ⟨11, 235, 2, 2369127, 3057601, 58545342366, 58272640287, 0⟩, ⟨11, 236, 2, 3057602, 3290166, 17091370545, 16838084148, 0⟩, ⟨11, 248, 2, 3290167, 4340692, 0, 0, 0⟩, ⟨0, 276, 2, 4340693, 5661479, 0, 0, 0⟩, ⟨0, 277, 2, 5661480, 5735116, 0, 0, 0⟩, ⟨0, 281, 2, 5735117, 6000000, 0, 0, 0⟩]
private def mask_g13_4_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492030, 81965400, 27802500, 16267206450)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_14 : checkProfileCanon false 14 13 4 ivs_g13_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_14) (mask := mask_g13_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_14_0.symm | inr hi => subst hi; exact hst_g13_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_15_0 : statsWU 290 87 43 = (490050, 81389220, 27687990, 16099538070) := groupStats_290_87_43
private theorem hst_g13_4_15_11 : statsWU 269 75 39 = (344565, 52621621, 16804892, 9630892349) := groupStats_269_75_39
private def ivs_g13_4_15 : List AQInterval := [⟨0, 263, 3, 1940052, 2335427, 0, 0, 0⟩, ⟨11, 235, 2, 2335428, 2956071, 69235334374, 68957337506, 0⟩, ⟨11, 236, 2, 2956072, 3266262, 17091370545, 16838084148, 0⟩, ⟨11, 247, 2, 3266263, 4259968, 0, 0, 0⟩, ⟨0, 274, 2, 4259969, 5485404, 0, 0, 0⟩, ⟨0, 282, 2, 5485405, 6000000, 0, 0, 0⟩]
private def mask_g13_4_15 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490050, 81389220, 27687990, 16099538070)
  | 11 => (344565, 52621621, 16804892, 9630892349)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_15 : checkProfileCanon false 15 13 4 ivs_g13_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_15) (mask := mask_g13_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_15_0.symm | inr hi => subst hi; exact hst_g13_4_15_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_16_0 : statsWU 289 87 43 = (488070, 80815020, 27573480, 15933020070) := groupStats_289_87_43
private theorem hst_g13_4_16_2 : statsWU 284 80 39 = (411600, 66443860, 21407820, 12842261740) := groupStats_284_80_39
private theorem hst_g13_4_16_11 : statsWU 268 75 39 = (343083, 52222963, 16731039, 9523653347) := groupStats_268_75_39
private def ivs_g13_4_16 : List AQInterval := [⟨0, 266, 3, 2071123, 2330415, 0, 0, 0⟩, ⟨11, 234, 2, 2330416, 2848533, 68327338366, 68051106560, 0⟩, ⟨11, 235, 2, 2848534, 3124499, 26795366505, 26538549984, 0⟩, ⟨11, 246, 2, 3124500, 4175693, 0, 0, 0⟩, ⟨2, 271, 2, 4175694, 5324703, 0, 0, 0⟩, ⟨2, 236, 1, 5324704, 6000000, 0, 0, 0⟩]
private def mask_g13_4_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (488070, 80815020, 27573480, 15933020070)
  | 2 => (411600, 66443860, 21407820, 12842261740)
  | 11 => (343083, 52222963, 16731039, 9523653347)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_16 : checkProfileCanon false 16 13 4 ivs_g13_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_16) (mask := mask_g13_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_16_2.symm | inr hi => subst hi; exact hst_g13_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_17_0 : statsWU 288 87 43 = (486090, 80242800, 27458970, 15767648490) := groupStats_288_87_43
private theorem hst_g13_4_17_2 : statsWU 283 80 39 = (409920, 65966740, 21318520, 12706759660) := groupStats_283_80_39
private theorem hst_g13_4_17_14 : statsWU 257 66 32 = (259875, 37570610, 11164945, 6552965650) := groupStats_257_66_32
private def ivs_g13_4_17 : List AQInterval := [⟨0, 268, 3, 2202194, 2348548, 0, 0, 0⟩, ⟨14, 236, 2, 2348549, 3793203, 0, 0, 0⟩, ⟨2, 265, 2, 3793204, 4910402, 0, 0, 0⟩, ⟨2, 282, 2, 4910403, 5821374, 0, 0, 0⟩, ⟨2, 252, 1, 5821375, 6000000, 0, 0, 0⟩]
private def mask_g13_4_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || (((i == 14))))
private def pSt_g13_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (486090, 80242800, 27458970, 15767648490)
  | 2 => (409920, 65966740, 21318520, 12706759660)
  | 14 => (259875, 37570610, 11164945, 6552965650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_17 : checkProfileCanon false 17 13 4 ivs_g13_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_17) (mask := mask_g13_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_17_2.symm | inr hi => subst hi; exact hst_g13_4_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_18_0 : statsWU 287 87 43 = (484110, 79672560, 27344460, 15603419370) := groupStats_287_87_43
private theorem hst_g13_4_18_11 : statsWU 266 75 39 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_39
private def ivs_g13_4_18 : List AQInterval := [⟨11, 237, 2, 2333265, 3023047, 70997326418, 70715821261, 0⟩, ⟨11, 238, 2, 3023048, 3417361, 18723362469, 18466545948, 0⟩, ⟨11, 248, 2, 3417362, 4287421, 0, 0, 0⟩, ⟨0, 276, 2, 4287422, 5424116, 66933491307, 66564436137, 0⟩, ⟨0, 274, 2, 5424117, 5451290, 0, 0, 0⟩, ⟨0, 282, 2, 5451291, 6000000, 0, 0, 0⟩]
private def mask_g13_4_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (484110, 79672560, 27344460, 15603419370)
  | 11 => (340119, 51430093, 16583333, 9311559881)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_18 : checkProfileCanon false 18 13 4 ivs_g13_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_18) (mask := mask_g13_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_18_0.symm | inr hi => subst hi; exact hst_g13_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_19_0 : statsWU 286 87 43 = (482130, 79104300, 27229950, 15440328750) := groupStats_286_87_43
private theorem hst_g13_4_19_11 : statsWU 265 75 39 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_39
private def ivs_g13_4_19 : List AQInterval := [⟨11, 239, 2, 2464336, 3332423, 51433334374, 51158871203, 0⟩, ⟨11, 242, 2, 3332424, 3809775, 0, 0, 0⟩, ⟨11, 255, 2, 3809776, 4677909, 0, 0, 0⟩, ⟨0, 281, 2, 4677910, 5929398, 0, 0, 0⟩, ⟨0, 283, 2, 5929399, 6000000, 0, 0, 0⟩]
private def mask_g13_4_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (482130, 79104300, 27229950, 15440328750)
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_19 : checkProfileCanon false 19 13 4 ivs_g13_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_19) (mask := mask_g13_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_19_0.symm | inr hi => subst hi; exact hst_g13_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_20_0 : statsWU 285 87 43 = (480150, 78538020, 27115440, 15278372670) := groupStats_285_87_43
private theorem hst_g13_4_20_2 : statsWU 280 80 39 = (404880, 64545460, 21050620, 12305955340) := groupStats_280_80_39
private theorem hst_g13_4_20_11 : statsWU 264 75 39 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_39
private def ivs_g13_4_20 : List AQInterval := [⟨11, 243, 2, 2595407, 3646398, 44363326418, 44087108110, 0⟩, ⟨11, 244, 2, 3646399, 3962914, 0, 0, 0⟩, ⟨2, 265, 2, 3962915, 4873143, 0, 0, 0⟩, ⟨0, 283, 2, 4873144, 6000000, 0, 0, 0⟩]
private def mask_g13_4_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (480150, 78538020, 27115440, 15278372670)
  | 2 => (404880, 64545460, 21050620, 12305955340)
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_20 : checkProfileCanon false 20 13 4 ivs_g13_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_20) (mask := mask_g13_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_20_2.symm | inr hi => subst hi; exact hst_g13_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_21_0 : statsWU 284 87 43 = (478170, 77973720, 27000930, 15117547170) := groupStats_284_87_43
private theorem hst_g13_4_21_2 : statsWU 279 80 39 = (403200, 64075060, 20961320, 12174243340) := groupStats_279_80_39
private theorem hst_g13_4_21_11 : statsWU 263 75 39 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_39
private def ivs_g13_4_21 : List AQInterval := [⟨11, 247, 2, 2726478, 3807768, 47995310635, 47712105524, 0⟩, ⟨11, 246, 2, 3807769, 4102390, 0, 0, 0⟩, ⟨2, 267, 2, 4102391, 5005949, 0, 0, 0⟩, ⟨0, 283, 2, 5005950, 6000000, 0, 0, 0⟩]
private def mask_g13_4_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (478170, 77973720, 27000930, 15117547170)
  | 2 => (403200, 64075060, 20961320, 12174243340)
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_21 : checkProfileCanon false 21 13 4 ivs_g13_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_21) (mask := mask_g13_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_21_2.symm | inr hi => subst hi; exact hst_g13_4_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_22_0 : statsWU 283 87 43 = (476190, 77411400, 26886420, 14957848290) := groupStats_283_87_43
private theorem hst_g13_4_22_2 : statsWU 278 80 39 = (401520, 63606340, 20872020, 12043470460) := groupStats_278_80_39
private theorem hst_g13_4_22_11 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_39
private def ivs_g13_4_22 : List AQInterval := [⟨11, 249, 2, 2857549, 3981798, 39103310635, 38821870586, 0⟩, ⟨11, 248, 2, 3981799, 4228719, 0, 0, 0⟩, ⟨2, 270, 2, 4228720, 5194206, 0, 0, 0⟩, ⟨0, 283, 2, 5194207, 6000000, 0, 0, 0⟩]
private def mask_g13_4_22 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (476190, 77411400, 26886420, 14957848290)
  | 2 => (401520, 63606340, 20872020, 12043470460)
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_22 : checkProfileCanon false 22 13 4 ivs_g13_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_22) (mask := mask_g13_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_22_2.symm | inr hi => subst hi; exact hst_g13_4_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_23_0 : statsWU 282 87 43 = (474210, 76851060, 26771910, 14799272070) := groupStats_282_87_43
private theorem hst_g13_4_23_2 : statsWU 277 80 39 = (399840, 63139300, 20782720, 11913633340) := groupStats_277_80_39
private theorem hst_g13_4_23_11 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_39
private def ivs_g13_4_23 : List AQInterval := [⟨11, 251, 2, 2988620, 4148753, 30211310635, 29931635648, 0⟩, ⟨11, 250, 2, 4148754, 4343847, 0, 0, 0⟩, ⟨2, 274, 2, 4343848, 5378573, 8108006215, 7791867572, 0⟩, ⟨0, 283, 2, 5378574, 6000000, 0, 0, 0⟩]
private def mask_g13_4_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (474210, 76851060, 26771910, 14799272070)
  | 2 => (399840, 63139300, 20782720, 11913633340)
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_23 : checkProfileCanon false 23 13 4 ivs_g13_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_23) (mask := mask_g13_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_4_2.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_4_23_2.symm | inr hi => subst hi; exact hst_g13_4_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_24_0 : statsWU 281 87 43 = (472230, 76292700, 26657400, 14641814550) := groupStats_281_87_43
private theorem hst_g13_4_24_11 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_39
private def ivs_g13_4_24 : List AQInterval := [⟨11, 253, 2, 3119691, 4309196, 21319310635, 21041400710, 0⟩, ⟨11, 252, 2, 4309197, 4446672, 0, 0, 0⟩, ⟨0, 276, 2, 4446673, 5532159, 0, 0, 0⟩, ⟨0, 284, 2, 5532160, 6000000, 0, 0, 0⟩]
private def mask_g13_4_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (472230, 76292700, 26657400, 14641814550)
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_24 : checkProfileCanon false 24 13 4 ivs_g13_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_24) (mask := mask_g13_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_24_0.symm | inr hi => subst hi; exact hst_g13_4_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_25_0 : statsWU 280 87 43 = (470250, 75736320, 26542890, 14485471770) := groupStats_280_87_43
private theorem hst_g13_4_25_11 : statsWU 259 75 39 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_39
private def ivs_g13_4_25 : List AQInterval := [⟨11, 251, 2, 3250762, 4371951, 0, 0, 0⟩, ⟨11, 254, 2, 4371952, 4535391, 0, 0, 0⟩, ⟨0, 278, 2, 4535392, 5606967, 23151101395, 22791482915, 0⟩, ⟨0, 278, 2, 5606968, 5665532, 0, 0, 0⟩, ⟨0, 284, 2, 5665533, 6000000, 0, 0, 0⟩]
private def mask_g13_4_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (470250, 75736320, 26542890, 14485471770)
  | 11 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_25 : checkProfileCanon false 25 13 4 ivs_g13_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_25) (mask := mask_g13_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_25_0.symm | inr hi => subst hi; exact hst_g13_4_25_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_26_0 : statsWU 279 87 43 = (468270, 75181920, 26428380, 14330239770) := groupStats_279_87_43
private theorem hst_g13_4_26_11 : statsWU 258 75 39 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_39
private def ivs_g13_4_26 : List AQInterval := [⟨11, 255, 2, 3381833, 4561669, 0, 0, 0⟩, ⟨11, 256, 2, 4561670, 4602104, 0, 0, 0⟩, ⟨0, 278, 2, 4602105, 5653554, 0, 0, 0⟩, ⟨0, 284, 2, 5653555, 6000000, 0, 0, 0⟩]
private def mask_g13_4_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (468270, 75181920, 26428380, 14330239770)
  | 11 => (328263, 48317893, 15992509, 8494545137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_26 : checkProfileCanon false 26 13 4 ivs_g13_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_26) (mask := mask_g13_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_26_0.symm | inr hi => subst hi; exact hst_g13_4_26_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_27_0 : statsWU 278 87 43 = (466290, 74629500, 26313870, 14176114590) := groupStats_278_87_43
private theorem hst_g13_4_27_11 : statsWU 257 75 39 = (326781, 47935537, 15918656, 8395897289) := groupStats_257_75_39
private def ivs_g13_4_27 : List AQInterval := [⟨11, 258, 2, 3512904, 4642449, 0, 0, 0⟩, ⟨0, 279, 2, 4642450, 5710215, 0, 0, 0⟩, ⟨0, 280, 2, 5710216, 5775256, 0, 0, 0⟩, ⟨0, 284, 2, 5775257, 6000000, 0, 0, 0⟩]
private def mask_g13_4_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (466290, 74629500, 26313870, 14176114590)
  | 11 => (326781, 47935537, 15918656, 8395897289)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_27 : checkProfileCanon false 27 13 4 ivs_g13_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_27) (mask := mask_g13_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_11.symm)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_27_0.symm | inr hi => subst hi; exact hst_g13_4_27_11.symm)
    (by decide +kernel)

private theorem hst_g13_4_28_0 : statsWU 277 87 43 = (464310, 74079060, 26199360, 14023092270) := groupStats_277_87_43
private theorem hst_g13_4_28_2 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private def ivs_g13_4_28 : List AQInterval := [⟨2, 267, 2, 3643975, 4725726, 54037610607, 53717517447, 0⟩, ⟨2, 268, 2, 4725727, 4980972, 0, 0, 0⟩, ⟨0, 282, 2, 4980973, 5887221, 0, 0, 0⟩, ⟨0, 284, 2, 5887222, 6000000, 0, 0, 0⟩]
private def mask_g13_4_28 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (464310, 74079060, 26199360, 14023092270)
  | 2 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_28 : checkProfileCanon false 28 13 4 ivs_g13_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_28) (mask := mask_g13_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_28_0.symm | inr hi => subst hi; exact hst_g13_4_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_29_0 : statsWU 276 87 43 = (462330, 73530600, 26084850, 13871168850) := groupStats_276_87_43
private theorem hst_g13_4_29_2 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private def ivs_g13_4_29 : List AQInterval := [⟨2, 271, 2, 3775046, 4863349, 61493593112, 61165629427, 0⟩, ⟨2, 270, 2, 4863350, 5100203, 0, 0, 0⟩, ⟨0, 285, 2, 5100204, 6000000, 0, 0, 0⟩]
private def mask_g13_4_29 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (462330, 73530600, 26084850, 13871168850)
  | 2 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_29 : checkProfileCanon false 29 13 4 ivs_g13_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_29) (mask := mask_g13_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_29_0.symm | inr hi => subst hi; exact hst_g13_4_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_30_0 : statsWU 275 87 43 = (460350, 72984120, 25970340, 13720340370) := groupStats_275_87_43
private theorem hst_g13_4_30_2 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private def ivs_g13_4_30 : List AQInterval := [⟨2, 273, 2, 3906117, 5026293, 45365593112, 45039630307, 0⟩, ⟨2, 272, 2, 5026294, 5203313, 0, 0, 0⟩, ⟨0, 285, 2, 5203314, 6000000, 0, 0, 0⟩]
private def mask_g13_4_30 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (460350, 72984120, 25970340, 13720340370)
  | 2 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_30 : checkProfileCanon false 30 13 4 ivs_g13_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_30) (mask := mask_g13_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_2.symm)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_30_0.symm | inr hi => subst hi; exact hst_g13_4_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_4_31_0 : statsWU 274 87 43 = (458370, 72439620, 25855830, 13570602870) := groupStats_274_87_43
private def ivs_g13_4_31 : List AQInterval := [⟨0, 273, 2, 4037188, 4751159, 128651876284, 128269200044, 0⟩, ⟨0, 273, 2, 4751160, 5184240, 0, 0, 0⟩, ⟨0, 285, 2, 5184241, 6000000, 0, 0, 0⟩]
private def mask_g13_4_31 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (458370, 72439620, 25855830, 13570602870)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_31 : checkProfileCanon false 31 13 4 ivs_g13_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_31) (mask := mask_g13_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_31_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_32_0 : statsWU 273 87 43 = (456390, 71897100, 25741320, 13421952390) := groupStats_273_87_43
private def ivs_g13_4_32 : List AQInterval := [⟨0, 276, 2, 4168259, 5134791, 88757481276, 88381736259, 0⟩, ⟨0, 277, 2, 5134792, 5498652, 0, 0, 0⟩, ⟨0, 285, 2, 5498653, 6000000, 0, 0, 0⟩]
private def mask_g13_4_32 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (456390, 71897100, 25741320, 13421952390)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_32 : checkProfileCanon false 32 13 4 ivs_g13_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_32) (mask := mask_g13_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_32_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_33_0 : statsWU 272 87 43 = (454410, 71356560, 25626810, 13274384970) := groupStats_272_87_43
private def ivs_g13_4_33 : List AQInterval := [⟨0, 279, 2, 4299330, 5366092, 72235876284, 71860199154, 0⟩, ⟨0, 279, 2, 5366093, 5629332, 0, 0, 0⟩, ⟨0, 286, 2, 5629333, 6000000, 0, 0, 0⟩]
private def mask_g13_4_33 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (454410, 71356560, 25626810, 13274384970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_33 : checkProfileCanon false 33 13 4 ivs_g13_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_33) (mask := mask_g13_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_33_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_34_0 : statsWU 271 87 43 = (452430, 70818000, 25512300, 13127896650) := groupStats_271_87_43
private def ivs_g13_4_34 : List AQInterval := [⟨0, 281, 2, 4430401, 5543136, 53227876284, 52854557334, 0⟩, ⟨0, 281, 2, 5543137, 5744201, 0, 0, 0⟩, ⟨0, 286, 2, 5744202, 6000000, 0, 0, 0⟩]
private def mask_g13_4_34 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (452430, 70818000, 25512300, 13127896650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_34 : checkProfileCanon false 34 13 4 ivs_g13_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_34) (mask := mask_g13_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_34_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_35_0 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_43
private def ivs_g13_4_35 : List AQInterval := [⟨0, 283, 2, 4561472, 5714509, 34219876284, 33848915514, 0⟩, ⟨0, 284, 2, 5714510, 5904237, 0, 0, 0⟩, ⟨0, 286, 2, 5904238, 6000000, 0, 0, 0⟩]
private def mask_g13_4_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_35 : checkProfileCanon false 35 13 4 ivs_g13_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_35) (mask := mask_g13_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_36_0 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_43
private def ivs_g13_4_36 : List AQInterval := [⟨0, 283, 2, 4692543, 5831972, 0, 0, 0⟩, ⟨0, 285, 2, 5831973, 5941132, 0, 0, 0⟩, ⟨0, 287, 2, 5941133, 6000000, 0, 0, 0⟩]
private def mask_g13_4_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_36 : checkProfileCanon false 36 13 4 ivs_g13_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_36) (mask := mask_g13_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_37_0 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_43
private def ivs_g13_4_37 : List AQInterval := [⟨0, 287, 2, 4823614, 6000000, 0, 0, 0⟩]
private def mask_g13_4_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_37 : checkProfileCanon false 37 13 4 ivs_g13_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_37) (mask := mask_g13_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_38_0 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_43
private def ivs_g13_4_38 : List AQInterval := [⟨0, 287, 2, 4954685, 5997837, 0, 0, 0⟩, ⟨0, 288, 2, 5997838, 6000000, 0, 0, 0⟩]
private def mask_g13_4_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_38 : checkProfileCanon false 38 13 4 ivs_g13_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_38) (mask := mask_g13_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_39_0 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_43
private def ivs_g13_4_39 : List AQInterval := [⟨0, 288, 2, 5085756, 6000000, 0, 0, 0⟩]
private def mask_g13_4_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_39 : checkProfileCanon false 39 13 4 ivs_g13_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_39) (mask := mask_g13_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_40_0 : statsWU 265 87 43 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_43
private def ivs_g13_4_40 : List AQInterval := [⟨0, 289, 2, 5216827, 6000000, 0, 0, 0⟩]
private def mask_g13_4_40 (i : Nat) : Bool := (i == 0)
private def pSt_g13_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_40 : checkProfileCanon false 40 13 4 ivs_g13_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_40) (mask := mask_g13_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_0.symm)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_40_0.symm)
    (by decide +kernel)

private theorem hst_g13_4_41_0 : statsWU 264 87 43 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_43
private theorem hst_g13_4_41_1 : statsWU 169 58 27 = (126336, 12439840, 4719218, 1443672608) := groupStats_169_58_27
private def ivs_g13_4_41 : List AQInterval := [⟨0, 290, 2, 5347898, 5995195, 0, 0, 0⟩, ⟨1, 184, 1, 5995196, 6000000, 22819048584, 22756105425, 0⟩]
private def mask_g13_4_41 (i : Nat) : Bool := (i == 0) || (((i == 1)))
private def pSt_g13_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | 1 => (126336, 12439840, 4719218, 1443672608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_41 : checkProfileCanon false 41 13 4 ivs_g13_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_41) (mask := mask_g13_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_0.symm | inr hi => subst hi; exact hpT_g13_4_1.symm)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_41_0.symm | inr hi => subst hi; exact hst_g13_4_41_1.symm)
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
