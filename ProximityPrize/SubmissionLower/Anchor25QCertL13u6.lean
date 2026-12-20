import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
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

private abbrev pB_g13_6_0 := baseRank_87_41
private abbrev pT_g13_6_0 := tailRank_87_41
private theorem hpT_g13_6_0 : buildWUTables 87 41 = (pB_g13_6_0, pT_g13_6_0) := rank_eq_87_41
private abbrev pB_g13_6_1 := baseRank_58_25
private abbrev pT_g13_6_1 := tailRank_58_25
private theorem hpT_g13_6_1 : buildWUTables 58 25 = (pB_g13_6_1, pT_g13_6_1) := rank_eq_58_25
private abbrev pB_g13_6_2 := baseRank_80_37
private abbrev pT_g13_6_2 := tailRank_80_37
private theorem hpT_g13_6_2 : buildWUTables 80 37 = (pB_g13_6_2, pT_g13_6_2) := rank_eq_80_37
private abbrev pB_g13_6_11 := baseRank_75_37
private abbrev pT_g13_6_11 := tailRank_75_37
private theorem hpT_g13_6_11 : buildWUTables 75 37 = (pB_g13_6_11, pT_g13_6_11) := rank_eq_75_37
private abbrev pB_g13_6_14 := baseRank_66_30
private abbrev pT_g13_6_14 := tailRank_66_30
private theorem hpT_g13_6_14 : buildWUTables 66 30 = (pB_g13_6_14, pT_g13_6_14) := rank_eq_66_30
private def pTbl_g13_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_6_0, pT_g13_6_0)
  | 1 => (pB_g13_6_1, pT_g13_6_1)
  | 2 => (pB_g13_6_2, pT_g13_6_2)
  | 11 => (pB_g13_6_11, pT_g13_6_11)
  | 14 => (pB_g13_6_14, pT_g13_6_14)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_6_7_0 : statsWU 298 87 41 = (504357, 85792343, 28472493, 17420393725) := groupStats_298_87_41
private theorem hst_g13_6_7_11 : statsWU 277 75 37 = (356421, 55864237, 17395716, 10517810069) := groupStats_277_75_37
private def ivs_g13_6_7 : List AQInterval := [⟨0, 255, 3, 891484, 1931073, 83598559120, 83016158135, 0⟩, ⟨0, 255, 3, 1931074, 2196384, 0, 0, 0⟩, ⟨11, 232, 2, 2196385, 2877107, 66561346374, 66288644295, 0⟩, ⟨11, 232, 2, 2877108, 2980293, 34875370545, 34618554024, 0⟩, ⟨11, 245, 2, 2980294, 4223905, 0, 0, 0⟩, ⟨11, 210, 1, 4223906, 6000000, 0, 0, 0⟩]
private def mask_g13_6_7 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504357, 85792343, 28472493, 17420393725)
  | 11 => (356421, 55864237, 17395716, 10517810069)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_7 : checkProfileCanon false 7 13 6 ivs_g13_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_7) (mask := mask_g13_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_7_0.symm | inr hi => subst hi; exact hst_g13_6_7_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_8_0 : statsWU 297 87 41 = (502383, 85204091, 28358498, 17245094629) := groupStats_297_87_41
private theorem hst_g13_6_8_11 : statsWU 276 75 37 = (354939, 55453723, 17321863, 10404097691) := groupStats_276_75_37
private def ivs_g13_6_8 : List AQInterval := [⟨0, 258, 3, 1022555, 2084158, 58331359120, 57752092847, 0⟩, ⟨0, 257, 3, 2084159, 2262026, 0, 0, 0⟩, ⟨11, 235, 2, 2262027, 3164253, 58545342366, 58272640287, 0⟩, ⟨11, 235, 2, 3164254, 3291473, 26795366505, 26538549984, 0⟩, ⟨11, 248, 2, 3291474, 4412783, 0, 0, 0⟩, ⟨11, 211, 1, 4412784, 6000000, 0, 0, 0⟩]
private def mask_g13_6_8 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502383, 85204091, 28358498, 17245094629)
  | 11 => (354939, 55453723, 17321863, 10404097691)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_8 : checkProfileCanon false 8 13 6 ivs_g13_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_8) (mask := mask_g13_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_8_0.symm | inr hi => subst hi; exact hst_g13_6_8_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_9_0 : statsWU 296 87 41 = (500409, 84617813, 28244503, 17070970063) := groupStats_296_87_41
private theorem hst_g13_6_9_2 : statsWU 291 80 37 = (421344, 69497098, 21874928, 13751843446) := groupStats_291_80_37
private theorem hst_g13_6_9_11 : statsWU 275 75 37 = (353457, 55044691, 17248010, 10291204859) := groupStats_275_75_37
private def ivs_g13_6_9 : List AQInterval := [⟨0, 258, 3, 1153626, 2283724, 0, 0, 0⟩, ⟨0, 260, 3, 2283725, 2343717, 0, 0, 0⟩, ⟨11, 237, 2, 2343718, 3291362, 60345334374, 60069102171, 0⟩, ⟨11, 237, 2, 3291363, 3486794, 0, 0, 0⟩, ⟨2, 261, 2, 3486795, 4712134, 0, 0, 0⟩, ⟨2, 282, 2, 4712135, 6000000, 0, 0, 0⟩]
private def mask_g13_6_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500409, 84617813, 28244503, 17070970063)
  | 2 => (421344, 69497098, 21874928, 13751843446)
  | 11 => (353457, 55044691, 17248010, 10291204859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_9 : checkProfileCanon false 9 13 6 ivs_g13_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_9) (mask := mask_g13_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_9_2.symm | inr hi => subst hi; exact hst_g13_6_9_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_10_0 : statsWU 295 87 41 = (498435, 84033509, 28130508, 16898016079) := groupStats_295_87_41
private theorem hst_g13_6_10_11 : statsWU 274 75 37 = (351975, 54637141, 17174157, 10179128609) := groupStats_274_75_37
private def ivs_g13_6_10 : List AQInterval := [⟨0, 263, 3, 1284697, 2381448, 0, 0, 0⟩, ⟨11, 237, 2, 2381449, 3275796, 60345334374, 60069102171, 0⟩, ⟨11, 237, 2, 3275797, 3477477, 7393374588, 7143618315, 0⟩, ⟨11, 253, 2, 3477478, 4693331, 0, 0, 0⟩, ⟨11, 214, 1, 4693332, 6000000, 0, 0, 0⟩]
private def mask_g13_6_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498435, 84033509, 28130508, 16898016079)
  | 11 => (351975, 54637141, 17174157, 10179128609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_10 : checkProfileCanon false 10 13 6 ivs_g13_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_10) (mask := mask_g13_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_10_0.symm | inr hi => subst hi; exact hst_g13_6_10_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_11_0 : statsWU 294 87 41 = (496461, 83451179, 28016513, 16726228729) := groupStats_294_87_41
private theorem hst_g13_6_11_11 : statsWU 273 75 37 = (350493, 54231073, 17100304, 10067865977) := groupStats_273_75_37
private def ivs_g13_6_11 : List AQInterval := [⟨0, 263, 3, 1415768, 2354926, 0, 0, 0⟩, ⟨11, 236, 2, 2354927, 3189626, 59437338366, 59162871225, 0⟩, ⟨11, 237, 2, 3189627, 3458392, 7393374588, 7143618315, 0⟩, ⟨11, 251, 2, 3458393, 4566302, 0, 0, 0⟩, ⟨11, 218, 1, 4566303, 6000000, 0, 0, 0⟩]
private def mask_g13_6_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496461, 83451179, 28016513, 16726228729)
  | 11 => (350493, 54231073, 17100304, 10067865977)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_11 : checkProfileCanon false 11 13 6 ivs_g13_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_11) (mask := mask_g13_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_11_0.symm | inr hi => subst hi; exact hst_g13_6_11_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_12_0 : statsWU 293 87 41 = (494487, 82870823, 27902518, 16555604065) := groupStats_293_87_41
private theorem hst_g13_6_12_11 : statsWU 272 75 37 = (349011, 53826487, 17026451, 9957413999) := groupStats_272_75_37
private def ivs_g13_6_12 : List AQInterval := [⟨0, 262, 3, 1546839, 2324172, 0, 0, 0⟩, ⟨11, 235, 2, 2324173, 3096619, 58545342366, 58272640287, 0⟩, ⟨11, 236, 2, 3096620, 3332508, 17091370545, 16838084148, 0⟩, ⟨11, 249, 2, 3332509, 4430716, 0, 0, 0⟩, ⟨11, 224, 1, 4430717, 6000000, 0, 0, 0⟩]
private def mask_g13_6_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (494487, 82870823, 27902518, 16555604065)
  | 11 => (349011, 53826487, 17026451, 9957413999)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_12 : checkProfileCanon false 12 13 6 ivs_g13_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_12) (mask := mask_g13_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_12_0.symm | inr hi => subst hi; exact hst_g13_6_12_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_13_0 : statsWU 292 87 41 = (492513, 82292441, 27788523, 16386138139) := groupStats_292_87_41
private theorem hst_g13_6_13_11 : statsWU 271 75 37 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_37
private def ivs_g13_6_13 : List AQInterval := [⟨0, 262, 3, 1677910, 2294397, 0, 0, 0⟩, ⟨11, 233, 2, 2294398, 2900552, 56807350389, 56538178434, 0⟩, ⟨11, 235, 2, 2900553, 3196745, 26795366505, 26538549984, 0⟩, ⟨11, 247, 2, 3196746, 4285771, 0, 0, 0⟩, ⟨11, 228, 1, 4285772, 6000000, 202011674190, 201842228238, 0⟩]
private def mask_g13_6_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (492513, 82292441, 27788523, 16386138139)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_13 : checkProfileCanon false 13 13 6 ivs_g13_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_13) (mask := mask_g13_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_13_0.symm | inr hi => subst hi; exact hst_g13_6_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_14_0 : statsWU 291 87 41 = (490539, 81716033, 27674528, 16217827003) := groupStats_291_87_41
private theorem hst_g13_6_14_2 : statsWU 286 80 37 = (412984, 67081058, 21431563, 13053591166) := groupStats_286_80_37
private theorem hst_g13_6_14_11 : statsWU 270 75 37 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_37
private def ivs_g13_6_14 : List AQInterval := [⟨0, 261, 3, 1808981, 2263159, 0, 0, 0⟩, ⟨11, 233, 2, 2263160, 2722299, 78127334374, 77847572444, 0⟩, ⟨11, 234, 2, 2722300, 3050221, 36507362469, 36247015824, 0⟩, ⟨11, 245, 2, 3050222, 4129918, 0, 0, 0⟩, ⟨2, 272, 2, 4129919, 5342489, 0, 0, 0⟩, ⟨2, 230, 1, 5342490, 6000000, 0, 0, 0⟩]
private def mask_g13_6_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (490539, 81716033, 27674528, 16217827003)
  | 2 => (412984, 67081058, 21431563, 13053591166)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_14 : checkProfileCanon false 14 13 6 ivs_g13_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_14) (mask := mask_g13_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_14_2.symm | inr hi => subst hi; exact hst_g13_6_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_15_0 : statsWU 290 87 41 = (488565, 81141599, 27560533, 16050666709) := groupStats_290_87_41
private theorem hst_g13_6_15_2 : statsWU 285 80 37 = (411312, 66602866, 21342890, 12916828254) := groupStats_285_80_37
private theorem hst_g13_6_15_14 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) := groupStats_259_66_30
private def ivs_g13_6_15 : List AQInterval := [⟨0, 263, 3, 1940052, 2244964, 0, 0, 0⟩, ⟨14, 234, 2, 2244965, 3631020, 0, 0, 0⟩, ⟨2, 266, 2, 3631021, 4761090, 60181606215, 59859007191, 0⟩, ⟨2, 245, 1, 4761091, 6000000, 393567613030, 393365158910, 0⟩]
private def mask_g13_6_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || (((i == 14))))
private def pSt_g13_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (488565, 81141599, 27560533, 16050666709)
  | 2 => (411312, 66602866, 21342890, 12916828254)
  | 14 => (260369, 37902615, 11149274, 6660818255)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_15 : checkProfileCanon false 15 13 6 ivs_g13_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_15) (mask := mask_g13_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_15_2.symm | inr hi => subst hi; exact hst_g13_6_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_16_2 : statsWU 284 80 37 = (409640, 66126346, 21254217, 12781020054) := groupStats_284_80_37
private theorem hst_g13_6_16_14 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) := groupStats_258_66_30
private def ivs_g13_6_16 : List AQInterval := [⟨14, 234, 2, 2071123, 3609245, 0, 0, 0⟩, ⟨2, 265, 2, 3609246, 4699618, 58184810607, 57864202935, 0⟩, ⟨2, 265, 2, 4699619, 4886476, 0, 0, 0⟩, ⟨2, 241, 1, 4886477, 6000000, 364969224157, 364774735445, 0⟩]
private def mask_g13_6_16 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g13_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (409640, 66126346, 21254217, 12781020054)
  | 14 => (259222, 37605542, 11099178, 6583876348)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_16 : checkProfileCanon false 16 13 6 ivs_g13_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_16) (mask := mask_g13_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_16_2.symm | inr hi => subst hi; exact hst_g13_6_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_17_2 : statsWU 283 80 37 = (407968, 65651498, 21165544, 12646163222) := groupStats_283_80_37
private theorem hst_g13_6_17_14 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) := groupStats_257_66_30
private def ivs_g13_6_17 : List AQInterval := [⟨14, 237, 2, 2202194, 3714025, 0, 0, 0⟩, ⟨14, 238, 2, 3714026, 3745974, 0, 0, 0⟩, ⟨2, 265, 2, 3745975, 4874941, 0, 0, 0⟩, ⟨2, 266, 2, 4874942, 4944901, 0, 0, 0⟩, ⟨2, 245, 1, 4944902, 6000000, 379263615248, 379063816264, 0⟩]
private def mask_g13_6_17 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g13_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (407968, 65651498, 21165544, 12646163222)
  | 14 => (258075, 37309616, 11049082, 6507527440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_17 : checkProfileCanon false 17 13 6 ivs_g13_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_17) (mask := mask_g13_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_17_2.symm | inr hi => subst hi; exact hst_g13_6_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_18_0 : statsWU 287 87 41 = (482643, 79430141, 27218548, 15556051399) := groupStats_287_87_41
private theorem hst_g13_6_18_11 : statsWU 266 75 37 = (340119, 51430093, 16583333, 9311559881) := groupStats_266_75_37
private def ivs_g13_6_18 : List AQInterval := [⟨11, 237, 2, 2333265, 3023047, 70997326418, 70715821261, 0⟩, ⟨11, 238, 2, 3023048, 3417361, 18723362469, 18466545948, 0⟩, ⟨11, 248, 2, 3417362, 4287421, 0, 0, 0⟩, ⟨0, 274, 2, 4287422, 5429495, 0, 0, 0⟩, ⟨0, 275, 2, 5429496, 5503278, 0, 0, 0⟩, ⟨0, 283, 2, 5503279, 6000000, 0, 0, 0⟩]
private def mask_g13_6_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (482643, 79430141, 27218548, 15556051399)
  | 11 => (340119, 51430093, 16583333, 9311559881)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_18 : checkProfileCanon false 18 13 6 ivs_g13_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_18) (mask := mask_g13_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_18_0.symm | inr hi => subst hi; exact hst_g13_6_18_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_19_0 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) := groupStats_286_87_41
private theorem hst_g13_6_19_11 : statsWU 265 75 37 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_37
private def ivs_g13_6_19 : List AQInterval := [⟨11, 239, 2, 2464336, 3332423, 51433334374, 51158871203, 0⟩, ⟨11, 242, 2, 3332424, 3809775, 0, 0, 0⟩, ⟨11, 255, 2, 3809776, 4677909, 0, 0, 0⟩, ⟨0, 280, 2, 4677910, 5831766, 0, 0, 0⟩, ⟨0, 283, 2, 5831767, 6000000, 0, 0, 0⟩]
private def mask_g13_6_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (480669, 78863603, 27104553, 15393454993)
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_19 : checkProfileCanon false 19 13 6 ivs_g13_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_19) (mask := mask_g13_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_19_0.symm | inr hi => subst hi; exact hst_g13_6_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_20_0 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) := groupStats_285_87_41
private theorem hst_g13_6_20_2 : statsWU 280 80 37 = (402952, 64236986, 20899525, 12247267494) := groupStats_280_80_37
private theorem hst_g13_6_20_11 : statsWU 264 75 37 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_37
private def ivs_g13_6_20 : List AQInterval := [⟨11, 243, 2, 2595407, 3646398, 44363326418, 44087108110, 0⟩, ⟨11, 244, 2, 3646399, 3962914, 0, 0, 0⟩, ⟨2, 265, 2, 3962915, 4838250, 0, 0, 0⟩, ⟨0, 283, 2, 4838251, 6000000, 0, 0, 0⟩]
private def mask_g13_6_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (478695, 78299039, 26990558, 15231989689)
  | 2 => (402952, 64236986, 20899525, 12247267494)
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_20 : checkProfileCanon false 20 13 6 ivs_g13_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_20) (mask := mask_g13_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_20_2.symm | inr hi => subst hi; exact hst_g13_6_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_21_0 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) := groupStats_284_87_41
private theorem hst_g13_6_21_2 : statsWU 279 80 37 = (401280, 63768826, 20810852, 12116182694) := groupStats_279_80_37
private theorem hst_g13_6_21_11 : statsWU 263 75 37 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_37
private def ivs_g13_6_21 : List AQInterval := [⟨11, 247, 2, 2726478, 3807768, 47995310635, 47712105524, 0⟩, ⟨11, 246, 2, 3807769, 4102390, 0, 0, 0⟩, ⟨2, 268, 2, 4102391, 5026919, 0, 0, 0⟩, ⟨0, 284, 2, 5026920, 6000000, 6856681276, 6491097077, 0⟩]
private def mask_g13_6_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (476721, 77736449, 26876563, 15071651539)
  | 2 => (401280, 63768826, 20810852, 12116182694)
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_21 : checkProfileCanon false 21 13 6 ivs_g13_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_21) (mask := mask_g13_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_21_2.symm | inr hi => subst hi; exact hst_g13_6_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_22_0 : statsWU 283 87 41 = (474747, 77175833, 26762568, 14912436595) := groupStats_283_87_41
private theorem hst_g13_6_22_2 : statsWU 278 80 37 = (399608, 63302338, 20722179, 11986032542) := groupStats_278_80_37
private theorem hst_g13_6_22_11 : statsWU 262 75 37 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_37
private def ivs_g13_6_22 : List AQInterval := [⟨11, 249, 2, 2857549, 3981798, 39103310635, 38821870586, 0⟩, ⟨11, 248, 2, 3981799, 4228719, 0, 0, 0⟩, ⟨2, 272, 2, 4228720, 5248390, 0, 0, 0⟩, ⟨0, 284, 2, 5248391, 6000000, 0, 0, 0⟩]
private def mask_g13_6_22 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g13_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (474747, 77175833, 26762568, 14912436595)
  | 2 => (399608, 63302338, 20722179, 11986032542)
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_22 : checkProfileCanon false 22 13 6 ivs_g13_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_22) (mask := mask_g13_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g13_6_2.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g13_6_22_2.symm | inr hi => subst hi; exact hst_g13_6_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_23_0 : statsWU 282 87 41 = (472773, 76617191, 26648573, 14754340909) := groupStats_282_87_41
private theorem hst_g13_6_23_11 : statsWU 261 75 37 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_37
private def ivs_g13_6_23 : List AQInterval := [⟨11, 251, 2, 2988620, 4148753, 30211310635, 29931635648, 0⟩, ⟨11, 250, 2, 4148754, 4343847, 0, 0, 0⟩, ⟨0, 274, 2, 4343848, 5369047, 0, 0, 0⟩, ⟨0, 284, 2, 5369048, 6000000, 0, 0, 0⟩]
private def mask_g13_6_23 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (472773, 76617191, 26648573, 14754340909)
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_23 : checkProfileCanon false 23 13 6 ivs_g13_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_23) (mask := mask_g13_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_23_0.symm | inr hi => subst hi; exact hst_g13_6_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_24_0 : statsWU 281 87 41 = (470799, 76060523, 26534578, 14597360533) := groupStats_281_87_41
private theorem hst_g13_6_24_11 : statsWU 260 75 37 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_37
private def ivs_g13_6_24 : List AQInterval := [⟨11, 253, 2, 3119691, 4309196, 21319310635, 21041400710, 0⟩, ⟨11, 252, 2, 4309197, 4446672, 0, 0, 0⟩, ⟨0, 276, 2, 4446673, 5504586, 0, 0, 0⟩, ⟨0, 284, 2, 5504587, 6000000, 0, 0, 0⟩]
private def mask_g13_6_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (470799, 76060523, 26534578, 14597360533)
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_24 : checkProfileCanon false 24 13 6 ivs_g13_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_24) (mask := mask_g13_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_24_0.symm | inr hi => subst hi; exact hst_g13_6_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_25_0 : statsWU 280 87 41 = (468825, 75505829, 26420583, 14441491519) := groupStats_280_87_41
private theorem hst_g13_6_25_11 : statsWU 259 75 37 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_37
private def ivs_g13_6_25 : List AQInterval := [⟨11, 251, 2, 3250762, 4371951, 0, 0, 0⟩, ⟨11, 254, 2, 4371952, 4535391, 0, 0, 0⟩, ⟨0, 278, 2, 4535392, 5632042, 0, 0, 0⟩, ⟨0, 284, 2, 5632043, 5997595, 0, 0, 0⟩, ⟨0, 285, 2, 5997596, 6000000, 0, 0, 0⟩]
private def mask_g13_6_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (468825, 75505829, 26420583, 14441491519)
  | 11 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_25 : checkProfileCanon false 25 13 6 ivs_g13_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_25) (mask := mask_g13_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_25_0.symm | inr hi => subst hi; exact hst_g13_6_25_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_26_0 : statsWU 279 87 41 = (466851, 74953109, 26306588, 14286729919) := groupStats_279_87_41
private theorem hst_g13_6_26_11 : statsWU 258 75 37 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_37
private def ivs_g13_6_26 : List AQInterval := [⟨11, 255, 2, 3381833, 4561669, 0, 0, 0⟩, ⟨11, 256, 2, 4561670, 4602104, 0, 0, 0⟩, ⟨0, 279, 2, 4602105, 5686664, 0, 0, 0⟩, ⟨0, 280, 2, 5686665, 5751601, 0, 0, 0⟩, ⟨0, 285, 2, 5751602, 6000000, 0, 0, 0⟩]
private def mask_g13_6_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (466851, 74953109, 26306588, 14286729919)
  | 11 => (328263, 48317893, 15992509, 8494545137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_26 : checkProfileCanon false 26 13 6 ivs_g13_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_26) (mask := mask_g13_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_11.symm)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_26_0.symm | inr hi => subst hi; exact hst_g13_6_26_11.symm)
    (by decide +kernel)

private theorem hst_g13_6_27_0 : statsWU 278 87 41 = (464877, 74402363, 26192593, 14133071785) := groupStats_278_87_41
private theorem hst_g13_6_27_2 : statsWU 273 80 37 = (391248, 60994978, 20278814, 11349184462) := groupStats_273_80_37
private def ivs_g13_6_27 : List AQInterval := [⟨2, 267, 2, 3512904, 4637176, 61512801835, 61188298799, 0⟩, ⟨2, 267, 2, 4637177, 4882466, 0, 0, 0⟩, ⟨0, 281, 2, 4882467, 5802276, 0, 0, 0⟩, ⟨0, 285, 2, 5802277, 6000000, 0, 0, 0⟩]
private def mask_g13_6_27 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (464877, 74402363, 26192593, 14133071785)
  | 2 => (391248, 60994978, 20278814, 11349184462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_27 : checkProfileCanon false 27 13 6 ivs_g13_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_27) (mask := mask_g13_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_27_0.symm | inr hi => subst hi; exact hst_g13_6_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_28_0 : statsWU 277 87 41 = (462903, 73853591, 26078598, 13980513169) := groupStats_277_87_41
private theorem hst_g13_6_28_2 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) := groupStats_272_80_37
private def ivs_g13_6_28 : List AQInterval := [⟨2, 269, 2, 3643975, 4805712, 45461601835, 45139090151, 0⟩, ⟨2, 269, 2, 4805713, 4995078, 0, 0, 0⟩, ⟨0, 285, 2, 4995079, 6000000, 0, 0, 0⟩]
private def mask_g13_6_28 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (462903, 73853591, 26078598, 13980513169)
  | 2 => (389576, 60538522, 20190141, 11224571974)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_28 : checkProfileCanon false 28 13 6 ivs_g13_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_28) (mask := mask_g13_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_28_0.symm | inr hi => subst hi; exact hst_g13_6_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_29_0 : statsWU 276 87 41 = (460929, 73306793, 25964603, 13829050123) := groupStats_276_87_41
private theorem hst_g13_6_29_2 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) := groupStats_271_80_37
private def ivs_g13_6_29 : List AQInterval := [⟨2, 272, 2, 3775046, 4871162, 50722388771, 50394038011, 0⟩, ⟨2, 271, 2, 4871163, 5096519, 0, 0, 0⟩, ⟨0, 285, 2, 5096520, 5998246, 0, 0, 0⟩, ⟨0, 286, 2, 5998247, 6000000, 0, 0, 0⟩]
private def mask_g13_6_29 (i : Nat) : Bool := (i == 0) || ((i == 2))
private def pSt_g13_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (460929, 73306793, 25964603, 13829050123)
  | 2 => (387904, 60083738, 20101468, 11100870726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_29 : checkProfileCanon false 29 13 6 ivs_g13_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_29) (mask := mask_g13_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_2.symm)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_29_0.symm | inr hi => subst hi; exact hst_g13_6_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_6_30_0 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) := groupStats_275_87_41
private def ivs_g13_6_30 : List AQInterval := [⟨0, 270, 2, 3906117, 4488697, 135874281276, 135492690831, 0⟩, ⟨0, 271, 2, 4488698, 5001602, 0, 0, 0⟩, ⟨0, 285, 2, 5001603, 5984705, 0, 0, 0⟩, ⟨0, 286, 2, 5984706, 6000000, 0, 0, 0⟩]
private def mask_g13_6_30 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (458955, 72761969, 25850608, 13678678699)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_30 : checkProfileCanon false 30 13 6 ivs_g13_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_30) (mask := mask_g13_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_30_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_31_0 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) := groupStats_274_87_41
private def ivs_g13_6_31 : List AQInterval := [⟨0, 275, 2, 4037188, 4829801, 123989466349, 123603424343, 0⟩, ⟨0, 275, 2, 4829802, 5333906, 0, 0, 0⟩, ⟨0, 286, 2, 5333907, 6000000, 0, 0, 0⟩]
private def mask_g13_6_31 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (456981, 72219119, 25736613, 13529394949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_31 : checkProfileCanon false 31 13 6 ivs_g13_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_31) (mask := mask_g13_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_31_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_32_0 : statsWU 273 87 41 = (455007, 71678243, 25622618, 13381194925) := groupStats_273_87_41
private def ivs_g13_6_32 : List AQInterval := [⟨0, 277, 2, 4168259, 5176172, 81999076284, 81622187907, 0⟩, ⟨0, 277, 2, 5176173, 5468160, 0, 0, 0⟩, ⟨0, 286, 2, 5468161, 6000000, 0, 0, 0⟩]
private def mask_g13_6_32 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (455007, 71678243, 25622618, 13381194925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_32 : checkProfileCanon false 32 13 6 ivs_g13_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_32) (mask := mask_g13_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_32_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_33_0 : statsWU 272 87 41 = (453033, 71139341, 25508623, 13234074679) := groupStats_272_87_41
private def ivs_g13_6_33 : List AQInterval := [⟨0, 280, 2, 4299330, 5395983, 65467871308, 65091058361, 0⟩, ⟨0, 280, 2, 5395984, 5657430, 0, 0, 0⟩, ⟨0, 287, 2, 5657431, 6000000, 0, 0, 0⟩]
private def mask_g13_6_33 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (453033, 71139341, 25508623, 13234074679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_33 : checkProfileCanon false 33 13 6 ivs_g13_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_33) (mask := mask_g13_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_33_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_34_0 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) := groupStats_271_87_41
private def ivs_g13_6_34 : List AQInterval := [⟨0, 282, 2, 4430401, 5570737, 46517471308, 46143009395, 0⟩, ⟨0, 282, 2, 5570738, 5766157, 0, 0, 0⟩, ⟨0, 287, 2, 5766158, 6000000, 0, 0, 0⟩]
private def mask_g13_6_34 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (451059, 70602413, 25394628, 13088030263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_34 : checkProfileCanon false 34 13 6 ivs_g13_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_34) (mask := mask_g13_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_34_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_35_0 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) := groupStats_270_87_41
private def ivs_g13_6_35 : List AQInterval := [⟨0, 284, 2, 4561472, 5737042, 27567071308, 27194960429, 0⟩, ⟨0, 284, 2, 5737043, 5857555, 0, 0, 0⟩, ⟨0, 288, 2, 5857556, 6000000, 0, 0, 0⟩]
private def mask_g13_6_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449085, 70067459, 25280633, 12943057729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_35 : checkProfileCanon false 35 13 6 ivs_g13_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_35) (mask := mask_g13_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_36_0 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) := groupStats_269_87_41
private def ivs_g13_6_36 : List AQInterval := [⟨0, 284, 2, 4692543, 5840606, 0, 0, 0⟩, ⟨0, 286, 2, 5840607, 5933577, 0, 0, 0⟩, ⟨0, 288, 2, 5933578, 6000000, 0, 0, 0⟩]
private def mask_g13_6_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (447111, 69534479, 25166638, 12799153129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_36 : checkProfileCanon false 36 13 6 ivs_g13_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_36) (mask := mask_g13_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_37_0 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) := groupStats_268_87_41
private def ivs_g13_6_37 : List AQInterval := [⟨0, 288, 2, 4823614, 5989008, 0, 0, 0⟩, ⟨0, 289, 2, 5989009, 6000000, 0, 0, 0⟩]
private def mask_g13_6_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (445137, 69003473, 25052643, 12656312515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_37 : checkProfileCanon false 37 13 6 ivs_g13_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_37) (mask := mask_g13_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_38_0 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) := groupStats_267_87_41
private def ivs_g13_6_38 : List AQInterval := [⟨0, 290, 2, 4954685, 6000000, 0, 0, 0⟩]
private def mask_g13_6_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (443163, 68474441, 24938648, 12514531939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_38 : checkProfileCanon false 38 13 6 ivs_g13_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_38) (mask := mask_g13_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_0.symm)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_6_39_0 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private theorem hst_g13_6_39_1 : statsWU 171 58 25 = (126412, 12573795, 4693013, 1475683963) := groupStats_171_58_25
private def ivs_g13_6_39 : List AQInterval := [⟨0, 290, 2, 5085756, 5959452, 0, 0, 0⟩, ⟨1, 183, 1, 5959453, 6000000, 14595049870, 14533637543, 0⟩]
private def mask_g13_6_39 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (441189, 67947383, 24824653, 12373807453)
  | 1 => (126412, 12573795, 4693013, 1475683963)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_39 : checkProfileCanon false 39 13 6 ivs_g13_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_39) (mask := mask_g13_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_1.symm)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_39_0.symm | inr hi => subst hi; exact hst_g13_6_39_1.symm)
    (by decide +kernel)

private theorem hst_g13_6_40_0 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := groupStats_265_87_41
private theorem hst_g13_6_40_1 : statsWU 170 58 25 = (125528, 12422631, 4659252, 1449834919) := groupStats_170_58_25
private def ivs_g13_6_40 : List AQInterval := [⟨0, 289, 2, 5216827, 5914059, 0, 0, 0⟩, ⟨1, 184, 1, 5914060, 6000000, 16073448584, 16011342301, 0⟩]
private def mask_g13_6_40 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (439215, 67422299, 24710658, 12234135109)
  | 1 => (125528, 12422631, 4659252, 1449834919)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_40 : checkProfileCanon false 40 13 6 ivs_g13_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_40) (mask := mask_g13_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_1.symm)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_40_0.symm | inr hi => subst hi; exact hst_g13_6_40_1.symm)
    (by decide +kernel)

private theorem hst_g13_6_41_0 : statsWU 264 87 41 = (437241, 66899189, 24596663, 12095510959) := groupStats_264_87_41
private theorem hst_g13_6_41_1 : statsWU 169 58 25 = (124644, 12272351, 4625491, 1424287319) := groupStats_169_58_25
private def ivs_g13_6_41 : List AQInterval := [⟨0, 288, 2, 5347898, 5861258, 0, 0, 0⟩, ⟨1, 184, 1, 5861259, 6000000, 23081447302, 23017962635, 0⟩]
private def mask_g13_6_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (437241, 66899189, 24596663, 12095510959)
  | 1 => (124644, 12272351, 4625491, 1424287319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_41 : checkProfileCanon false 41 13 6 ivs_g13_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_41) (mask := mask_g13_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_0.symm | inr hi => subst hi; exact hpT_g13_6_1.symm)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_41_0.symm | inr hi => subst hi; exact hst_g13_6_41_1.symm)
    (by decide +kernel)

theorem groupLo_13_6_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 13 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g13_6_7, hpr_g13_6_7⟩
  | 8 => exact ⟨ivs_g13_6_8, hpr_g13_6_8⟩
  | 9 => exact ⟨ivs_g13_6_9, hpr_g13_6_9⟩
  | 10 => exact ⟨ivs_g13_6_10, hpr_g13_6_10⟩
  | 11 => exact ⟨ivs_g13_6_11, hpr_g13_6_11⟩
  | 12 => exact ⟨ivs_g13_6_12, hpr_g13_6_12⟩
  | 13 => exact ⟨ivs_g13_6_13, hpr_g13_6_13⟩
  | 14 => exact ⟨ivs_g13_6_14, hpr_g13_6_14⟩
  | 15 => exact ⟨ivs_g13_6_15, hpr_g13_6_15⟩
  | 16 => exact ⟨ivs_g13_6_16, hpr_g13_6_16⟩
  | 17 => exact ⟨ivs_g13_6_17, hpr_g13_6_17⟩
  | 18 => exact ⟨ivs_g13_6_18, hpr_g13_6_18⟩
  | 19 => exact ⟨ivs_g13_6_19, hpr_g13_6_19⟩
  | 20 => exact ⟨ivs_g13_6_20, hpr_g13_6_20⟩
  | 21 => exact ⟨ivs_g13_6_21, hpr_g13_6_21⟩
  | 22 => exact ⟨ivs_g13_6_22, hpr_g13_6_22⟩
  | 23 => exact ⟨ivs_g13_6_23, hpr_g13_6_23⟩
  | 24 => exact ⟨ivs_g13_6_24, hpr_g13_6_24⟩
  | 25 => exact ⟨ivs_g13_6_25, hpr_g13_6_25⟩
  | 26 => exact ⟨ivs_g13_6_26, hpr_g13_6_26⟩
  | 27 => exact ⟨ivs_g13_6_27, hpr_g13_6_27⟩
  | 28 => exact ⟨ivs_g13_6_28, hpr_g13_6_28⟩
  | 29 => exact ⟨ivs_g13_6_29, hpr_g13_6_29⟩
  | 30 => exact ⟨ivs_g13_6_30, hpr_g13_6_30⟩
  | 31 => exact ⟨ivs_g13_6_31, hpr_g13_6_31⟩
  | 32 => exact ⟨ivs_g13_6_32, hpr_g13_6_32⟩
  | 33 => exact ⟨ivs_g13_6_33, hpr_g13_6_33⟩
  | 34 => exact ⟨ivs_g13_6_34, hpr_g13_6_34⟩
  | 35 => exact ⟨ivs_g13_6_35, hpr_g13_6_35⟩
  | 36 => exact ⟨ivs_g13_6_36, hpr_g13_6_36⟩
  | 37 => exact ⟨ivs_g13_6_37, hpr_g13_6_37⟩
  | 38 => exact ⟨ivs_g13_6_38, hpr_g13_6_38⟩
  | 39 => exact ⟨ivs_g13_6_39, hpr_g13_6_39⟩
  | 40 => exact ⟨ivs_g13_6_40, hpr_g13_6_40⟩
  | 41 => exact ⟨ivs_g13_6_41, hpr_g13_6_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
