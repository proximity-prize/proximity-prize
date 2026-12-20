import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g8_1_0 := baseRank_92_46
private abbrev pT_g8_1_0 := tailRank_92_46
private theorem hpT_g8_1_0 : buildWUTables 92 46 = (pB_g8_1_0, pT_g8_1_0) := rank_eq_92_46
private abbrev pB_g8_1_2 := baseRank_85_42
private abbrev pT_g8_1_2 := tailRank_85_42
private theorem hpT_g8_1_2 : buildWUTables 85 42 = (pB_g8_1_2, pT_g8_1_2) := rank_eq_85_42
private abbrev pB_g8_1_8 := baseRank_72_35
private abbrev pT_g8_1_8 := tailRank_72_35
private theorem hpT_g8_1_8 : buildWUTables 72 35 = (pB_g8_1_8, pT_g8_1_8) := rank_eq_72_35
private abbrev pB_g8_1_11 := baseRank_80_42
private abbrev pT_g8_1_11 := tailRank_80_42
private theorem hpT_g8_1_11 : buildWUTables 80 42 = (pB_g8_1_11, pT_g8_1_11) := rank_eq_80_42
private abbrev pB_g8_1_21 := baseRank_83_41
private abbrev pT_g8_1_21 := tailRank_83_41
private theorem hpT_g8_1_21 : buildWUTables 83 41 = (pB_g8_1_21, pT_g8_1_21) := rank_eq_83_41
private abbrev pB_g8_1_7 := baseRank_75_37
private abbrev pT_g8_1_7 := tailRank_75_37
private theorem hpT_g8_1_7 : buildWUTables 75 37 = (pB_g8_1_7, pT_g8_1_7) := rank_eq_75_37
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (pB_g8_1_7, pT_g8_1_7)
  | 0 => (pB_g8_1_0, pT_g8_1_0)
  | 2 => (pB_g8_1_2, pT_g8_1_2)
  | 8 => (pB_g8_1_8, pT_g8_1_8)
  | 11 => (pB_g8_1_11, pT_g8_1_11)
  | 21 => (pB_g8_1_21, pT_g8_1_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_2 : statsWU 293 85 42 = (475838, 79523598, 26288394, 15873172392) := groupStats_293_85_42
private theorem hst_g8_1_7_11 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_42
private def ivs_g8_1_7 : List AQInterval := [⟨2, 262, 5, 904489, 1557473, 0, 0, 0⟩, ⟨11, 246, 4, 1557474, 2023638, 0, 0, 0⟩, ⟨11, 248, 4, 2023639, 2098798, 0, 0, 0⟩, ⟨2, 271, 4, 2098799, 2637719, 0, 0, 0⟩, ⟨2, 248, 2, 2637720, 6000000, 0, 0, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475838, 79523598, 26288394, 15873172392)
  | 11 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_7 : checkProfileCanon false 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_7_2.symm | inr hi => subst hi; exact hst_g8_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_8_2 : statsWU 292 85 42 = (473946, 78969242, 26181496, 15710746084) := groupStats_292_85_42
private theorem hst_g8_1_8_11 : statsWU 276 80 42 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_42
private def ivs_g8_1_8 : List AQInterval := [⟨11, 238, 4, 1035560, 1423586, 83510605652, 82940472364, 0⟩, ⟨11, 239, 4, 1423587, 1706429, 5002724942, 4495533622, 0⟩, ⟨11, 249, 4, 1706430, 2123895, 0, 0, 0⟩, ⟨2, 271, 4, 2123896, 2628402, 0, 0, 0⟩, ⟨11, 237, 2, 2628403, 3732046, 221991334374, 221683015440, 0⟩, ⟨11, 237, 2, 3732047, 5501161, 0, 0, 0⟩, ⟨11, 242, 2, 5501162, 6000000, 0, 0, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (473946, 78969242, 26181496, 15710746084)
  | 11 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_8 : checkProfileCanon false 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_8_2.symm | inr hi => subst hi; exact hst_g8_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_9_0 : statsWU 296 92 46 = (554459, 94406033, 33103463, 19086857873) := groupStats_296_92_46
private theorem hst_g8_1_9_2 : statsWU 291 85 42 = (472054, 78416778, 26074598, 15549426596) := groupStats_291_85_42
private theorem hst_g8_1_9_11 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_42
private def ivs_g8_1_9 : List AQInterval := [⟨11, 243, 4, 1166631, 1652659, 67508597879, 66938555107, 0⟩, ⟨11, 244, 4, 1652660, 1919708, 0, 0, 0⟩, ⟨2, 264, 4, 1919709, 2339758, 0, 0, 0⟩, ⟨0, 278, 4, 2339759, 2811135, 0, 0, 0⟩, ⟨11, 240, 2, 2811136, 3973925, 214025330391, 213717011457, 0⟩, ⟨11, 239, 2, 3973926, 5566557, 0, 0, 0⟩, ⟨11, 243, 2, 5566558, 6000000, 0, 0, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554459, 94406033, 33103463, 19086857873)
  | 2 => (472054, 78416778, 26074598, 15549426596)
  | 11 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_9 : checkProfileCanon false 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_9_2.symm | inr hi => subst hi; exact hst_g8_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_10_0 : statsWU 295 92 46 = (552250, 93752169, 32968338, 18893314129) := groupStats_295_92_46
private theorem hst_g8_1_10_2 : statsWU 290 85 42 = (470162, 77866206, 25967700, 15389210144) := groupStats_290_85_42
private theorem hst_g8_1_10_11 : statsWU 274 80 42 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_42
private def ivs_g8_1_10 : List AQInterval := [⟨11, 248, 4, 1297702, 1972123, 31782621283, 31228961510, 0⟩, ⟨11, 248, 4, 1972124, 2063589, 0, 0, 0⟩, ⟨2, 268, 4, 2063590, 2495408, 0, 0, 0⟩, ⟨0, 283, 4, 2495409, 2993911, 0, 0, 0⟩, ⟨11, 242, 2, 2993912, 4132043, 203939330391, 203633013528, 0⟩, ⟨11, 242, 2, 4132044, 5749148, 0, 0, 0⟩, ⟨11, 245, 2, 5749149, 6000000, 0, 0, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552250, 93752169, 32968338, 18893314129)
  | 2 => (470162, 77866206, 25967700, 15389210144)
  | 11 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_10 : checkProfileCanon false 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_10_2.symm | inr hi => subst hi; exact hst_g8_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_11_0 : statsWU 294 92 46 = (550041, 93100514, 32833213, 18701075904) := groupStats_294_92_46
private theorem hst_g8_1_11_2 : statsWU 289 85 42 = (468270, 77317526, 25860802, 15230092944) := groupStats_289_85_42
private theorem hst_g8_1_11_11 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_42
private def ivs_g8_1_11 : List AQInterval := [⟨11, 251, 4, 1428773, 2112976, 14134629138, 13587590928, 0⟩, ⟨11, 252, 4, 2112977, 2185588, 0, 0, 0⟩, ⟨2, 272, 4, 2185589, 2634633, 0, 0, 0⟩, ⟨11, 252, 3, 2634634, 3157558, 39403034636, 39011963434, 0⟩, ⟨11, 253, 3, 3157559, 3244325, 23249046731, 22865983813, 0⟩, ⟨0, 262, 2, 3244326, 4801612, 506299891307, 505876327243, 0⟩, ⟨0, 260, 2, 4801613, 6000000, 0, 0, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550041, 93100514, 32833213, 18701075904)
  | 2 => (468270, 77317526, 25860802, 15230092944)
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_11 : checkProfileCanon false 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_11_2.symm | inr hi => subst hi; exact hst_g8_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_12_2 : statsWU 288 85 42 = (466378, 76770738, 25753904, 15072071212) := groupStats_288_85_42
private theorem hst_g8_1_12_11 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private def ivs_g8_1_12 : List AQInterval := [⟨11, 254, 4, 1559844, 2227860, 0, 0, 0⟩, ⟨11, 255, 4, 2227861, 2253297, 0, 0, 0⟩, ⟨2, 274, 4, 2253298, 2692562, 0, 0, 0⟩, ⟨2, 275, 4, 2692563, 2725127, 0, 0, 0⟩, ⟨11, 255, 3, 2725128, 3310447, 43587016556, 43187937070, 0⟩, ⟨11, 255, 3, 3310448, 3372077, 8467052788, 8089328726, 0⟩, ⟨11, 248, 2, 3372078, 4593710, 188065322455, 187759005989, 0⟩, ⟨11, 246, 2, 4593711, 5882421, 0, 0, 0⟩, ⟨11, 248, 2, 5882422, 6000000, 0, 0, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (466378, 76770738, 25753904, 15072071212)
  | 11 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_12 : checkProfileCanon false 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_12_2.symm | inr hi => subst hi; exact hst_g8_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_13_2 : statsWU 287 85 42 = (464486, 76225842, 25647006, 14915141164) := groupStats_287_85_42
private theorem hst_g8_1_13_11 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_42
private def ivs_g8_1_13 : List AQInterval := [⟨2, 267, 4, 1690915, 2171692, 120027160280, 119361300367, 0⟩, ⟨2, 266, 4, 2171693, 2379607, 0, 0, 0⟩, ⟨2, 275, 4, 2379608, 2713417, 0, 0, 0⟩, ⟨11, 254, 3, 2713418, 3243149, 42173022573, 41776612515, 0⟩, ⟨11, 255, 3, 3243150, 3356885, 8467052788, 8089328726, 0⟩, ⟨11, 268, 3, 3356886, 4072726, 0, 0, 0⟩, ⟨11, 249, 2, 4072727, 6000000, 0, 0, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (464486, 76225842, 25647006, 14915141164)
  | 11 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_13 : checkProfileCanon false 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_13_2.symm | inr hi => subst hi; exact hst_g8_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_14_0 : statsWU 291 92 46 = (543414, 91158803, 32427838, 18132150163) := groupStats_291_92_46
private theorem hst_g8_1_14_2 : statsWU 286 85 42 = (462594, 75682838, 25540108, 14759299016) := groupStats_286_85_42
private theorem hst_g8_1_14_11 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_42
private def ivs_g8_1_14 : List AQInterval := [⟨2, 269, 4, 1821986, 2428289, 49348812442, 48712429382, 0⟩, ⟨2, 270, 4, 2428290, 2528088, 0, 0, 0⟩, ⟨0, 282, 4, 2528089, 2915525, 0, 0, 0⟩, ⟨11, 259, 3, 2915526, 3534079, 31575010550, 31175931064, 0⟩, ⟨11, 259, 3, 3534080, 3599149, 0, 0, 0⟩, ⟨11, 247, 2, 3599150, 4636535, 143075350389, 142789054236, 0⟩, ⟨11, 247, 2, 4636536, 5669460, 0, 0, 0⟩, ⟨11, 250, 2, 5669461, 6000000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543414, 91158803, 32427838, 18132150163)
  | 2 => (462594, 75682838, 25540108, 14759299016)
  | 11 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_14 : checkProfileCanon false 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_14_2.symm | inr hi => subst hi; exact hst_g8_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_15_0 : statsWU 290 92 46 = (541205, 90515984, 32292713, 17945089834) := groupStats_290_92_46
private theorem hst_g8_1_15_2 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) := groupStats_285_85_42
private theorem hst_g8_1_15_11 : statsWU 269 80 42 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_42
private def ivs_g8_1_15 : List AQInterval := [⟨2, 272, 4, 1953057, 2568330, 17265621225, 16636705338, 0⟩, ⟨2, 274, 4, 2568331, 2655558, 0, 0, 0⟩, ⟨0, 286, 4, 2655559, 3045378, 0, 0, 0⟩, ⟨11, 261, 3, 3045379, 3667766, 16691016556, 16297275926, 0⟩, ⟨11, 262, 3, 3667767, 3758912, 0, 0, 0⟩, ⟨11, 248, 2, 3758913, 4711597, 130945354410, 130663062399, 0⟩, ⟨11, 248, 2, 4711598, 5618645, 0, 0, 0⟩, ⟨11, 252, 2, 5618646, 6000000, 0, 0, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541205, 90515984, 32292713, 17945089834)
  | 2 => (460702, 75141726, 25433210, 14604540984)
  | 11 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_15 : checkProfileCanon false 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_15_2.symm | inr hi => subst hi; exact hst_g8_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_16_2 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) := groupStats_284_85_42
private theorem hst_g8_1_16_11 : statsWU 268 80 42 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_42
private def ivs_g8_1_16 : List AQInterval := [⟨2, 276, 4, 2084128, 2702554, 0, 0, 0⟩, ⟨2, 277, 4, 2702555, 2730720, 0, 0, 0⟩, ⟨11, 254, 3, 2730721, 3134846, 59855004556, 59447931872, 0⟩, ⟨11, 254, 3, 3134847, 3226014, 24595040680, 24209308334, 0⟩, ⟨11, 265, 3, 3226015, 3898194, 0, 0, 0⟩, ⟨11, 250, 2, 3898195, 4881442, 120859354410, 120579064470, 0⟩, ⟨11, 250, 2, 4881443, 5696117, 0, 0, 0⟩, ⟨11, 253, 2, 5696118, 6000000, 0, 0, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458810, 74602506, 25326312, 14450863284)
  | 11 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_16 : checkProfileCanon false 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_16_2.symm | inr hi => subst hi; exact hst_g8_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_17_0 : statsWU 288 92 46 = (536787, 89236973, 32022463, 17574815045) := groupStats_288_92_46
private theorem hst_g8_1_17_2 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) := groupStats_283_85_42
private theorem hst_g8_1_17_11 : statsWU 267 80 42 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_42
private def ivs_g8_1_17 : List AQInterval := [⟨2, 281, 4, 2215199, 2775983, 0, 0, 0⟩, ⟨11, 255, 3, 2775984, 3163973, 61226998575, 60817279092, 0⟩, ⟨11, 255, 3, 3163974, 3272447, 25955034636, 25566632862, 0⟩, ⟨11, 255, 3, 3272448, 3284512, 8467052788, 8089328726, 0⟩, ⟨11, 266, 3, 3284513, 3933706, 0, 0, 0⟩, ⟨0, 293, 3, 3933707, 4787205, 0, 0, 0⟩, ⟨0, 265, 2, 4787206, 6000000, 0, 0, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536787, 89236973, 32022463, 17574815045)
  | 2 => (456918, 74065178, 25219414, 14298262132)
  | 11 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_17 : checkProfileCanon false 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_17_2.symm | inr hi => subst hi; exact hst_g8_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_18_0 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) := groupStats_287_92_46
private theorem hst_g8_1_18_2 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) := groupStats_282_85_42
private theorem hst_g8_1_18_11 : statsWU 266 80 42 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_42
private def ivs_g8_1_18 : List AQInterval := [⟨0, 283, 4, 2346270, 2890422, 11754982628, 11032027366, 0⟩, ⟨0, 285, 4, 2890423, 2970157, 0, 0, 0⟩, ⟨11, 259, 3, 2970158, 3407640, 49206992608, 48797290196, 0⟩, ⟨11, 259, 3, 3407641, 3539426, 0, 0, 0⟩, ⟨2, 280, 3, 3539427, 4140274, 30165259091, 29708575699, 0⟩, ⟨2, 280, 3, 4140275, 4167704, 0, 0, 0⟩, ⟨0, 297, 3, 4167705, 4974651, 0, 0, 0⟩, ⟨0, 266, 2, 4974652, 6000000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534578, 88600781, 31887338, 17391591749)
  | 2 => (455026, 73529742, 25112516, 14146733744)
  | 11 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_18 : checkProfileCanon false 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_18_2.symm | inr hi => subst hi; exact hst_g8_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_19_0 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) := groupStats_286_92_46
private theorem hst_g8_1_19_11 : statsWU 265 80 42 = (379906, 57700325, 19729200, 10433571965) := groupStats_265_80_42
private def ivs_g8_1_19 : List AQInterval := [⟨0, 288, 4, 2477341, 3045263, 0, 0, 0⟩, ⟨11, 260, 3, 3045264, 3561297, 15269022573, 14877952959, 0⟩, ⟨11, 261, 3, 3561298, 3646741, 0, 0, 0⟩, ⟨0, 286, 3, 3646742, 4330048, 51915486416, 51387552640, 0⟩, ⟨0, 287, 3, 4330049, 4426061, 0, 0, 0⟩, ⟨11, 256, 2, 4426062, 5397114, 90601354410, 90327070683, 0⟩, ⟨11, 256, 2, 5397115, 5946980, 0, 0, 0⟩, ⟨11, 257, 2, 5946981, 6000000, 0, 0, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532369, 87966798, 31752213, 17209638628)
  | 11 => (379906, 57700325, 19729200, 10433571965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_19 : checkProfileCanon false 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_19_0.symm | inr hi => subst hi; exact hst_g8_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_20_0 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) := groupStats_285_92_46
private theorem hst_g8_1_20_11 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_42
private def ivs_g8_1_20 : List AQInterval := [⟨0, 291, 4, 2608412, 3077172, 0, 0, 0⟩, ⟨11, 260, 3, 3077173, 3545280, 15257022573, 14865955341, 0⟩, ⟨11, 262, 3, 3545281, 3689636, 0, 0, 0⟩, ⟨0, 286, 3, 3689637, 4318582, 51880286416, 51352357007, 0⟩, ⟨0, 286, 3, 4318583, 4351211, 0, 0, 0⟩, ⟨0, 301, 3, 4351212, 5140532, 0, 0, 0⟩, ⟨0, 269, 2, 5140533, 6000000, 0, 0, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530160, 87335024, 31617088, 17028951264)
  | 11 => (378225, 57254860, 19639820, 10315523740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_20 : checkProfileCanon false 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_20_0.symm | inr hi => subst hi; exact hst_g8_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_21_0 : statsWU 284 92 46 = (527951, 86705459, 31481963, 16849525239) := groupStats_284_92_46
private theorem hst_g8_1_21_2 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) := groupStats_279_85_42
private theorem hst_g8_1_21_11 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_42
private def ivs_g8_1_21 : List AQInterval := [⟨0, 290, 4, 2739483, 3013697, 0, 0, 0⟩, ⟨11, 260, 3, 3013698, 3389461, 50154986656, 49742733122, 0⟩, ⟨11, 261, 3, 3389462, 3613724, 0, 0, 0⟩, ⟨2, 281, 3, 3613725, 4189575, 0, 0, 0⟩, ⟨0, 297, 3, 4189576, 4947393, 0, 0, 0⟩, ⟨0, 275, 2, 4947394, 5803311, 290530316623, 290143571927, 0⟩, ⟨0, 272, 2, 5803312, 6000000, 0, 0, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527951, 86705459, 31481963, 16849525239)
  | 2 => (449350, 71934786, 24791822, 13698547324)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_21 : checkProfileCanon false 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_21_2.symm | inr hi => subst hi; exact hst_g8_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_22_0 : statsWU 283 92 46 = (525742, 86078103, 31346838, 16671356135) := groupStats_283_92_46
private theorem hst_g8_1_22_11 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_42
private def ivs_g8_1_22 : List AQInterval := [⟨0, 292, 4, 2870554, 2982857, 0, 0, 0⟩, ⟨11, 259, 3, 2982858, 3324542, 48610992608, 48201408502, 0⟩, ⟨11, 260, 3, 3324543, 3530258, 0, 0, 0⟩, ⟨11, 270, 3, 3530259, 4043233, 0, 0, 0⟩, ⟨0, 294, 3, 4043234, 4791724, 0, 0, 0⟩, ⟨0, 275, 2, 4791725, 5812056, 259579926831, 259201074495, 0⟩, ⟨0, 277, 2, 5812057, 6000000, 0, 0, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525742, 86078103, 31346838, 16671356135)
  | 11 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_22 : checkProfileCanon false 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_22_0.symm | inr hi => subst hi; exact hst_g8_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_23_0 : statsWU 282 92 46 = (523533, 85452956, 31211713, 16494439534) := groupStats_282_92_46
private theorem hst_g8_1_23_2 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) := groupStats_277_85_42
private theorem hst_g8_1_23_11 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_42
private def ivs_g8_1_23 : List AQInterval := [⟨11, 262, 3, 3001625, 3397702, 52210974801, 51793606716, 0⟩, ⟨11, 262, 3, 3397703, 3637742, 0, 0, 0⟩, ⟨2, 280, 3, 3637743, 4098745, 0, 0, 0⟩, ⟨0, 295, 3, 4098746, 4831371, 0, 0, 0⟩, ⟨11, 262, 2, 4831372, 5794910, 74529346374, 74255062647, 0⟩, ⟨11, 262, 2, 5794911, 6000000, 0, 0, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (523533, 85452956, 31211713, 16494439534)
  | 2 => (445566, 70880942, 24578026, 13405050824)
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_23 : checkProfileCanon false 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_23_2.symm | inr hi => subst hi; exact hst_g8_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_24_0 : statsWU 281 92 46 = (521324, 84830018, 31076588, 16318771018) := groupStats_281_92_46
private theorem hst_g8_1_24_11 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_42
private def ivs_g8_1_24 : List AQInterval := [⟨11, 266, 3, 3132696, 3609819, 40022968900, 39605677436, 0⟩, ⟨11, 265, 3, 3609820, 3779697, 0, 0, 0⟩, ⟨0, 287, 3, 3779698, 4324595, 55109078760, 54577709346, 0⟩, ⟨0, 287, 3, 4324596, 4363275, 0, 0, 0⟩, ⟨0, 301, 3, 4363276, 5101796, 0, 0, 0⟩, ⟨0, 277, 2, 5101797, 6000000, 207544737078, 207176408418, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521324, 84830018, 31076588, 16318771018)
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_24 : checkProfileCanon false 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_24_0.symm | inr hi => subst hi; exact hst_g8_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_25_0 : statsWU 280 92 46 = (519115, 84209289, 30941463, 16144346169) := groupStats_280_92_46
private theorem hst_g8_1_25_11 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_42
private def ivs_g8_1_25 : List AQInterval := [⟨11, 266, 3, 3263767, 3796268, 5621004556, 5224697321, 0⟩, ⟨11, 268, 3, 3796269, 3903901, 0, 0, 0⟩, ⟨0, 291, 3, 3903902, 4565513, 30446671120, 29915328305, 0⟩, ⟨0, 291, 3, 4565514, 4595539, 0, 0, 0⟩, ⟨0, 306, 3, 4595540, 5294312, 0, 0, 0⟩, ⟨0, 277, 2, 5294313, 5995789, 176821547358, 176461111455, 0⟩, ⟨0, 277, 2, 5995790, 6000000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519115, 84209289, 30941463, 16144346169)
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_25 : checkProfileCanon false 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_25_0.symm | inr hi => subst hi; exact hst_g8_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_26_0 : statsWU 279 92 46 = (516906, 83590769, 30806338, 15971160569) := groupStats_279_92_46
private theorem hst_g8_1_26_11 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_42
private def ivs_g8_1_26 : List AQInterval := [⟨11, 270, 3, 3394838, 3967237, 0, 0, 0⟩, ⟨11, 271, 3, 3967238, 4006084, 0, 0, 0⟩, ⟨0, 292, 3, 4006085, 4640860, 0, 0, 0⟩, ⟨0, 294, 3, 4640861, 4749680, 0, 0, 0⟩, ⟨0, 308, 3, 4749681, 5352002, 0, 0, 0⟩, ⟨0, 278, 2, 5352003, 6000000, 181567142214, 181204075392, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516906, 83590769, 30806338, 15971160569)
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_26 : checkProfileCanon false 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_26_0.symm | inr hi => subst hi; exact hst_g8_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_27_0 : statsWU 278 92 46 = (514697, 82974458, 30671213, 15799209800) := groupStats_278_92_46
private theorem hst_g8_1_27_11 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_42
private def ivs_g8_1_27 : List AQInterval := [⟨11, 274, 3, 3525909, 4067568, 0, 0, 0⟩, ⟨0, 294, 3, 4067569, 4738328, 0, 0, 0⟩, ⟨0, 295, 3, 4738329, 4788659, 0, 0, 0⟩, ⟨0, 309, 3, 4788660, 5370350, 0, 0, 0⟩, ⟨0, 279, 2, 5370351, 6000000, 186338337078, 185972639337, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514697, 82974458, 30671213, 15799209800)
  | 11 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_27 : checkProfileCanon false 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_27_0.symm | inr hi => subst hi; exact hst_g8_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_28_0 : statsWU 277 92 46 = (512488, 82360356, 30536088, 15628489444) := groupStats_277_92_46
private def ivs_g8_1_28 : List AQInterval := [⟨0, 286, 3, 3656980, 4081755, 125848240740, 125293001304, 0⟩, ⟨0, 287, 3, 4081756, 4300333, 0, 0, 0⟩, ⟨0, 300, 3, 4300334, 5013181, 0, 0, 0⟩, ⟨0, 312, 3, 5013182, 5435232, 0, 0, 0⟩, ⟨0, 279, 2, 5435233, 6000000, 155615147358, 155257342374, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512488, 82360356, 30536088, 15628489444)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_28 : checkProfileCanon false 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_29_0 : statsWU 276 92 46 = (510279, 81748463, 30400963, 15458995083) := groupStats_276_92_46
private def ivs_g8_1_29 : List AQInterval := [⟨0, 292, 3, 3788051, 4410667, 107077018172, 106515148042, 0⟩, ⟨0, 292, 3, 4410668, 4603189, 0, 0, 0⟩, ⟨0, 306, 3, 4603190, 5244167, 0, 0, 0⟩, ⟨0, 314, 3, 5244168, 5438763, 0, 0, 0⟩, ⟨0, 280, 2, 5438764, 6000000, 221912721722, 221536514200, 0⟩]
private def mask_g8_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510279, 81748463, 30400963, 15458995083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_29 : checkProfileCanon false 29 8 1 ivs_g8_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_29) (mask := mask_g8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_30_0 : statsWU 275 92 46 = (508070, 81138779, 30265838, 15290722299) := groupStats_275_92_46
private def ivs_g8_1_30 : List AQInterval := [⟨0, 293, 3, 3919122, 4600177, 35275455892, 34737468488, 0⟩, ⟨0, 296, 3, 4600178, 4802026, 0, 0, 0⟩, ⟨0, 309, 3, 4802027, 5322039, 0, 0, 0⟩, ⟨0, 313, 3, 5322040, 5400065, 0, 0, 0⟩, ⟨0, 280, 2, 5400066, 6000000, 191103131950, 190734807260, 0⟩]
private def mask_g8_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508070, 81138779, 30265838, 15290722299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_30 : checkProfileCanon false 30 8 1 ivs_g8_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_30) (mask := mask_g8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_0.symm)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g8_1_31_0 : statsWU 274 92 46 = (505861, 80531304, 30130713, 15123666674) := groupStats_274_92_46
private theorem hst_g8_1_31_11 : statsWU 253 80 42 = (359734, 52465691, 18656640, 9074944059) := groupStats_253_80_42
private def ivs_g8_1_31 : List AQInterval := [⟨0, 296, 3, 4050193, 4781526, 7000255892, 6465776380, 0⟩, ⟨0, 299, 3, 4781527, 4930241, 0, 0, 0⟩, ⟨0, 310, 3, 4930242, 5326744, 0, 0, 0⟩, ⟨11, 265, 2, 5326745, 6000000, 38139358437, 37877087136, 0⟩]
private def mask_g8_1_31 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505861, 80531304, 30130713, 15123666674)
  | 11 => (359734, 52465691, 18656640, 9074944059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_31 : checkProfileCanon false 31 8 1 ivs_g8_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_31) (mask := mask_g8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_31_0.symm | inr hi => subst hi; exact hst_g8_1_31_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_32_0 : statsWU 273 92 46 = (503652, 79926038, 29995588, 14957823790) := groupStats_273_92_46
private theorem hst_g8_1_32_11 : statsWU 252 80 42 = (358053, 52040398, 18567260, 8967344930) := groupStats_252_80_42
private def ivs_g8_1_32 : List AQInterval := [⟨0, 300, 3, 4181264, 4961159, 0, 0, 0⟩, ⟨0, 302, 3, 4961160, 5046132, 0, 0, 0⟩, ⟨11, 262, 2, 5046133, 5567332, 74459346374, 74185076542, 0⟩, ⟨11, 261, 2, 5567333, 5642641, 30097374588, 29843111571, 0⟩, ⟨11, 264, 2, 5642642, 6000000, 0, 0, 0⟩]
private def mask_g8_1_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503652, 79926038, 29995588, 14957823790)
  | 11 => (358053, 52040398, 18567260, 8967344930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_32 : checkProfileCanon false 32 8 1 ivs_g8_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_32) (mask := mask_g8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_32_0.symm | inr hi => subst hi; exact hst_g8_1_32_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_33_0 : statsWU 272 92 46 = (501443, 79322981, 29860463, 14793189229) := groupStats_272_92_46
private theorem hst_g8_1_33_11 : statsWU 251 80 42 = (356372, 51616786, 18477880, 8860594706) := groupStats_251_80_42
private def ivs_g8_1_33 : List AQInterval := [⟨0, 305, 3, 4312335, 5145411, 0, 0, 0⟩, ⟨11, 264, 2, 5145412, 5688894, 78445338366, 78167098137, 0⟩, ⟨11, 264, 2, 5688895, 6000000, 7929378633, 7681121829, 0⟩]
private def mask_g8_1_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501443, 79322981, 29860463, 14793189229)
  | 11 => (356372, 51616786, 18477880, 8860594706)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_33 : checkProfileCanon false 33 8 1 ivs_g8_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_33) (mask := mask_g8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_33_0.symm | inr hi => subst hi; exact hst_g8_1_33_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_34_0 : statsWU 271 92 46 = (499234, 78722133, 29725338, 14629758573) := groupStats_271_92_46
private theorem hst_g8_1_34_11 : statsWU 250 80 42 = (354691, 51194855, 18388500, 8754690025) := groupStats_250_80_42
private def ivs_g8_1_34 : List AQInterval := [⟨0, 308, 3, 4443406, 5211443, 0, 0, 0⟩, ⟨11, 264, 2, 5211444, 5861837, 50237354410, 49971082937, 0⟩, ⟨11, 266, 2, 5861838, 6000000, 26031362469, 25773095310, 0⟩]
private def mask_g8_1_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499234, 78722133, 29725338, 14629758573)
  | 11 => (354691, 51194855, 18388500, 8754690025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_34 : checkProfileCanon false 34 8 1 ivs_g8_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_34) (mask := mask_g8_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_34_0.symm | inr hi => subst hi; exact hst_g8_1_34_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_35_0 : statsWU 270 92 46 = (497025, 78123494, 29590213, 14467527404) := groupStats_270_92_46
private theorem hst_g8_1_35_11 : statsWU 249 80 42 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_42
private def ivs_g8_1_35 : List AQInterval := [⟨0, 309, 3, 4574477, 5193705, 0, 0, 0⟩, ⟨11, 264, 2, 5193706, 5752124, 64275346374, 64003098066, 0⟩, ⟨11, 265, 2, 5752125, 6000000, 24017366505, 23761101417, 0⟩]
private def mask_g8_1_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497025, 78123494, 29590213, 14467527404)
  | 11 => (353010, 50774605, 18299120, 8649627525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_35 : checkProfileCanon false 35 8 1 ivs_g8_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_35) (mask := mask_g8_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_35_0.symm | inr hi => subst hi; exact hst_g8_1_35_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_36_8 : statsWU 181 72 35 = (199728, 21514422, 9238896, 2694934122) := groupStats_181_72_35
private def ivs_g8_1_36 : List AQInterval := [⟨8, 221, 2, 4705548, 5945221, 0, 0, 0⟩, ⟨8, 223, 2, 5945222, 6000000, 0, 0, 0⟩]
private def mask_g8_1_36 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199728, 21514422, 9238896, 2694934122)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_36 : checkProfileCanon false 36 8 1 ivs_g8_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_36) (mask := mask_g8_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_36_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_37_8 : statsWU 180 72 35 = (198360, 21266814, 9173478, 2650117074) := groupStats_180_72_35
private def ivs_g8_1_37 : List AQInterval := [⟨8, 223, 2, 4836619, 5953341, 0, 0, 0⟩, ⟨8, 184, 1, 5953342, 6000000, 122329415370, 122240940744, 0⟩]
private def mask_g8_1_37 (i : Nat) : Bool := (i == 8)
private def pSt_g8_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198360, 21266814, 9173478, 2650117074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_37 : checkProfileCanon false 37 8 1 ivs_g8_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_37) (mask := mask_g8_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_8.symm)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_37_8.symm)
    (by decide +kernel)

private theorem hst_g8_1_38_8 : statsWU 179 72 35 = (196992, 21020574, 9108060, 2605793874) := groupStats_179_72_35
private theorem hst_g8_1_38_11 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_42
private def ivs_g8_1_38 : List AQInterval := [⟨8, 223, 2, 4967690, 5855601, 0, 0, 0⟩, ⟨11, 266, 2, 5855602, 6000000, 26011362469, 25753099280, 0⟩]
private def mask_g8_1_38 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196992, 21020574, 9108060, 2605793874)
  | 11 => (347967, 49523941, 18030980, 8339459491)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_38 : checkProfileCanon false 38 8 1 ivs_g8_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_38) (mask := mask_g8_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_8.symm | inr hi => subst hi; exact hpT_g8_1_11.symm)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_38_8.symm | inr hi => subst hi; exact hst_g8_1_38_11.symm)
    (by decide +kernel)

private theorem hst_g8_1_39_7 : statsWU 184 75 37 = (218595, 24026431, 10527387, 3063950279) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 75 37 = (55575, 2915341, 2403557, 165699209)) (by decide +kernel : tailPlate 75 37 = (1482, 73853)) (by decide +kernel)
private def ivs_g8_1_39 : List AQInterval := [⟨7, 225, 2, 5098761, 6000000, 0, 0, 0⟩]
private def mask_g8_1_39 (i : Nat) : Bool := (i == 7)
private def pSt_g8_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (218595, 24026431, 10527387, 3063950279)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_39 : checkProfileCanon false 39 8 1 ivs_g8_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_39) (mask := mask_g8_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g8_1_7.symm)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g8_1_39_7.symm)
    (by decide +kernel)

private theorem hst_g8_1_40_21 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) := groupStats_234_83_41
private def ivs_g8_1_40 : List AQInterval := [⟨21, 260, 2, 5229832, 5898674, 70593330019, 70313334653, 0⟩, ⟨21, 260, 2, 5898675, 6000000, 26385355270, 26124159839, 0⟩]
private def mask_g8_1_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (349461, 47866525, 18735143, 7699117363)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_40 : checkProfileCanon false 40 8 1 ivs_g8_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_40) (mask := mask_g8_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_41_21 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) := groupStats_233_83_41
private def ivs_g8_1_41 : List AQInterval := [⟨21, 260, 2, 5360903, 6000000, 41069346810, 40801877985, 0⟩]
private def mask_g8_1_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347655, 47443921, 18635512, 7600228027)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_41 : checkProfileCanon false 41 8 1 ivs_g8_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_41) (mask := mask_g8_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_41_21.symm)
    (by decide +kernel)

theorem groupLo_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, hpr_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, hpr_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, hpr_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, hpr_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, hpr_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, hpr_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, hpr_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, hpr_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, hpr_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, hpr_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, hpr_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, hpr_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, hpr_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, hpr_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, hpr_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, hpr_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, hpr_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, hpr_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, hpr_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, hpr_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, hpr_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, hpr_g8_1_28⟩
  | 29 => exact ⟨ivs_g8_1_29, hpr_g8_1_29⟩
  | 30 => exact ⟨ivs_g8_1_30, hpr_g8_1_30⟩
  | 31 => exact ⟨ivs_g8_1_31, hpr_g8_1_31⟩
  | 32 => exact ⟨ivs_g8_1_32, hpr_g8_1_32⟩
  | 33 => exact ⟨ivs_g8_1_33, hpr_g8_1_33⟩
  | 34 => exact ⟨ivs_g8_1_34, hpr_g8_1_34⟩
  | 35 => exact ⟨ivs_g8_1_35, hpr_g8_1_35⟩
  | 36 => exact ⟨ivs_g8_1_36, hpr_g8_1_36⟩
  | 37 => exact ⟨ivs_g8_1_37, hpr_g8_1_37⟩
  | 38 => exact ⟨ivs_g8_1_38, hpr_g8_1_38⟩
  | 39 => exact ⟨ivs_g8_1_39, hpr_g8_1_39⟩
  | 40 => exact ⟨ivs_g8_1_40, hpr_g8_1_40⟩
  | 41 => exact ⟨ivs_g8_1_41, hpr_g8_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
