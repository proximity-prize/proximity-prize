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
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_1_0, pT_g8_1_0)
  | 2 => (pB_g8_1_2, pT_g8_1_2)
  | 8 => (pB_g8_1_8, pT_g8_1_8)
  | 11 => (pB_g8_1_11, pT_g8_1_11)
  | 21 => (pB_g8_1_21, pT_g8_1_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_2 : statsWU 293 85 42 = (475838, 79523598, 26288394, 15873172392) := groupStats_293_85_42
private theorem hst_g8_1_7_11 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_42
private def ivs_g8_1_7 : List AQInterval := [⟨2, 263, 5, 904489, 1564601, 0, 0, 0⟩, ⟨11, 248, 4, 1564602, 2077907, 12830765464, 11393799827, 0⟩, ⟨2, 271, 4, 2077908, 2614312, 24374756462, 22658901846, 0⟩, ⟨2, 248, 2, 2614313, 6000000, 4532685011, 3995441118, 0⟩]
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
private def ivs_g8_1_8 : List AQInterval := [⟨11, 239, 4, 1035560, 1596919, 61992632710, 60595343193, 0⟩, ⟨11, 249, 4, 1596920, 2105696, 10491171052, 9691873358, 0⟩, ⟨2, 271, 4, 2105697, 2632214, 0, 0, 0⟩, ⟨11, 237, 2, 2632215, 3903770, 200824797115, 200383054500, 0⟩, ⟨11, 242, 2, 3903771, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_9 : List AQInterval := [⟨11, 244, 4, 1166631, 1813679, 45695122752, 44570045151, 0⟩, ⟨2, 264, 4, 1813680, 2284721, 67747262348, 66145832760, 0⟩, ⟨0, 278, 4, 2284722, 2797529, 21414661191, 20058492155, 0⟩, ⟨11, 239, 2, 2797530, 4045363, 192964773134, 192525406291, 0⟩, ⟨11, 243, 2, 4045364, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_10 : List AQInterval := [⟨11, 248, 4, 1297702, 1985239, 29604884640, 28673441184, 0⟩, ⟨2, 268, 4, 1985240, 2478196, 23299440771, 22039231181, 0⟩, ⟨0, 283, 4, 2478197, 2997766, 0, 0, 0⟩, ⟨11, 242, 2, 2997767, 4362819, 174543152153, 174103671137, 0⟩, ⟨11, 245, 2, 4362820, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_11 : List AQInterval := [⟨11, 252, 4, 1428773, 2130656, 17261416906, 16244645175, 0⟩, ⟨2, 272, 4, 2130657, 2622525, 15580813268, 14639630266, 0⟩, ⟨11, 253, 3, 2622526, 3207528, 45658755001, 44665669353, 0⟩, ⟨0, 260, 2, 3207529, 4802257, 453703994097, 453078129471, 0⟩, ⟨0, 309, 3, 4802258, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_12 : List AQInterval := [⟨11, 255, 4, 1559844, 2252529, 2091773766, 1318232029, 0⟩, ⟨2, 275, 4, 2252530, 2705025, 16644860489, 15665691549, 0⟩, ⟨11, 255, 3, 2705026, 3317635, 42925472969, 42142169062, 0⟩, ⟨11, 246, 2, 3317636, 4599814, 165330617072, 164895514252, 0⟩, ⟨11, 248, 2, 4599815, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_13 : List AQInterval := [⟨2, 266, 4, 1690915, 2283225, 82684434426, 80582657654, 0⟩, ⟨2, 275, 4, 2283226, 2718113, 0, 0, 0⟩, ⟨11, 255, 3, 2718114, 3303125, 43069305082, 42278190511, 0⟩, ⟨11, 268, 3, 3303126, 4056029, 7473137750, 6874730537, 0⟩, ⟨11, 249, 2, 4056030, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_14 : List AQInterval := [⟨2, 270, 4, 1821986, 2457435, 53252960905, 51619747394, 0⟩, ⟨0, 282, 4, 2457436, 2917807, 4000131605, 2909534459, 0⟩, ⟨11, 259, 3, 2917808, 3562438, 22492321247, 21790844522, 0⟩, ⟨11, 247, 2, 3562439, 4489184, 163586218197, 160639017174, 0⟩, ⟨11, 250, 2, 4489185, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_15 : List AQInterval := [⟨2, 274, 4, 1953057, 2602439, 32163678009, 30972773633, 0⟩, ⟨0, 286, 4, 2602440, 3043322, 6334909634, 5173733958, 0⟩, ⟨11, 262, 3, 3043323, 3704691, 22516277771, 21546350762, 0⟩, ⟨11, 248, 2, 3704692, 4595241, 148698578528, 147439529079, 0⟩, ⟨11, 252, 2, 4595242, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_16 : List AQInterval := [⟨2, 277, 4, 2084128, 2731507, 3301589922, 2380281524, 0⟩, ⟨11, 254, 3, 2731508, 3192335, 44584584877, 43253900840, 0⟩, ⟨11, 264, 3, 3192336, 3854274, 0, 0, 0⟩, ⟨11, 250, 2, 3854275, 4738810, 142468378296, 141502494575, 0⟩, ⟨11, 253, 2, 4738811, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_17 : List AQInterval := [⟨2, 281, 4, 2215199, 2792410, 0, 0, 0⟩, ⟨11, 255, 3, 2792411, 3250509, 38503643556, 37653911112, 0⟩, ⟨11, 265, 3, 3250510, 3891137, 0, 0, 0⟩, ⟨0, 293, 3, 3891138, 4748259, 35310550405, 34497409596, 0⟩, ⟨0, 265, 2, 4748260, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_18 : List AQInterval := [⟨0, 285, 4, 2346270, 2942140, 23451319128, 21976126894, 0⟩, ⟨11, 259, 3, 2942141, 3459994, 37523096645, 36256286076, 0⟩, ⟨2, 280, 3, 3459995, 4111517, 52970320102, 52140265755, 0⟩, ⟨0, 297, 3, 4111518, 4979581, 0, 0, 0⟩, ⟨0, 266, 2, 4979582, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_19 : List AQInterval := [⟨0, 289, 4, 2477341, 3079685, 0, 0, 0⟩, ⟨11, 261, 3, 3079686, 3628793, 11848266906, 11256843661, 0⟩, ⟨0, 287, 3, 3628794, 4334304, 94859346024, 93754881919, 0⟩, ⟨11, 256, 2, 4334305, 5358898, 98220123330, 97738890346, 0⟩, ⟨11, 257, 2, 5358899, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_20 : List AQInterval := [⟨0, 291, 4, 2608412, 3092708, 0, 0, 0⟩, ⟨11, 262, 3, 3092709, 3624935, 25227107548, 24111010972, 0⟩, ⟨0, 286, 3, 3624936, 4295187, 74874126982, 73780870038, 0⟩, ⟨0, 301, 3, 4295188, 5145528, 0, 0, 0⟩, ⟨0, 269, 2, 5145529, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_21 : List AQInterval := [⟨0, 290, 4, 2739483, 3037387, 0, 0, 0⟩, ⟨11, 261, 3, 3037388, 3531042, 32952071243, 32166765905, 0⟩, ⟨2, 281, 3, 3531043, 4121750, 55784606857, 54783878622, 0⟩, ⟨0, 297, 3, 4121751, 4949066, 3423743042, 2609608560, 0⟩, ⟨0, 272, 2, 4949067, 6000000, 71516783507, 71003924430, 0⟩]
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
private def ivs_g8_1_22 : List AQInterval := [⟨0, 292, 4, 2870554, 2998447, 0, 0, 0⟩, ⟨11, 260, 3, 2998448, 3463957, 32255959999, 31507530253, 0⟩, ⟨11, 269, 3, 3463958, 4007769, 0, 0, 0⟩, ⟨0, 294, 3, 4007770, 4794044, 3537230054, 2566503897, 0⟩, ⟨0, 277, 2, 4794045, 5928149, 287660982137, 286800484276, 0⟩, ⟨0, 272, 2, 5928150, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_23 : List AQInterval := [⟨11, 262, 3, 3001625, 3514384, 37707673625, 34750029807, 0⟩, ⟨2, 280, 3, 3514385, 4039017, 58048467265, 57186091295, 0⟩, ⟨0, 295, 3, 4039018, 4802248, 24701548555, 23703363554, 0⟩, ⟨11, 262, 2, 4802249, 5772028, 79064272115, 78340488099, 0⟩, ⟨11, 261, 2, 5772029, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_24 : List AQInterval := [⟨11, 265, 3, 3132696, 3713472, 21181623788, 20458884283, 0⟩, ⟨0, 287, 3, 3713473, 4315659, 65810896452, 64596663849, 0⟩, ⟨0, 301, 3, 4315660, 5074034, 18720522879, 17872587921, 0⟩, ⟨0, 277, 2, 5074035, 6000000, 191443703896, 190840207844, 0⟩]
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
private def ivs_g8_1_25 : List AQInterval := [⟨11, 268, 3, 3263767, 3872763, 10224288039, 9375020412, 0⟩, ⟨0, 291, 3, 3872764, 4540331, 50958334755, 49949447162, 0⟩, ⟨0, 305, 3, 4540332, 5263178, 0, 0, 0⟩, ⟨0, 277, 2, 5263179, 6000000, 143394562057, 142873430919, 0⟩]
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
private def ivs_g8_1_26 : List AQInterval := [⟨11, 271, 3, 3394838, 4006705, 2136265587, 1535475842, 0⟩, ⟨0, 294, 3, 4006706, 4711574, 31498200348, 30524670956, 0⟩, ⟨0, 308, 3, 4711575, 5358402, 0, 0, 0⟩, ⟨0, 278, 2, 5358403, 6000000, 133110707551, 132538459640, 0⟩]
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
private def ivs_g8_1_27 : List AQInterval := [⟨11, 274, 3, 3525909, 4081780, 0, 0, 0⟩, ⟨0, 295, 3, 4081781, 4793082, 2321452992, 1514587168, 0⟩, ⟨0, 309, 3, 4793083, 5377350, 0, 0, 0⟩, ⟨0, 278, 2, 5377351, 6000000, 146908446108, 146282158412, 0⟩]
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
private def ivs_g8_1_28 : List AQInterval := [⟨0, 287, 3, 3656980, 4164495, 116480286917, 114321351920, 0⟩, ⟨0, 297, 3, 4164496, 4880824, 0, 0, 0⟩, ⟨0, 310, 3, 4880825, 5392160, 0, 0, 0⟩, ⟨0, 279, 2, 5392161, 6000000, 157701459536, 156836631475, 0⟩]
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
private def ivs_g8_1_29 : List AQInterval := [⟨0, 292, 3, 3788051, 4456267, 91709492143, 90261204345, 0⟩, ⟨0, 303, 3, 4456268, 5136367, 0, 0, 0⟩, ⟨0, 313, 3, 5136368, 5441760, 0, 0, 0⟩, ⟨0, 279, 2, 5441761, 6000000, 152770663038, 152009586511, 0⟩]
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
private def ivs_g8_1_30 : List AQInterval := [⟨0, 296, 3, 3919122, 4672627, 69629594535, 68339813158, 0⟩, ⟨0, 307, 3, 4672628, 5270297, 0, 0, 0⟩, ⟨0, 314, 3, 5270298, 5416440, 0, 0, 0⟩, ⟨0, 279, 2, 5416441, 6000000, 175288267612, 174226960865, 0⟩]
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
private def ivs_g8_1_31 : List AQInterval := [⟨0, 299, 3, 4050193, 4856507, 39429014221, 38417565502, 0⟩, ⟨0, 309, 3, 4856508, 5311888, 0, 0, 0⟩, ⟨11, 264, 2, 5311889, 6000000, 15613149430, 15199134144, 0⟩]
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
private def ivs_g8_1_32 : List AQInterval := [⟨0, 302, 3, 4181264, 5022172, 14364972398, 13544489954, 0⟩, ⟨11, 261, 2, 5022173, 5509722, 69964363029, 68948890728, 0⟩, ⟨11, 264, 2, 5509723, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_33 : List AQInterval := [⟨0, 305, 3, 4312335, 5153798, 0, 0, 0⟩, ⟨11, 264, 2, 5153799, 5862654, 55377057916, 54583397245, 0⟩, ⟨11, 264, 2, 5862655, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_34 : List AQInterval := [⟨0, 309, 3, 4443406, 5241889, 394619926, 0, 0⟩, ⟨11, 266, 2, 5241890, 6000000, 53680848004, 53070267250, 0⟩]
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
private def ivs_g8_1_35 : List AQInterval := [⟨0, 310, 3, 4574477, 5209985, 0, 0, 0⟩, ⟨11, 265, 2, 5209986, 5860416, 62858951444, 61918495226, 0⟩, ⟨11, 265, 2, 5860417, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_36 : List AQInterval := [⟨8, 221, 2, 4705548, 5952407, 0, 0, 0⟩, ⟨8, 223, 2, 5952408, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_37 : List AQInterval := [⟨8, 223, 2, 4836619, 5963939, 0, 0, 0⟩, ⟨8, 184, 1, 5963940, 6000000, 104408899505, 104155948193, 0⟩]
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
private def ivs_g8_1_38 : List AQInterval := [⟨8, 223, 2, 4967690, 5871915, 0, 0, 0⟩, ⟨11, 265, 2, 5871916, 6000000, 6010507314, 5720098976, 0⟩]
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

private theorem hst_g8_1_39_21 : statsWU 235 83 41 = (351267, 48290935, 18834774, 7798853713) := groupStats_235_83_41
private def ivs_g8_1_39 : List AQInterval := [⟨21, 256, 2, 5098761, 5555397, 72632460637, 71078469167, 0⟩, ⟨21, 259, 2, 5555398, 6000000, 0, 0, 0⟩]
private def mask_g8_1_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (351267, 48290935, 18834774, 7798853713)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_39 : checkProfileCanon false 39 8 1 ivs_g8_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_39) (mask := mask_g8_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_21.symm)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_1_40_21 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) := groupStats_234_83_41
private def ivs_g8_1_40 : List AQInterval := [⟨21, 260, 2, 5229832, 5973376, 60932545790, 59895699975, 0⟩, ⟨21, 259, 2, 5973377, 6000000, 0, 0, 0⟩]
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
private def ivs_g8_1_41 : List AQInterval := [⟨21, 259, 2, 5360903, 6000000, 24098199601, 23651288165, 0⟩]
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
