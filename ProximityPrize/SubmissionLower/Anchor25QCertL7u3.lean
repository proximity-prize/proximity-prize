import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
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

private abbrev pB_g7_3_0 := baseRank_93_44
private abbrev pT_g7_3_0 := tailRank_93_44
private theorem hpT_g7_3_0 : buildWUTables 93 44 = (pB_g7_3_0, pT_g7_3_0) := rank_eq_93_44
private abbrev pB_g7_3_1 := baseRank_64_28
private abbrev pT_g7_3_1 := tailRank_64_28
private theorem hpT_g7_3_1 : buildWUTables 64 28 = (pB_g7_3_1, pT_g7_3_1) := rank_eq_64_28
private abbrev pB_g7_3_2 := baseRank_86_40
private abbrev pT_g7_3_2 := tailRank_86_40
private theorem hpT_g7_3_2 : buildWUTables 86 40 = (pB_g7_3_2, pT_g7_3_2) := rank_eq_86_40
private abbrev pB_g7_3_11 := baseRank_81_40
private abbrev pT_g7_3_11 := tailRank_81_40
private theorem hpT_g7_3_11 : buildWUTables 81 40 = (pB_g7_3_11, pT_g7_3_11) := rank_eq_81_40
private abbrev pB_g7_3_21 := baseRank_84_39
private abbrev pT_g7_3_21 := tailRank_84_39
private theorem hpT_g7_3_21 : buildWUTables 84 39 = (pB_g7_3_21, pT_g7_3_21) := rank_eq_84_39
private abbrev pB_g7_3_7 := baseRank_76_35
private abbrev pT_g7_3_7 := tailRank_76_35
private theorem hpT_g7_3_7 : buildWUTables 76 35 = (pB_g7_3_7, pT_g7_3_7) := rank_eq_76_35
private abbrev pB_g7_3_16 := baseRank_77_35
private abbrev pT_g7_3_16 := tailRank_77_35
private theorem hpT_g7_3_16 : buildWUTables 77 35 = (pB_g7_3_16, pT_g7_3_16) := rank_eq_77_35
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (pB_g7_3_7, pT_g7_3_7)
  | 16 => (pB_g7_3_16, pT_g7_3_16)
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 1 => (pB_g7_3_1, pT_g7_3_1)
  | 2 => (pB_g7_3_2, pT_g7_3_2)
  | 11 => (pB_g7_3_11, pT_g7_3_11)
  | 21 => (pB_g7_3_21, pT_g7_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_2 : statsWU 296 86 40 = (489458, 82650957, 27295586, 16667164487) := groupStats_296_86_40
private def ivs_g7_3_4 : List AQInterval := [⟨2, 255, 6, 513877, 1089288, 0, 0, 0⟩, ⟨2, 254, 5, 1089289, 1458424, 84420432041, 83628678664, 0⟩, ⟨2, 254, 5, 1458425, 1499918, 0, 0, 0⟩, ⟨2, 265, 5, 1499919, 1861965, 0, 0, 0⟩, ⟨2, 268, 5, 1861966, 1943651, 0, 0, 0⟩, ⟨2, 228, 1, 1943652, 6000000, 0, 0, 0⟩]
private def mask_g7_3_4 (i : Nat) : Bool := (i == 2)
private def pSt_g7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489458, 82650957, 27295586, 16667164487)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_4 : checkProfileCanon false 4 7 3 ivs_g7_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_4) (mask := mask_g7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_2.symm)
    (by intro i hi; unfold mask_g7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_4_2.symm)
    (by decide +kernel)

private theorem hst_g7_3_5_2 : statsWU 295 86 40 = (487531, 82080565, 27185665, 16498328455) := groupStats_295_86_40
private theorem hst_g7_3_5_11 : statsWU 279 81 40 = (412419, 65636900, 21707819, 12476532880) := groupStats_279_81_40
private def ivs_g7_3_5 : List AQInterval := [⟨11, 236, 5, 644948, 1038049, 77626232860, 76909269122, 0⟩, ⟨11, 237, 5, 1038050, 1281008, 0, 0, 0⟩, ⟨2, 257, 5, 1281009, 1602075, 0, 0, 0⟩, ⟨11, 244, 4, 1602076, 1971162, 42586716879, 42068864124, 0⟩, ⟨11, 245, 4, 1971163, 2029337, 22134741093, 21630561018, 0⟩, ⟨11, 232, 2, 2029338, 3579100, 288071330391, 287748313326, 0⟩, ⟨11, 230, 2, 3579101, 5708356, 0, 0, 0⟩, ⟨11, 233, 2, 5708357, 6000000, 0, 0, 0⟩]
private def mask_g7_3_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (487531, 82080565, 27185665, 16498328455)
  | 11 => (412419, 65636900, 21707819, 12476532880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_5 : checkProfileCanon false 5 7 3 ivs_g7_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_5) (mask := mask_g7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_5_2.symm | inr hi => subst hi; exact hst_g7_3_5_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_6_2 : statsWU 294 86 40 = (485604, 81512100, 27075744, 16330631280) := groupStats_294_86_40
private theorem hst_g7_3_6_11 : statsWU 278 81 40 = (410697, 65156462, 21615118, 12342490678) := groupStats_278_81_40
private def ivs_g7_3_6 : List AQInterval := [⟨11, 241, 5, 776019, 1237699, 56962232860, 56249370926, 0⟩, ⟨11, 242, 5, 1237700, 1434010, 0, 0, 0⟩, ⟨2, 263, 5, 1434011, 1786530, 0, 0, 0⟩, ⟨11, 249, 4, 1786531, 2211135, 26480708826, 25962856071, 0⟩, ⟨11, 250, 4, 2211136, 2271238, 5976733014, 5472552939, 0⟩, ⟨11, 219, 1, 2271239, 6000000, 401115670182, 400905110910, 0⟩]
private def mask_g7_3_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (485604, 81512100, 27075744, 16330631280)
  | 11 => (410697, 65156462, 21615118, 12342490678)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_6 : checkProfileCanon false 6 7 3 ivs_g7_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_6) (mask := mask_g7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_6_2.symm | inr hi => subst hi; exact hst_g7_3_6_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_7_2 : statsWU 293 86 40 = (483677, 80945562, 26965823, 16164069108) := groupStats_293_86_40
private theorem hst_g7_3_7_11 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) := groupStats_277_81_40
private def ivs_g7_3_7 : List AQInterval := [⟨11, 245, 5, 907090, 1488158, 11874291355, 11193601904, 0⟩, ⟨11, 246, 5, 1488159, 1535514, 0, 0, 0⟩, ⟨2, 267, 5, 1535515, 1889156, 0, 0, 0⟩, ⟨11, 253, 4, 1889157, 2307796, 53520644921, 52972054441, 0⟩, ⟨11, 253, 4, 2307797, 2399073, 0, 0, 0⟩, ⟨11, 237, 2, 2399074, 3960083, 269791326418, 269470360652, 0⟩, ⟨11, 234, 2, 3960084, 5833370, 0, 0, 0⟩, ⟨11, 236, 2, 5833371, 6000000, 0, 0, 0⟩]
private def mask_g7_3_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483677, 80945562, 26965823, 16164069108)
  | 11 => (408975, 64677746, 21522417, 12209407630)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_7 : checkProfileCanon false 7 7 3 ivs_g7_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_7) (mask := mask_g7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_7_2.symm | inr hi => subst hi; exact hst_g7_3_7_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_8_0 : statsWU 297 93 44 = (565875, 96765000, 34096605, 19635897000) := groupStats_297_93_44
private theorem hst_g7_3_8_11 : statsWU 276 81 40 = (407253, 64200752, 21429716, 12077280292) := groupStats_276_81_40
private def ivs_g7_3_8 : List AQInterval := [⟨11, 250, 5, 1038161, 1612054, 0, 0, 0⟩, ⟨11, 251, 5, 1612055, 1629289, 0, 0, 0⟩, ⟨0, 271, 5, 1629290, 1918854, 46941747199, 46041561212, 0⟩, ⟨0, 272, 5, 1918855, 1976471, 0, 0, 0⟩, ⟨11, 254, 4, 1976472, 2425254, 10396700784, 9878848029, 0⟩, ⟨11, 250, 3, 2425255, 3042333, 134262992608, 133836406580, 0⟩, ⟨11, 250, 3, 3042334, 3538684, 0, 0, 0⟩, ⟨11, 237, 2, 3538685, 6000000, 0, 0, 0⟩]
private def mask_g7_3_8 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (565875, 96765000, 34096605, 19635897000)
  | 11 => (407253, 64200752, 21429716, 12077280292)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_8 : checkProfileCanon false 8 7 3 ivs_g7_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_8) (mask := mask_g7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_8_0.symm | inr hi => subst hi; exact hst_g7_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_9_2 : statsWU 291 86 40 = (479823, 79818267, 26745981, 15834334357) := groupStats_291_86_40
private theorem hst_g7_3_9_11 : statsWU 275 81 40 = (405531, 63725480, 21337015, 11946105220) := groupStats_275_81_40
private def ivs_g7_3_9 : List AQInterval := [⟨2, 262, 5, 1169232, 1575215, 94148344990, 93320825486, 0⟩, ⟨2, 265, 5, 1575216, 1813719, 0, 0, 0⟩, ⟨11, 248, 4, 1813720, 2124536, 25366716879, 24852282294, 0⟩, ⟨11, 258, 4, 2124537, 2588566, 0, 0, 0⟩, ⟨11, 253, 3, 2588567, 3213015, 120486992608, 120063141116, 0⟩, ⟨11, 253, 3, 3213016, 3644725, 0, 0, 0⟩, ⟨11, 239, 2, 3644726, 6000000, 0, 0, 0⟩]
private def mask_g7_3_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (479823, 79818267, 26745981, 15834334357)
  | 11 => (405531, 63725480, 21337015, 11946105220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_9 : checkProfileCanon false 9 7 3 ivs_g7_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_9) (mask := mask_g7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_9_2.symm | inr hi => subst hi; exact hst_g7_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_10_2 : statsWU 290 86 40 = (477896, 79257510, 26636060, 15671154070) := groupStats_290_86_40
private theorem hst_g7_3_10_11 : statsWU 274 81 40 = (403809, 63251930, 21244314, 11815878970) := groupStats_274_81_40
private def ivs_g7_3_10 : List AQInterval := [⟨2, 269, 5, 1300303, 1880249, 16765977380, 15960916960, 0⟩, ⟨2, 269, 5, 1880250, 1903112, 0, 0, 0⟩, ⟨11, 253, 4, 1903113, 2268995, 53230644921, 52682112006, 0⟩, ⟨11, 252, 4, 2268996, 2314049, 8146716879, 7635700464, 0⟩, ⟨2, 273, 4, 2314050, 2759390, 17848083248, 17243718238, 0⟩, ⟨2, 274, 4, 2759391, 2808725, 0, 0, 0⟩, ⟨11, 258, 3, 2808726, 3476947, 110452980720, 110026401441, 0⟩, ⟨11, 256, 3, 3476948, 3754013, 0, 0, 0⟩, ⟨11, 240, 2, 3754014, 6000000, 0, 0, 0⟩]
private def mask_g7_3_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477896, 79257510, 26636060, 15671154070)
  | 11 => (403809, 63251930, 21244314, 11815878970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_10 : checkProfileCanon false 10 7 3 ivs_g7_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_10) (mask := mask_g7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_10_2.symm | inr hi => subst hi; exact hst_g7_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_11_2 : statsWU 289 86 40 = (475969, 78698680, 26526139, 15509093370) := groupStats_289_86_40
private theorem hst_g7_3_11_11 : statsWU 273 81 40 = (402087, 62780102, 21151613, 11686598098) := groupStats_273_81_40
private def ivs_g7_3_11 : List AQInterval := [⟨2, 273, 5, 1431374, 1942239, 0, 0, 0⟩, ⟨11, 253, 4, 1942240, 2253670, 53078644921, 52530142178, 0⟩, ⟨11, 254, 4, 2253671, 2393622, 0, 0, 0⟩, ⟨2, 275, 4, 2393623, 2841585, 0, 0, 0⟩, ⟨11, 256, 3, 2841586, 3463805, 68495028600, 68095786344, 0⟩, ⟨11, 257, 3, 3463806, 3713498, 0, 0, 0⟩, ⟨11, 242, 2, 3713499, 6000000, 0, 0, 0⟩]
private def mask_g7_3_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475969, 78698680, 26526139, 15509093370)
  | 11 => (402087, 62780102, 21151613, 11686598098)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_11 : checkProfileCanon false 11 7 3 ivs_g7_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_11) (mask := mask_g7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_11_2.symm | inr hi => subst hi; exact hst_g7_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_12_0 : statsWU 293 93 44 = (556875, 94105500, 33540825, 18850003500) := groupStats_293_93_44
private theorem hst_g7_3_12_2 : statsWU 288 86 40 = (474042, 78141777, 26416218, 15348148403) := groupStats_288_86_40
private theorem hst_g7_3_12_11 : statsWU 272 81 40 = (400365, 62309996, 21058912, 11558259160) := groupStats_272_81_40
private def ivs_g7_3_12 : List AQInterval := [⟨0, 274, 5, 1562445, 1753290, 102244047401, 101297380654, 0⟩, ⟨0, 277, 5, 1753291, 2093358, 0, 0, 0⟩, ⟨11, 256, 4, 2093359, 2469055, 0, 0, 0⟩, ⟨2, 277, 4, 2469056, 2914848, 0, 0, 0⟩, ⟨11, 257, 3, 2914849, 3475969, 70217022573, 69815045781, 0⟩, ⟨11, 257, 3, 3475970, 3591345, 0, 0, 0⟩, ⟨11, 243, 2, 3591346, 6000000, 0, 0, 0⟩]
private def mask_g7_3_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (556875, 94105500, 33540825, 18850003500)
  | 2 => (474042, 78141777, 26416218, 15348148403)
  | 11 => (400365, 62309996, 21058912, 11558259160)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_12 : checkProfileCanon false 12 7 3 ivs_g7_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_12) (mask := mask_g7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_12_2.symm | inr hi => subst hi; exact hst_g7_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_13_0 : statsWU 292 93 44 = (554625, 93446250, 33401880, 18656843250) := groupStats_292_93_44
private theorem hst_g7_3_13_11 : statsWU 271 81 40 = (398643, 61841612, 20966211, 11430858712) := groupStats_271_81_40
private def ivs_g7_3_13 : List AQInterval := [⟨0, 279, 5, 1693516, 2134601, 0, 0, 0⟩, ⟨0, 281, 5, 2134602, 2184427, 0, 0, 0⟩, ⟨11, 260, 4, 2184428, 2582447, 17420652846, 16882374441, 0⟩, ⟨11, 260, 4, 2582448, 2619238, 0, 0, 0⟩, ⟨0, 283, 4, 2619239, 3055715, 0, 0, 0⟩, ⟨0, 284, 4, 3055716, 3101301, 0, 0, 0⟩, ⟨11, 261, 3, 3101302, 3715309, 58183016556, 57781039764, 0⟩, ⟨11, 261, 3, 3715310, 3828001, 0, 0, 0⟩, ⟨11, 245, 2, 3828002, 6000000, 0, 0, 0⟩]
private def mask_g7_3_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554625, 93446250, 33401880, 18656843250)
  | 11 => (398643, 61841612, 20966211, 11430858712)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_13 : checkProfileCanon false 13 7 3 ivs_g7_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_13) (mask := mask_g7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_13_0.symm | inr hi => subst hi; exact hst_g7_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_14_0 : statsWU 291 93 44 = (552375, 92789250, 33262935, 18464999250) := groupStats_291_93_44
private theorem hst_g7_3_14_11 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) := groupStats_270_81_40
private def ivs_g7_3_14 : List AQInterval := [⟨0, 284, 5, 1824587, 2202838, 0, 0, 0⟩, ⟨11, 261, 4, 2202839, 2598240, 18452644921, 17911015439, 0⟩, ⟨11, 261, 4, 2598241, 2643236, 0, 0, 0⟩, ⟨0, 284, 4, 2643237, 3088999, 9623853672, 8929367280, 0⟩, ⟨0, 285, 4, 3089000, 3135035, 0, 0, 0⟩, ⟨11, 260, 3, 3135036, 3676219, 37551040680, 37162736568, 0⟩, ⟨11, 261, 3, 3676220, 3763651, 0, 0, 0⟩, ⟨11, 246, 2, 3763652, 6000000, 0, 0, 0⟩]
private def mask_g7_3_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552375, 92789250, 33262935, 18464999250)
  | 11 => (396921, 61374950, 20873510, 11304393310)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_14 : checkProfileCanon false 14 7 3 ivs_g7_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_14) (mask := mask_g7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_14_0.symm | inr hi => subst hi; exact hst_g7_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_15_0 : statsWU 290 93 44 = (550125, 92134500, 33123990, 18274467000) := groupStats_290_93_44
private theorem hst_g7_3_15_2 : statsWU 285 86 40 = (468261, 76482630, 26086455, 14871969360) := groupStats_285_86_40
private theorem hst_g7_3_15_11 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private def ivs_g7_3_15 : List AQInterval := [⟨11, 256, 4, 1955658, 2229931, 55276621283, 54718297951, 0⟩, ⟨11, 259, 4, 2229932, 2550771, 0, 0, 0⟩, ⟨2, 277, 4, 2550772, 2880758, 0, 0, 0⟩, ⟨0, 291, 4, 2880759, 3372666, 0, 0, 0⟩, ⟨11, 266, 3, 3372667, 4032278, 28889022573, 28495249389, 0⟩, ⟨11, 267, 3, 4032279, 4140741, 0, 0, 0⟩, ⟨11, 247, 2, 4140742, 6000000, 0, 0, 0⟩]
private def mask_g7_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550125, 92134500, 33123990, 18274467000)
  | 2 => (468261, 76482630, 26086455, 14871969360)
  | 11 => (395199, 60910010, 20780809, 11178859510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_15 : checkProfileCanon false 15 7 3 ivs_g7_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_15) (mask := mask_g7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_15_2.symm | inr hi => subst hi; exact hst_g7_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_16_0 : statsWU 289 93 44 = (547875, 91482000, 32985045, 18085242000) := groupStats_289_93_44
private theorem hst_g7_3_16_11 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) := groupStats_268_81_40
private def ivs_g7_3_16 : List AQInterval := [⟨11, 260, 4, 2086729, 2430961, 38056621283, 37501716121, 0⟩, ⟨11, 263, 4, 2430962, 2684561, 0, 0, 0⟩, ⟨0, 284, 4, 2684562, 3066638, 0, 0, 0⟩, ⟨0, 295, 4, 3066639, 3512016, 0, 0, 0⟩, ⟨11, 269, 3, 3512017, 4215116, 15113022573, 14721983925, 0⟩, ⟨11, 269, 3, 4215117, 4244136, 0, 0, 0⟩, ⟨11, 249, 2, 4244137, 6000000, 0, 0, 0⟩]
private def mask_g7_3_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (547875, 91482000, 32985045, 18085242000)
  | 11 => (393477, 60446792, 20688108, 11054253868)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_16 : checkProfileCanon false 16 7 3 ivs_g7_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_16) (mask := mask_g7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_16_0.symm | inr hi => subst hi; exact hst_g7_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_17_0 : statsWU 288 93 44 = (545625, 90831750, 32846100, 17897319750) := groupStats_288_93_44
private theorem hst_g7_3_17_11 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) := groupStats_267_81_40
private def ivs_g7_3_17 : List AQInterval := [⟨11, 265, 4, 2217800, 2730738, 0, 0, 0⟩, ⟨11, 266, 4, 2730739, 2757495, 0, 0, 0⟩, ⟨0, 288, 4, 2757496, 3163122, 69850972583, 69116821921, 0⟩, ⟨0, 287, 4, 3163123, 3188842, 0, 0, 0⟩, ⟨11, 260, 3, 3188843, 3625921, 37551040680, 37162736568, 0⟩, ⟨11, 262, 3, 3625922, 3783742, 3367064916, 2995168020, 0⟩, ⟨11, 275, 3, 3783743, 4523592, 6631004556, 6234496836, 0⟩, ⟨11, 250, 2, 4523593, 6000000, 0, 0, 0⟩]
private def mask_g7_3_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545625, 90831750, 32846100, 17897319750)
  | 11 => (391755, 59985296, 20595407, 10930572940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_17 : checkProfileCanon false 17 7 3 ivs_g7_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_17) (mask := mask_g7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_17_0.symm | inr hi => subst hi; exact hst_g7_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_18_0 : statsWU 287 93 44 = (543375, 90183750, 32707155, 17710695750) := groupStats_287_93_44
private theorem hst_g7_3_18_1 : statsWU 192 64 28 = (172753, 19249620, 7095546, 2533941004) := groupStats_192_64_28
private theorem hst_g7_3_18_2 : statsWU 282 86 40 = (462480, 74840826, 25756692, 14405693170) := groupStats_282_86_40
private theorem hst_g7_3_18_11 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) := groupStats_266_81_40
private def ivs_g7_3_18 : List AQInterval := [⟨2, 279, 4, 2348871, 2803924, 70023994947, 69378101355, 0⟩, ⟨2, 279, 4, 2803925, 2922837, 0, 0, 0⟩, ⟨0, 290, 4, 2922838, 3301272, 0, 0, 0⟩, ⟨11, 264, 3, 3301273, 3769204, 63424998575, 63014842789, 0⟩, ⟨11, 264, 3, 3769205, 3908951, 6663052788, 6285686820, 0⟩, ⟨1, 199, 2, 3908952, 4663437, 17820493327, 17696533253, 0⟩, ⟨1, 199, 2, 4663438, 4732991, 0, 0, 0⟩, ⟨1, 168, 1, 4732992, 6000000, 0, 0, 0⟩]
private def mask_g7_3_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543375, 90183750, 32707155, 17710695750)
  | 1 => (172753, 19249620, 7095546, 2533941004)
  | 2 => (462480, 74840826, 25756692, 14405693170)
  | 11 => (390033, 59525522, 20502706, 10807813282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_18 : checkProfileCanon false 18 7 3 ivs_g7_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_18) (mask := mask_g7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_18_2.symm | inr hi => subst hi; exact hst_g7_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_19_0 : statsWU 286 93 44 = (541125, 89538000, 32568210, 17525365500) := groupStats_286_93_44
private theorem hst_g7_3_19_1 : statsWU 191 64 28 = (171680, 19043604, 7050248, 2494385932) := groupStats_191_64_28
private theorem hst_g7_3_19_2 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) := groupStats_281_86_40
private theorem hst_g7_3_19_11 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) := groupStats_265_81_40
private def ivs_g7_3_19 : List AQInterval := [⟨2, 280, 4, 2479942, 2792983, 71252786238, 70603282725, 0⟩, ⟨2, 283, 4, 2792984, 3058526, 142430030, 0, 0⟩, ⟨0, 294, 4, 3058527, 3442254, 0, 0, 0⟩, ⟨11, 267, 3, 3442255, 4029660, 30623016556, 30226510424, 0⟩, ⟨11, 267, 3, 4029661, 4087450, 0, 0, 0⟩, ⟨1, 202, 2, 4087451, 4950899, 0, 0, 0⟩, ⟨1, 168, 1, 4950900, 6000000, 0, 0, 0⟩]
private def mask_g7_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541125, 89538000, 32568210, 17525365500)
  | 1 => (171680, 19043604, 7050248, 2494385932)
  | 2 => (460553, 74297412, 25646771, 14252450422)
  | 11 => (388311, 59067470, 20410005, 10685971450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_19 : checkProfileCanon false 19 7 3 ivs_g7_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_19) (mask := mask_g7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_19_2.symm | inr hi => subst hi; exact hst_g7_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_20_0 : statsWU 285 93 44 = (538875, 88894500, 32429265, 17341324500) := groupStats_285_93_44
private theorem hst_g7_3_20_1 : statsWU 190 64 28 = (170607, 18838661, 7004950, 2455241819) := groupStats_190_64_28
private theorem hst_g7_3_20_2 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) := groupStats_280_86_40
private theorem hst_g7_3_20_11 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) := groupStats_264_81_40
private def ivs_g7_3_20 : List AQInterval := [⟨2, 285, 4, 2611013, 3102613, 0, 0, 0⟩, ⟨0, 297, 4, 3102614, 3533615, 68562568, 0, 0⟩, ⟨11, 268, 3, 3533616, 4113926, 13391028600, 13002724488, 0⟩, ⟨11, 270, 3, 4113927, 4250880, 0, 0, 0⟩, ⟨1, 205, 2, 4250881, 5147904, 0, 0, 0⟩, ⟨1, 169, 1, 5147905, 6000000, 0, 0, 0⟩]
private def mask_g7_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (538875, 88894500, 32429265, 17341324500)
  | 1 => (170607, 18838661, 7004950, 2455241819)
  | 2 => (458626, 73755925, 25536850, 14100292575)
  | 11 => (386589, 58611140, 20317304, 10565044000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_20 : checkProfileCanon false 20 7 3 ivs_g7_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_20) (mask := mask_g7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_2.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_20_2.symm | inr hi => subst hi; exact hst_g7_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_21_0 : statsWU 284 93 44 = (536625, 88253250, 32290320, 17158568250) := groupStats_284_93_44
private theorem hst_g7_3_21_1 : statsWU 189 64 28 = (169534, 18634791, 6959652, 2416506519) := groupStats_189_64_28
private theorem hst_g7_3_21_11 : statsWU 263 81 40 = (384867, 58156532, 20224603, 10445027488) := groupStats_263_81_40
private def ivs_g7_3_21 : List AQInterval := [⟨0, 290, 4, 2742084, 3241170, 25412592702, 24691942422, 0⟩, ⟨0, 292, 4, 3241171, 3341591, 0, 0, 0⟩, ⟨11, 264, 3, 3341592, 3714773, 63164998575, 62754894399, 0⟩, ⟨11, 272, 3, 3714774, 4346421, 0, 0, 0⟩, ⟨1, 206, 2, 4346422, 5200283, 0, 0, 0⟩, ⟨1, 171, 1, 5200284, 6000000, 0, 0, 0⟩]
private def mask_g7_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536625, 88253250, 32290320, 17158568250)
  | 1 => (169534, 18634791, 6959652, 2416506519)
  | 11 => (384867, 58156532, 20224603, 10445027488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_21 : checkProfileCanon false 21 7 3 ivs_g7_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_21) (mask := mask_g7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_21_1.symm | inr hi => subst hi; exact hst_g7_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_22_0 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) := groupStats_283_93_44
private theorem hst_g7_3_22_1 : statsWU 188 64 28 = (168461, 18431994, 6914354, 2378177886) := groupStats_188_64_28
private theorem hst_g7_3_22_11 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) := groupStats_262_81_40
private def ivs_g7_3_22 : List AQInterval := [⟨0, 297, 4, 2873155, 3406347, 43374122834, 42623506597, 0⟩, ⟨0, 296, 4, 3406348, 3469689, 0, 0, 0⟩, ⟨11, 267, 3, 3469690, 3916306, 49388998575, 48981628935, 0⟩, ⟨11, 266, 3, 3916307, 3973079, 0, 0, 0⟩, ⟨1, 200, 2, 3973080, 4686692, 19788490778, 19663274596, 0⟩, ⟨1, 200, 2, 4686693, 4772745, 0, 0, 0⟩, ⟨0, 275, 2, 4772746, 5970861, 305458326831, 305073782706, 0⟩, ⟨0, 275, 2, 5970862, 6000000, 0, 0, 0⟩]
private def mask_g7_3_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534375, 87614250, 32151375, 16977092250)
  | 1 => (168461, 18431994, 6914354, 2378177886)
  | 11 => (383145, 57703646, 20131902, 10325918470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_22 : checkProfileCanon false 22 7 3 ivs_g7_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_22) (mask := mask_g7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_22_1.symm | inr hi => subst hi; exact hst_g7_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_23_0 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) := groupStats_282_93_44
private theorem hst_g7_3_23_1 : statsWU 187 64 28 = (167388, 18230270, 6869056, 2340253774) := groupStats_187_64_28
private theorem hst_g7_3_23_11 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) := groupStats_261_81_40
private def ivs_g7_3_23 : List AQInterval := [⟨0, 300, 4, 3004226, 3564220, 0, 0, 0⟩, ⟨0, 301, 4, 3564221, 3583958, 0, 0, 0⟩, ⟨11, 268, 3, 3583959, 4068984, 13371028600, 12982728458, 0⟩, ⟨11, 269, 3, 4068985, 4148499, 0, 0, 0⟩, ⟨1, 203, 2, 4148500, 4928500, 11574088239, 11448883173, 0⟩, ⟨1, 203, 2, 4928501, 4986508, 0, 0, 0⟩, ⟨11, 263, 2, 4986509, 6000000, 90431350389, 90155504070, 0⟩]
private def mask_g7_3_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532125, 86977500, 32012430, 16796892000)
  | 1 => (167388, 18230270, 6869056, 2340253774)
  | 11 => (381423, 57252482, 20039201, 10207713502)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_23 : checkProfileCanon false 23 7 3 ivs_g7_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_23) (mask := mask_g7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_23_1.symm | inr hi => subst hi; exact hst_g7_3_23_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_24_0 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) := groupStats_281_93_44
private theorem hst_g7_3_24_1 : statsWU 186 64 28 = (166315, 18029619, 6823758, 2302732037) := groupStats_186_64_28
private theorem hst_g7_3_24_11 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) := groupStats_260_81_40
private def ivs_g7_3_24 : List AQInterval := [⟨0, 301, 4, 3135297, 3549948, 0, 0, 0⟩, ⟨11, 266, 3, 3549949, 3930937, 9991040680, 9608207228, 0⟩, ⟨11, 269, 3, 3930938, 4131868, 0, 0, 0⟩, ⟨1, 201, 2, 4131869, 4829589, 0, 0, 0⟩, ⟨0, 310, 3, 4829590, 5675168, 0, 0, 0⟩, ⟨0, 319, 3, 5675169, 6000000, 0, 0, 0⟩]
private def mask_g7_3_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529875, 86343000, 31873485, 16617963000)
  | 1 => (166315, 18029619, 6823758, 2302732037)
  | 11 => (379701, 56803040, 19946500, 10090409140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_24 : checkProfileCanon false 24 7 3 ivs_g7_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_24) (mask := mask_g7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_24_1.symm | inr hi => subst hi; exact hst_g7_3_24_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_25_0 : statsWU 280 93 44 = (527625, 85710750, 31734540, 16440300750) := groupStats_280_93_44
private theorem hst_g7_3_25_1 : statsWU 185 64 28 = (165242, 17830041, 6778460, 2265610529) := groupStats_185_64_28
private theorem hst_g7_3_25_11 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) := groupStats_259_81_40
private def ivs_g7_3_25 : List AQInterval := [⟨0, 300, 4, 3266368, 3499483, 0, 0, 0⟩, ⟨11, 266, 3, 3499484, 3808762, 47279004556, 46874428208, 0⟩, ⟨11, 267, 3, 3808763, 3979970, 0, 0, 0⟩, ⟨1, 199, 2, 3979971, 4591496, 17439693327, 17315780496, 0⟩, ⟨1, 199, 2, 4591497, 4658635, 0, 0, 0⟩, ⟨0, 306, 3, 4658636, 5492411, 0, 0, 0⟩, ⟨0, 319, 3, 5492412, 5997246, 0, 0, 0⟩, ⟨0, 320, 3, 5997247, 6000000, 0, 0, 0⟩]
private def mask_g7_3_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527625, 85710750, 31734540, 16440300750)
  | 1 => (165242, 17830041, 6778460, 2265610529)
  | 11 => (377979, 56355320, 19853799, 9974001940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_25 : checkProfileCanon false 25 7 3 ivs_g7_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_25) (mask := mask_g7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_25_1.symm | inr hi => subst hi; exact hst_g7_3_25_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_26_0 : statsWU 279 93 44 = (525375, 85080750, 31595595, 16263900750) := groupStats_279_93_44
private theorem hst_g7_3_26_1 : statsWU 184 64 28 = (164169, 17631536, 6733162, 2228887104) := groupStats_184_64_28
private theorem hst_g7_3_26_16 : statsWU 241 77 35 = (315018, 43821042, 15654366, 7224021672) := groupStats_241_77_35
private def ivs_g7_3_26 : List AQInterval := [⟨0, 302, 4, 3397439, 3458845, 0, 0, 0⟩, ⟨16, 257, 3, 3458846, 4009311, 30539937473, 30193725286, 0⟩, ⟨1, 199, 2, 4009312, 4639600, 3148498454, 3028394044, 0⟩, ⟨0, 306, 3, 4639601, 5482952, 0, 0, 0⟩, ⟨1, 181, 1, 5482953, 6000000, 123215848584, 123140449947, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || (((i == 16))))
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525375, 85080750, 31595595, 16263900750)
  | 1 => (164169, 17631536, 6733162, 2228887104)
  | 16 => (315018, 43821042, 15654366, 7224021672)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon false 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_16.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_26_1.symm | inr hi => subst hi; exact hst_g7_3_26_16.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_0 : statsWU 278 93 44 = (523125, 84453000, 31456650, 16088758500) := groupStats_278_93_44
private theorem hst_g7_3_27_11 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_40
private def ivs_g7_3_27 : List AQInterval := [⟨11, 265, 3, 3528510, 3684608, 45299010550, 44897206850, 0⟩, ⟨11, 267, 3, 3684609, 3884909, 30113016556, 29716611659, 0⟩, ⟨11, 267, 3, 3884910, 3927148, 11563034636, 11177489674, 0⟩, ⟨11, 274, 3, 3927149, 4358907, 0, 0, 0⟩, ⟨0, 299, 3, 4358908, 5125712, 5016278760, 4491123984, 0⟩, ⟨0, 315, 3, 5125713, 5840616, 0, 0, 0⟩, ⟨0, 320, 3, 5840617, 6000000, 0, 0, 0⟩]
private def mask_g7_3_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (523125, 84453000, 31456650, 16088758500)
  | 11 => (374535, 55465046, 19668397, 9743865250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_27 : checkProfileCanon false 27 7 3 ivs_g7_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_27) (mask := mask_g7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_27_0.symm | inr hi => subst hi; exact hst_g7_3_27_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_28_0 : statsWU 277 93 44 = (520875, 83827500, 31317705, 15914869500) := groupStats_277_93_44
private theorem hst_g7_3_28_1 : statsWU 182 64 28 = (162023, 17237745, 6642566, 2156625919) := groupStats_182_64_28
private theorem hst_g7_3_28_11 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) := groupStats_256_81_40
private def ivs_g7_3_28 : List AQInterval := [⟨11, 271, 3, 3659581, 4048882, 36178992608, 35771876254, 0⟩, ⟨11, 272, 3, 4048883, 4237736, 0, 0, 0⟩, ⟨1, 202, 2, 4237737, 4861660, 0, 0, 0⟩, ⟨0, 310, 3, 4861661, 5637302, 0, 0, 0⟩, ⟨0, 321, 3, 5637303, 6000000, 0, 0, 0⟩]
private def mask_g7_3_28 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520875, 83827500, 31317705, 15914869500)
  | 1 => (162023, 17237745, 6642566, 2156625919)
  | 11 => (372813, 55022492, 19575696, 9630128872)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_28 : checkProfileCanon false 28 7 3 ivs_g7_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_28) (mask := mask_g7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_28_1.symm | inr hi => subst hi; exact hst_g7_3_28_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_29_0 : statsWU 276 93 44 = (518625, 83204250, 31178760, 15742229250) := groupStats_276_93_44
private theorem hst_g7_3_29_1 : statsWU 181 64 28 = (160950, 17042459, 6597268, 2121083867) := groupStats_181_64_28
private theorem hst_g7_3_29_11 : statsWU 255 81 40 = (371091, 54581660, 19482995, 9517275880) := groupStats_255_81_40
private def ivs_g7_3_29 : List AQInterval := [⟨11, 275, 3, 3790652, 4268712, 23932986656, 23525938189, 0⟩, ⟨11, 275, 3, 4268713, 4371306, 0, 0, 0⟩, ⟨1, 205, 2, 4371307, 5062563, 0, 0, 0⟩, ⟨0, 314, 3, 5062564, 5781217, 0, 0, 0⟩, ⟨0, 321, 3, 5781218, 5995318, 0, 0, 0⟩, ⟨0, 322, 3, 5995319, 6000000, 0, 0, 0⟩]
private def mask_g7_3_29 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518625, 83204250, 31178760, 15742229250)
  | 1 => (160950, 17042459, 6597268, 2121083867)
  | 11 => (371091, 54581660, 19482995, 9517275880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_29 : checkProfileCanon false 29 7 3 ivs_g7_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_29) (mask := mask_g7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_29_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_29_1.symm | inr hi => subst hi; exact hst_g7_3_29_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_30_0 : statsWU 275 93 44 = (516375, 82583250, 31039815, 15570833250) := groupStats_275_93_44
private def ivs_g7_3_30 : List AQInterval := [⟨0, 288, 3, 3921723, 4213082, 160299448306, 159742938470, 0⟩, ⟨0, 289, 3, 4213083, 4435518, 5022732632, 4518964246, 0⟩, ⟨0, 300, 3, 4435519, 5150304, 0, 0, 0⟩, ⟨0, 315, 3, 5150305, 5804867, 0, 0, 0⟩, ⟨0, 322, 3, 5804868, 5995119, 0, 0, 0⟩, ⟨0, 323, 3, 5995120, 6000000, 0, 0, 0⟩]
private def mask_g7_3_30 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516375, 82583250, 31039815, 15570833250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_30 : checkProfileCanon false 30 7 3 ivs_g7_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_30) (mask := mask_g7_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_30_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_31_0 : statsWU 274 93 44 = (514125, 81964500, 30900870, 15400677000) := groupStats_274_93_44
private def ivs_g7_3_31 : List AQInterval := [⟨0, 294, 3, 4052794, 4574019, 142078625672, 141515390656, 0⟩, ⟨0, 294, 3, 4574020, 4790005, 0, 0, 0⟩, ⟨0, 307, 3, 4790006, 5478143, 0, 0, 0⟩, ⟨0, 320, 3, 5478144, 5938587, 0, 0, 0⟩, ⟨0, 279, 2, 5938588, 6000000, 166530357666, 166175290791, 0⟩]
private def mask_g7_3_31 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514125, 81964500, 30900870, 15400677000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_31 : checkProfileCanon false 31 7 3 ivs_g7_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_31) (mask := mask_g7_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_31_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_32_0 : statsWU 273 93 44 = (511875, 81348000, 30761925, 15231756000) := groupStats_273_93_44
private def ivs_g7_3_32 : List AQInterval := [⟨0, 299, 3, 4183865, 4848928, 120177810696, 119611347276, 0⟩, ⟨0, 298, 3, 4848929, 5021013, 0, 0, 0⟩, ⟨0, 313, 3, 5021014, 5707627, 0, 0, 0⟩, ⟨0, 280, 2, 5707628, 6000000, 171627952509, 171270205884, 0⟩]
private def mask_g7_3_32 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511875, 81348000, 30761925, 15231756000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_32 : checkProfileCanon false 32 7 3 ivs_g7_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_32) (mask := mask_g7_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_32_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_33_0 : statsWU 272 93 44 = (509625, 80733750, 30622980, 15064065750) := groupStats_272_93_44
private def ivs_g7_3_33 : List AQInterval := [⟨0, 301, 3, 4314936, 5091422, 49688240740, 49142449904, 0⟩, ⟨0, 302, 3, 5091423, 5217895, 0, 0, 0⟩, ⟨0, 316, 3, 5217896, 5794782, 0, 0, 0⟩, ⟨0, 280, 2, 5794783, 6000000, 203419942214, 203054164279, 0⟩]
private def mask_g7_3_33 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509625, 80733750, 30622980, 15064065750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_33 : checkProfileCanon false 33 7 3 ivs_g7_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_33) (mask := mask_g7_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_33_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_34_0 : statsWU 271 93 44 = (507375, 80121750, 30484035, 14897601750) := groupStats_271_93_44
private def ivs_g7_3_34 : List AQInterval := [⟨0, 304, 3, 4446007, 5271592, 20888240740, 20346022904, 0⟩, ⟨0, 305, 3, 5271593, 5350613, 0, 0, 0⟩, ⟨0, 318, 3, 5350614, 5833864, 0, 0, 0⟩, ⟨0, 280, 2, 5833865, 6000000, 203371942214, 203006170234, 0⟩]
private def mask_g7_3_34 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507375, 80121750, 30484035, 14897601750)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_34 : checkProfileCanon false 34 7 3 ivs_g7_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_34) (mask := mask_g7_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_34_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_35_0 : statsWU 270 93 44 = (505125, 79512000, 30345090, 14732359500) := groupStats_270_93_44
private def ivs_g7_3_35 : List AQInterval := [⟨0, 307, 3, 4577078, 5428613, 0, 0, 0⟩, ⟨0, 308, 3, 5428614, 5472660, 0, 0, 0⟩, ⟨0, 319, 3, 5472661, 5831033, 0, 0, 0⟩, ⟨0, 281, 2, 5831034, 6000000, 208379937078, 208011504801, 0⟩]
private def mask_g7_3_35 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505125, 79512000, 30345090, 14732359500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_35 : checkProfileCanon false 35 7 3 ivs_g7_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_35) (mask := mask_g7_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_35_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_36_0 : statsWU 269 93 44 = (502875, 78904500, 30206145, 14568334500) := groupStats_269_93_44
private def ivs_g7_3_36 : List AQInterval := [⟨0, 312, 3, 4708149, 5595198, 8379403245, 7823851767, 0⟩, ⟨0, 312, 3, 5595199, 5613453, 0, 0, 0⟩, ⟨0, 320, 3, 5613454, 5805882, 0, 0, 0⟩, ⟨0, 281, 2, 5805883, 6000000, 208264737078, 207896319093, 0⟩]
private def mask_g7_3_36 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502875, 78904500, 30206145, 14568334500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_36 : checkProfileCanon false 36 7 3 ivs_g7_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_36) (mask := mask_g7_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_36_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_37_0 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) := groupStats_268_93_44
private def ivs_g7_3_37 : List AQInterval := [⟨0, 315, 3, 4839220, 5688687, 0, 0, 0⟩, ⟨0, 318, 3, 5688688, 5752061, 0, 0, 0⟩, ⟨0, 283, 2, 5752062, 6000000, 218143126831, 217769415248, 0⟩]
private def mask_g7_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500625, 78299250, 30067200, 14405522250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_37 : checkProfileCanon false 37 7 3 ivs_g7_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_37) (mask := mask_g7_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_38_0 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) := groupStats_267_93_44
private theorem hst_g7_3_38_7 : statsWU 185 76 35 = (223776, 24758370, 10884300, 3176037270) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 76 35 = (57456, 3053610, 2508240, 175873950)) (by decide +kernel : tailPlate 76 35 = (1512, 76146)) (by decide +kernel)
private def ivs_g7_3_38 : List AQInterval := [⟨0, 318, 3, 4970291, 5710625, 0, 0, 0⟩, ⟨7, 220, 2, 5710626, 6000000, 0, 0, 0⟩]
private def mask_g7_3_38 (i : Nat) : Bool := (i == 0) || (((i == 7)))
private def pSt_g7_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498375, 77696250, 29928255, 14243918250)
  | 7 => (223776, 24758370, 10884300, 3176037270)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_38 : checkProfileCanon false 38 7 3 ivs_g7_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_38) (mask := mask_g7_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_7.symm)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_38_0.symm | inr hi => subst hi; exact hst_g7_3_38_7.symm)
    (by decide +kernel)

private theorem hst_g7_3_39_0 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) := groupStats_266_93_44
private theorem hst_g7_3_39_11 : statsWU 245 81 40 = (353871, 50268050, 18555985, 8436574510) := groupStats_245_81_40
private def ivs_g7_3_39 : List AQInterval := [⟨0, 317, 3, 5101362, 5660870, 0, 0, 0⟩, ⟨11, 267, 2, 5660871, 6000000, 69437350389, 69165671379, 0⟩]
private def mask_g7_3_39 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496125, 77095500, 29789310, 14083518000)
  | 11 => (353871, 50268050, 18555985, 8436574510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_39 : checkProfileCanon false 39 7 3 ivs_g7_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_39) (mask := mask_g7_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_39_0.symm | inr hi => subst hi; exact hst_g7_3_39_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_40_0 : statsWU 265 93 44 = (493875, 76497000, 29650365, 13924317000) := groupStats_265_93_44
private theorem hst_g7_3_40_11 : statsWU 244 81 40 = (352149, 49846160, 18463284, 8333211460) := groupStats_244_81_40
private def ivs_g7_3_40 : List AQInterval := [⟨0, 316, 3, 5232433, 5609263, 0, 0, 0⟩, ⟨11, 267, 2, 5609264, 6000000, 69327350389, 69055693214, 0⟩]
private def mask_g7_3_40 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g7_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493875, 76497000, 29650365, 13924317000)
  | 11 => (352149, 49846160, 18463284, 8333211460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_40 : checkProfileCanon false 40 7 3 ivs_g7_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_40) (mask := mask_g7_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_40_0.symm | inr hi => subst hi; exact hst_g7_3_40_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_41_21 : statsWU 233 84 39 = (353280, 48291260, 19110520, 7740813300) := groupStats_233_84_39
private def ivs_g7_3_41 : List AQInterval := [⟨21, 259, 2, 5363504, 6000000, 58357351035, 58088127867, 0⟩]
private def mask_g7_3_41 (i : Nat) : Bool := (i == 21)
private def pSt_g7_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (353280, 48291260, 19110520, 7740813300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_41 : checkProfileCanon false 41 7 3 ivs_g7_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_41) (mask := mask_g7_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_21.symm)
    (by intro i hi; unfold mask_g7_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_41_21.symm)
    (by decide +kernel)

theorem groupLo_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g7_3_4, hpr_g7_3_4⟩
  | 5 => exact ⟨ivs_g7_3_5, hpr_g7_3_5⟩
  | 6 => exact ⟨ivs_g7_3_6, hpr_g7_3_6⟩
  | 7 => exact ⟨ivs_g7_3_7, hpr_g7_3_7⟩
  | 8 => exact ⟨ivs_g7_3_8, hpr_g7_3_8⟩
  | 9 => exact ⟨ivs_g7_3_9, hpr_g7_3_9⟩
  | 10 => exact ⟨ivs_g7_3_10, hpr_g7_3_10⟩
  | 11 => exact ⟨ivs_g7_3_11, hpr_g7_3_11⟩
  | 12 => exact ⟨ivs_g7_3_12, hpr_g7_3_12⟩
  | 13 => exact ⟨ivs_g7_3_13, hpr_g7_3_13⟩
  | 14 => exact ⟨ivs_g7_3_14, hpr_g7_3_14⟩
  | 15 => exact ⟨ivs_g7_3_15, hpr_g7_3_15⟩
  | 16 => exact ⟨ivs_g7_3_16, hpr_g7_3_16⟩
  | 17 => exact ⟨ivs_g7_3_17, hpr_g7_3_17⟩
  | 18 => exact ⟨ivs_g7_3_18, hpr_g7_3_18⟩
  | 19 => exact ⟨ivs_g7_3_19, hpr_g7_3_19⟩
  | 20 => exact ⟨ivs_g7_3_20, hpr_g7_3_20⟩
  | 21 => exact ⟨ivs_g7_3_21, hpr_g7_3_21⟩
  | 22 => exact ⟨ivs_g7_3_22, hpr_g7_3_22⟩
  | 23 => exact ⟨ivs_g7_3_23, hpr_g7_3_23⟩
  | 24 => exact ⟨ivs_g7_3_24, hpr_g7_3_24⟩
  | 25 => exact ⟨ivs_g7_3_25, hpr_g7_3_25⟩
  | 26 => exact ⟨ivs_g7_3_26, hpr_g7_3_26⟩
  | 27 => exact ⟨ivs_g7_3_27, hpr_g7_3_27⟩
  | 28 => exact ⟨ivs_g7_3_28, hpr_g7_3_28⟩
  | 29 => exact ⟨ivs_g7_3_29, hpr_g7_3_29⟩
  | 30 => exact ⟨ivs_g7_3_30, hpr_g7_3_30⟩
  | 31 => exact ⟨ivs_g7_3_31, hpr_g7_3_31⟩
  | 32 => exact ⟨ivs_g7_3_32, hpr_g7_3_32⟩
  | 33 => exact ⟨ivs_g7_3_33, hpr_g7_3_33⟩
  | 34 => exact ⟨ivs_g7_3_34, hpr_g7_3_34⟩
  | 35 => exact ⟨ivs_g7_3_35, hpr_g7_3_35⟩
  | 36 => exact ⟨ivs_g7_3_36, hpr_g7_3_36⟩
  | 37 => exact ⟨ivs_g7_3_37, hpr_g7_3_37⟩
  | 38 => exact ⟨ivs_g7_3_38, hpr_g7_3_38⟩
  | 39 => exact ⟨ivs_g7_3_39, hpr_g7_3_39⟩
  | 40 => exact ⟨ivs_g7_3_40, hpr_g7_3_40⟩
  | 41 => exact ⟨ivs_g7_3_41, hpr_g7_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
