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
private def pTbl_g7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g7_3_0, pT_g7_3_0)
  | 1 => (pB_g7_3_1, pT_g7_3_1)
  | 2 => (pB_g7_3_2, pT_g7_3_2)
  | 11 => (pB_g7_3_11, pT_g7_3_11)
  | 21 => (pB_g7_3_21, pT_g7_3_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g7_3_4_2 : statsWU 296 86 40 = (489458, 82650957, 27295586, 16667164487) := groupStats_296_86_40
private def ivs_g7_3_4 : List AQInterval := [⟨2, 255, 6, 513877, 1094693, 0, 0, 0⟩, ⟨2, 254, 5, 1094694, 1470357, 71665862586, 70086282755, 0⟩, ⟨2, 265, 5, 1470358, 1864830, 0, 0, 0⟩, ⟨2, 228, 1, 1864831, 6000000, 786827938357, 786452039880, 0⟩]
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
private def ivs_g7_3_5 : List AQInterval := [⟨11, 237, 5, 644948, 1199404, 52368912197, 50942650604, 0⟩, ⟨2, 257, 5, 1199405, 1588414, 32827654147, 31636643903, 0⟩, ⟨11, 245, 4, 1588415, 1993093, 62302361843, 61082573871, 0⟩, ⟨11, 230, 2, 1993094, 3443383, 279381666181, 278913490601, 0⟩, ⟨11, 285, 3, 3443384, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_6 : List AQInterval := [⟨11, 242, 5, 776019, 1374443, 32126274687, 30956138423, 0⟩, ⟨2, 263, 5, 1374444, 1769553, 22866797016, 20527030185, 0⟩, ⟨11, 250, 4, 1769554, 2231963, 42055327084, 40829614823, 0⟩, ⟨11, 216, 1, 2231964, 6000000, 365841880327, 365558370047, 0⟩]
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
private def ivs_g7_3_7 : List AQInterval := [⟨11, 246, 5, 907090, 1516913, 11509167526, 10528144467, 0⟩, ⟨2, 267, 5, 1516914, 1892348, 0, 0, 0⟩, ⟨11, 253, 4, 1892349, 2373949, 25760571481, 24801491435, 0⟩, ⟨11, 234, 2, 2373950, 4082752, 215333931228, 214874130565, 0⟩, ⟨11, 289, 3, 4082753, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_8 : List AQInterval := [⟨11, 251, 5, 1038161, 1631345, 1717494359, 757439514, 0⟩, ⟨0, 272, 5, 1631346, 1956968, 41523645899, 40149125303, 0⟩, ⟨11, 254, 4, 1956969, 2429696, 9673686600, 8895912325, 0⟩, ⟨11, 250, 3, 2429697, 3146606, 108295151884, 107679453783, 0⟩, ⟨11, 237, 2, 3146607, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_9 : List AQInterval := [⟨2, 265, 5, 1169232, 1751752, 49233822349, 47833157610, 0⟩, ⟨11, 248, 4, 1751753, 2109055, 41103236162, 39924861787, 0⟩, ⟨11, 258, 4, 2109056, 2592275, 0, 0, 0⟩, ⟨11, 253, 3, 2592276, 3309382, 96373223697, 95760695394, 0⟩, ⟨11, 239, 2, 3309383, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_10 : List AQInterval := [⟨2, 269, 5, 1300303, 1888984, 14008818329, 12859111549, 0⟩, ⟨11, 252, 4, 1888985, 2293979, 28089722007, 27136488317, 0⟩, ⟨2, 274, 4, 2293980, 2774233, 50749985219, 49572382618, 0⟩, ⟨11, 256, 3, 2774234, 3506511, 73134813249, 72526766518, 0⟩, ⟨11, 240, 2, 3506512, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_11 : List AQInterval := [⟨2, 273, 5, 1431374, 1953917, 0, 0, 0⟩, ⟨11, 254, 4, 1953918, 2360936, 28815958837, 27795365517, 0⟩, ⟨2, 275, 4, 2360937, 2837129, 16469075234, 15549064402, 0⟩, ⟨11, 257, 3, 2837130, 3481063, 84069366355, 83296796645, 0⟩, ⟨11, 242, 2, 3481064, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_12 : List AQInterval := [⟨0, 277, 5, 1562445, 2032130, 54505680481, 52817444861, 0⟩, ⟨11, 256, 4, 2032131, 2440123, 21488108832, 20299023175, 0⟩, ⟨2, 277, 4, 2440124, 2911385, 10384519147, 9454352023, 0⟩, ⟨11, 257, 3, 2911386, 3488950, 66730693288, 66029691205, 0⟩, ⟨11, 243, 2, 3488951, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_13 : List AQInterval := [⟨0, 281, 5, 1693516, 2182412, 8112941573, 6762537034, 0⟩, ⟨11, 260, 4, 2182413, 2604275, 9495884417, 8688831734, 0⟩, ⟨0, 284, 4, 2604276, 3081409, 42415363920, 41110724474, 0⟩, ⟨11, 261, 3, 3081410, 3723007, 57157034835, 56457277494, 0⟩, ⟨11, 245, 2, 3723008, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_14 : List AQInterval := [⟨0, 284, 5, 1824587, 2219835, 0, 0, 0⟩, ⟨11, 261, 4, 2219836, 2637370, 4949169150, 4133029996, 0⟩, ⟨0, 285, 4, 2637371, 3104940, 51846929350, 50499216527, 0⟩, ⟨11, 261, 3, 3104941, 3692151, 58639815096, 57550969039, 0⟩, ⟨11, 246, 2, 3692152, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_15 : List AQInterval := [⟨11, 259, 4, 1955658, 2449604, 36963905089, 35934379864, 0⟩, ⟨2, 277, 4, 2449605, 2869873, 20036060120, 19103819678, 0⟩, ⟨0, 291, 4, 2869874, 3376878, 0, 0, 0⟩, ⟨11, 267, 3, 3376879, 4074321, 34082942478, 33159579115, 0⟩, ⟨11, 247, 2, 4074322, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_16 : List AQInterval := [⟨11, 263, 4, 2086729, 2616480, 21026153277, 19607350248, 0⟩, ⟨0, 284, 4, 2616481, 3038420, 57626996972, 56308410437, 0⟩, ⟨0, 295, 4, 3038421, 3516285, 0, 0, 0⟩, ⟨11, 269, 3, 3516286, 4231451, 9354095993, 8767398827, 0⟩, ⟨11, 249, 2, 4231452, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_17 : List AQInterval := [⟨11, 266, 4, 2217800, 2748214, 4131601617, 2938705909, 0⟩, ⟨0, 287, 4, 2748215, 3188038, 12067961367, 10995503050, 0⟩, ⟨11, 262, 3, 3188039, 3706788, 56789583302, 55740957787, 0⟩, ⟨11, 273, 3, 3706789, 4449236, 0, 0, 0⟩, ⟨11, 250, 2, 4449237, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_18 : List AQInterval := [⟨2, 279, 4, 2348871, 2829696, 62103148503, 60827296526, 0⟩, ⟨0, 290, 4, 2829697, 3289069, 20809714192, 19714635855, 0⟩, ⟨11, 264, 3, 3289070, 3847035, 43688503563, 42873960585, 0⟩, ⟨1, 199, 2, 3847036, 4645194, 22009633786, 21751205871, 0⟩, ⟨1, 168, 1, 4645195, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_19 : List AQInterval := [⟨2, 283, 4, 2479942, 3000864, 32783816559, 31789757849, 0⟩, ⟨0, 294, 4, 3000865, 3446943, 0, 0, 0⟩, ⟨11, 267, 3, 3446944, 4049570, 24481353416, 23785551664, 0⟩, ⟨1, 202, 2, 4049571, 4922697, 7664605078, 7482310478, 0⟩, ⟨1, 168, 1, 4922698, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_20 : List AQInterval := [⟨2, 286, 4, 2611013, 3135224, 1864470169, 934206791, 0⟩, ⟨0, 298, 4, 3135225, 3569443, 0, 0, 0⟩, ⟨11, 270, 3, 3569444, 4191504, 25256015360, 24477537837, 0⟩, ⟨1, 204, 2, 4191505, 5088790, 0, 0, 0⟩, ⟨1, 169, 1, 5088791, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_21 : List AQInterval := [⟨0, 292, 4, 2742084, 3283412, 46276202565, 44664121196, 0⟩, ⟨11, 262, 3, 3283413, 3676292, 43019010915, 41606510386, 0⟩, ⟨11, 272, 3, 3676293, 4308905, 15778272538, 15056617985, 0⟩, ⟨1, 206, 2, 4308906, 5205844, 0, 0, 0⟩, ⟨1, 171, 1, 5205845, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_22 : List AQInterval := [⟨0, 296, 4, 2873155, 3453931, 12959590626, 11859624602, 0⟩, ⟨11, 266, 3, 3453932, 3945303, 25927110934, 25232358329, 0⟩, ⟨1, 200, 2, 3945304, 4701983, 17672387846, 17460680561, 0⟩, ⟨0, 275, 2, 4701984, 5887363, 334998586404, 334321411638, 0⟩, ⟨0, 318, 3, 5887364, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_23 : List AQInterval := [⟨0, 301, 4, 3004226, 3585975, 3983928690, 2899554309, 0⟩, ⟨11, 269, 3, 3585976, 4119357, 17960252474, 17168122454, 0⟩, ⟨1, 203, 2, 4119358, 4924484, 13112643178, 12870433266, 0⟩, ⟨11, 262, 2, 4924485, 6000000, 74607779346, 74204652191, 0⟩]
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
private def ivs_g7_3_24 : List AQInterval := [⟨0, 302, 4, 3135297, 3567639, 0, 0, 0⟩, ⟨11, 269, 3, 3567640, 4054789, 33624677909, 32849205030, 0⟩, ⟨1, 201, 2, 4054790, 4814161, 5609651593, 5428761778, 0⟩, ⟨0, 310, 3, 4814162, 5680110, 0, 0, 0⟩, ⟨0, 319, 3, 5680111, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_25 : List AQInterval := [⟨0, 300, 4, 3266368, 3514477, 0, 0, 0⟩, ⟨11, 267, 3, 3514478, 3910578, 37286375693, 35670275468, 0⟩, ⟨1, 199, 2, 3910579, 4550837, 25449271067, 25168135606, 0⟩, ⟨0, 304, 3, 4550838, 5403005, 0, 0, 0⟩, ⟨0, 319, 3, 5403006, 6000000, 0, 0, 0⟩]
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
private theorem hst_g7_3_26_11 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) := groupStats_258_81_40
private def ivs_g7_3_26 : List AQInterval := [⟨0, 302, 4, 3397439, 3473939, 0, 0, 0⟩, ⟨11, 265, 3, 3473940, 3744930, 43327758815, 42114794222, 0⟩, ⟨11, 272, 3, 3744931, 4251857, 10063498136, 9294417965, 0⟩, ⟨1, 204, 2, 4251858, 5033536, 0, 0, 0⟩, ⟨0, 314, 3, 5033537, 5819849, 0, 0, 0⟩, ⟨0, 320, 3, 5819850, 6000000, 0, 0, 0⟩]
private def mask_g7_3_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525375, 85080750, 31595595, 16263900750)
  | 1 => (164169, 17631536, 6733162, 2228887104)
  | 11 => (376257, 55909322, 19761098, 9858488458)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_26 : checkProfileCanon false 26 7 3 ivs_g7_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_26) (mask := mask_g7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g7_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g7_3_1.symm | inr hi => subst hi; exact hpT_g7_3_11.symm)
    (by intro i hi; unfold mask_g7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g7_3_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g7_3_26_1.symm | inr hi => subst hi; exact hst_g7_3_26_11.symm)
    (by decide +kernel)

private theorem hst_g7_3_27_0 : statsWU 278 93 44 = (523125, 84453000, 31456650, 16088758500) := groupStats_278_93_44
private theorem hst_g7_3_27_11 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) := groupStats_257_81_40
private def ivs_g7_3_27 : List AQInterval := [⟨11, 267, 3, 3528510, 3821989, 46011111801, 44119601023, 0⟩, ⟨11, 274, 3, 3821990, 4334245, 10205172130, 9306241349, 0⟩, ⟨0, 299, 3, 4334246, 5109667, 20994735116, 20042866475, 0⟩, ⟨0, 315, 3, 5109668, 5846362, 0, 0, 0⟩, ⟨0, 320, 3, 5846363, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_28 : List AQInterval := [⟨11, 272, 3, 3659581, 4116148, 33664023642, 32386645573, 0⟩, ⟨1, 202, 2, 4116149, 4797241, 13857308282, 13616931774, 0⟩, ⟨0, 309, 3, 4797242, 5601701, 0, 0, 0⟩, ⟨0, 321, 3, 5601702, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_29 : List AQInterval := [⟨11, 275, 3, 3790652, 4307928, 17877961848, 17043223961, 0⟩, ⟨1, 205, 2, 4307929, 5051330, 2845020036, 2600828313, 0⟩, ⟨0, 314, 3, 5051331, 5787264, 0, 0, 0⟩, ⟨0, 321, 3, 5787265, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_30 : List AQInterval := [⟨0, 289, 3, 3921723, 4354529, 130000657443, 124029733553, 0⟩, ⟨0, 300, 3, 4354530, 5102053, 39634513005, 38666111060, 0⟩, ⟨0, 315, 3, 5102054, 5811075, 0, 0, 0⟩, ⟨0, 322, 3, 5811076, 6000000, 0, 0, 0⟩]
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
private def ivs_g7_3_31 : List AQInterval := [⟨0, 294, 3, 4052794, 4677744, 101032247991, 99840245059, 0⟩, ⟨0, 307, 3, 4677745, 5471359, 7298270309, 6450370044, 0⟩, ⟨0, 320, 3, 5471360, 5947037, 0, 0, 0⟩, ⟨0, 279, 2, 5947038, 6000000, 137243367204, 135648454574, 0⟩]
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
private def ivs_g7_3_32 : List AQInterval := [⟨0, 298, 3, 4183865, 4921306, 73447582037, 72467308793, 0⟩, ⟨0, 311, 3, 4921307, 5638621, 0, 0, 0⟩, ⟨0, 280, 2, 5638622, 6000000, 193525703186, 192394015253, 0⟩]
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
private def ivs_g7_3_33 : List AQInterval := [⟨0, 302, 3, 4314936, 5128040, 57085028017, 55682286777, 0⟩, ⟨0, 315, 3, 5128041, 5769778, 0, 0, 0⟩, ⟨0, 280, 2, 5769779, 6000000, 156245205598, 155312692539, 0⟩]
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
private def ivs_g7_3_34 : List AQInterval := [⟨0, 305, 3, 4446007, 5307371, 28331906665, 27282935462, 0⟩, ⟨0, 317, 3, 5307372, 5815027, 0, 0, 0⟩, ⟨0, 280, 2, 5815028, 6000000, 155207397452, 154210994830, 0⟩]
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
private def ivs_g7_3_35 : List AQInterval := [⟨0, 308, 3, 4577078, 5470605, 4590350817, 3766924927, 0⟩, ⟨0, 319, 3, 5470606, 5842126, 0, 0, 0⟩, ⟨0, 280, 2, 5842127, 6000000, 162290207037, 161243307217, 0⟩]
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
private def ivs_g7_3_36 : List AQInterval := [⟨0, 312, 3, 4708149, 5616625, 2529685234, 1714140773, 0⟩, ⟨0, 320, 3, 5616626, 5822576, 0, 0, 0⟩, ⟨0, 281, 2, 5822577, 6000000, 155056676498, 154032205366, 0⟩]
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
private def ivs_g7_3_37 : List AQInterval := [⟨0, 315, 3, 4839220, 5698126, 0, 0, 0⟩, ⟨0, 283, 2, 5698127, 6000000, 247555849725, 240721233216, 0⟩]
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
private def ivs_g7_3_38 : List AQInterval := [⟨0, 318, 3, 4970291, 5727214, 0, 0, 0⟩, ⟨0, 283, 2, 5727215, 6000000, 243083605165, 216794061097, 0⟩]
private def mask_g7_3_38 (i : Nat) : Bool := (i == 0)
private def pSt_g7_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498375, 77696250, 29928255, 14243918250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g7_3_38 : checkProfileCanon false 38 7 3 ivs_g7_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g7_3) (ySt := yStLit) (pSt := pSt_g7_3_38) (mask := mask_g7_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g7_3_0.symm)
    (by intro i hi; unfold mask_g7_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g7_3_38_0.symm)
    (by decide +kernel)

private theorem hst_g7_3_39_0 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) := groupStats_266_93_44
private theorem hst_g7_3_39_11 : statsWU 245 81 40 = (353871, 50268050, 18555985, 8436574510) := groupStats_245_81_40
private def ivs_g7_3_39 : List AQInterval := [⟨0, 317, 3, 5101362, 5677407, 0, 0, 0⟩, ⟨11, 266, 2, 5677408, 6000000, 35485423864, 35007486979, 0⟩]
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
private def ivs_g7_3_40 : List AQInterval := [⟨0, 316, 3, 5232433, 5626078, 0, 0, 0⟩, ⟨11, 266, 2, 5626079, 6000000, 50625911425, 50020258236, 0⟩]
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
private def ivs_g7_3_41 : List AQInterval := [⟨21, 259, 2, 5363504, 6000000, 55726298328, 55154553518, 0⟩]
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
