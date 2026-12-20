import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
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

private abbrev pB_g8_2_0 := baseRank_92_45
private abbrev pT_g8_2_0 := tailRank_92_45
private theorem hpT_g8_2_0 : buildWUTables 92 45 = (pB_g8_2_0, pT_g8_2_0) := rank_eq_92_45
private abbrev pB_g8_2_2 := baseRank_85_41
private abbrev pT_g8_2_2 := tailRank_85_41
private theorem hpT_g8_2_2 : buildWUTables 85 41 = (pB_g8_2_2, pT_g8_2_2) := rank_eq_85_41
private abbrev pB_g8_2_8 := baseRank_72_34
private abbrev pT_g8_2_8 := tailRank_72_34
private theorem hpT_g8_2_8 : buildWUTables 72 34 = (pB_g8_2_8, pT_g8_2_8) := rank_eq_72_34
private abbrev pB_g8_2_11 := baseRank_80_41
private abbrev pT_g8_2_11 := tailRank_80_41
private theorem hpT_g8_2_11 : buildWUTables 80 41 = (pB_g8_2_11, pT_g8_2_11) := rank_eq_80_41
private abbrev pB_g8_2_21 := baseRank_83_40
private abbrev pT_g8_2_21 := tailRank_83_40
private theorem hpT_g8_2_21 : buildWUTables 83 40 = (pB_g8_2_21, pT_g8_2_21) := rank_eq_83_40
private def pTbl_g8_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_2_0, pT_g8_2_0)
  | 2 => (pB_g8_2_2, pT_g8_2_2)
  | 8 => (pB_g8_2_8, pT_g8_2_8)
  | 11 => (pB_g8_2_11, pT_g8_2_11)
  | 21 => (pB_g8_2_21, pT_g8_2_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_2_6_2 : statsWU 294 85 41 = (477225, 79994880, 26352620, 16019730720) := groupStats_294_85_41
private def ivs_g8_2_6 : List AQInterval := [⟨2, 259, 5, 773418, 1504955, 5627333384, 4503124041, 0⟩, ⟨2, 255, 4, 1504956, 1914226, 90600174207, 89327409103, 0⟩, ⟨2, 267, 4, 1914227, 2459497, 35298896443, 34144962007, 0⟩, ⟨2, 247, 2, 2459498, 6000000, 0, 0, 0⟩]
private def mask_g8_2_6 (i : Nat) : Bool := (i == 2)
private def pSt_g8_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (477225, 79994880, 26352620, 16019730720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_6 : checkProfileCanon false 6 8 2 ivs_g8_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_6) (mask := mask_g8_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_2.symm)
    (by intro i hi; unfold mask_g8_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_6_2.symm)
    (by decide +kernel)

private theorem hst_g8_2_7_2 : statsWU 293 85 41 = (475335, 79439220, 26245891, 15856366680) := groupStats_293_85_41
private theorem hst_g8_2_7_11 : statsWU 277 80 41 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_41
private def ivs_g8_2_7 : List AQInterval := [⟨2, 261, 5, 904489, 1521713, 0, 0, 0⟩, ⟨11, 247, 4, 1521714, 2026459, 18668065875, 17357585772, 0⟩, ⟨2, 269, 4, 2026460, 2561043, 0, 0, 0⟩, ⟨2, 230, 1, 2561044, 6000000, 691411417320, 691070111234, 0⟩]
private def mask_g8_2_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (475335, 79439220, 26245891, 15856366680)
  | 11 => (400078, 63177023, 20801760, 11920735855)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_7 : checkProfileCanon false 7 8 2 ivs_g8_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_7) (mask := mask_g8_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_7_2.symm | inr hi => subst hi; exact hst_g8_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_8_2 : statsWU 292 85 41 = (473445, 78885450, 26139162, 15694112070) := groupStats_292_85_41
private theorem hst_g8_2_8_11 : statsWU 276 80 41 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_41
private def ivs_g8_2_8 : List AQInterval := [⟨11, 239, 4, 1035560, 1596919, 61992632710, 60595343193, 0⟩, ⟨11, 249, 4, 1596920, 2105696, 10491171052, 9691873358, 0⟩, ⟨2, 271, 4, 2105697, 2624606, 0, 0, 0⟩, ⟨11, 237, 2, 2624607, 3871004, 205498308564, 205056099708, 0⟩, ⟨11, 242, 2, 3871005, 6000000, 0, 0, 0⟩]
private def mask_g8_2_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (473445, 78885450, 26139162, 15694112070)
  | 11 => (398397, 62711386, 20712380, 11791754406)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_8 : checkProfileCanon false 8 8 2 ivs_g8_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_8) (mask := mask_g8_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_8_2.symm | inr hi => subst hi; exact hst_g8_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_9_0 : statsWU 296 92 45 = (554208, 94363112, 33080371, 19078200632) := groupStats_296_92_45
private theorem hst_g8_2_9_2 : statsWU 291 85 41 = (471555, 78333570, 26032433, 15532963110) := groupStats_291_85_41
private theorem hst_g8_2_9_11 : statsWU 275 80 41 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_41
private def ivs_g8_2_9 : List AQInterval := [⟨11, 244, 4, 1166631, 1813679, 45695122752, 44570045151, 0⟩, ⟨2, 264, 4, 1813680, 2292742, 55447161723, 54166112243, 0⟩, ⟨0, 278, 4, 2292743, 2809165, 4378928601, 3285830893, 0⟩, ⟨11, 240, 2, 2809166, 4115527, 197274386895, 196831103280, 0⟩, ⟨11, 243, 2, 4115528, 6000000, 0, 0, 0⟩]
private def mask_g8_2_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554208, 94363112, 33080371, 19078200632)
  | 2 => (471555, 78333570, 26032433, 15532963110)
  | 11 => (396716, 62247430, 20623000, 11663702550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_9 : checkProfileCanon false 9 8 2 ivs_g8_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_9) (mask := mask_g8_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_9_2.symm | inr hi => subst hi; exact hst_g8_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_10_2 : statsWU 290 85 41 = (469665, 77783580, 25925704, 15372916020) := groupStats_290_85_41
private theorem hst_g8_2_10_11 : statsWU 274 80 41 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_41
private def ivs_g8_2_10 : List AQInterval := [⟨11, 248, 4, 1297702, 1985239, 29604884640, 28673441184, 0⟩, ⟨2, 268, 4, 1985240, 2483100, 12941633162, 11682708962, 0⟩, ⟨11, 250, 3, 2483101, 3002411, 61265149506, 60190186623, 0⟩, ⟨11, 242, 2, 3002412, 4386515, 171306633823, 170867426181, 0⟩, ⟨11, 245, 2, 4386516, 6000000, 0, 0, 0⟩]
private def mask_g8_2_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (469665, 77783580, 25925704, 15372916020)
  | 11 => (395035, 61785155, 20533620, 11536576925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_10 : checkProfileCanon false 10 8 2 ivs_g8_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_10) (mask := mask_g8_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_10_2.symm | inr hi => subst hi; exact hst_g8_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_11_0 : statsWU 294 92 45 = (549792, 93058184, 32810305, 18692593304) := groupStats_294_92_45
private theorem hst_g8_2_11_2 : statsWU 289 85 41 = (467775, 77235480, 25818975, 15213967020) := groupStats_289_85_41
private theorem hst_g8_2_11_11 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_41
private def ivs_g8_2_11 : List AQInterval := [⟨11, 252, 4, 1428773, 2130656, 17261416906, 16244645175, 0⟩, ⟨2, 272, 4, 2130657, 2622450, 7876443451, 6936216581, 0⟩, ⟨11, 253, 3, 2622451, 3207422, 45696076022, 44703107623, 0⟩, ⟨0, 260, 2, 3207423, 4800934, 451930478561, 451304857376, 0⟩, ⟨0, 310, 3, 4800935, 6000000, 0, 0, 0⟩]
private def mask_g8_2_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (549792, 93058184, 32810305, 18692593304)
  | 2 => (467775, 77235480, 25818975, 15213967020)
  | 11 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_11 : checkProfileCanon false 11 8 2 ivs_g8_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_11) (mask := mask_g8_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_11_2.symm | inr hi => subst hi; exact hst_g8_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_12_2 : statsWU 288 85 41 = (465885, 76689270, 25712246, 15056112330) := groupStats_288_85_41
private theorem hst_g8_2_12_11 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_41
private def ivs_g8_2_12 : List AQInterval := [⟨11, 255, 4, 1559844, 2252529, 2091773766, 1318232029, 0⟩, ⟨2, 275, 4, 2252530, 2704573, 9127741818, 8149506270, 0⟩, ⟨11, 255, 3, 2704574, 3317267, 43089802190, 42306723767, 0⟩, ⟨11, 246, 2, 3317268, 4598461, 165529717893, 165094596444, 0⟩, ⟨11, 248, 2, 4598462, 6000000, 0, 0, 0⟩]
private def mask_g8_2_12 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465885, 76689270, 25712246, 15056112330)
  | 11 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_12 : checkProfileCanon false 12 8 2 ivs_g8_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_12) (mask := mask_g8_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_12_2.symm | inr hi => subst hi; exact hst_g8_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_13_0 : statsWU 292 92 45 = (545376, 91762088, 32540239, 18312188024) := groupStats_292_92_45
private theorem hst_g8_2_13_2 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) := groupStats_287_85_41
private theorem hst_g8_2_13_11 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_41
private def ivs_g8_2_13 : List AQInterval := [⟨2, 267, 4, 1690915, 2303657, 81653388583, 79171676766, 0⟩, ⟨0, 278, 4, 2303658, 2745221, 30586357593, 29487932873, 0⟩, ⟨11, 256, 3, 2745222, 3337470, 48834310005, 47403815246, 0⟩, ⟨0, 282, 3, 3337471, 4116345, 118941565750, 117922575257, 0⟩, ⟨0, 259, 2, 4116346, 6000000, 0, 0, 0⟩]
private def mask_g8_2_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545376, 91762088, 32540239, 18312188024)
  | 2 => (463995, 76144950, 25605517, 14899348170)
  | 11 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_13 : checkProfileCanon false 13 8 2 ivs_g8_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_13) (mask := mask_g8_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_13_2.symm | inr hi => subst hi; exact hst_g8_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_14_0 : statsWU 291 92 45 = (543168, 91117352, 32405206, 18123925112) := groupStats_291_92_45
private theorem hst_g8_2_14_2 : statsWU 286 85 41 = (462105, 75602520, 25498788, 14743670760) := groupStats_286_85_41
private theorem hst_g8_2_14_11 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_41
private def ivs_g8_2_14 : List AQInterval := [⟨2, 271, 4, 1821986, 2465796, 55375448135, 53748223550, 0⟩, ⟨0, 282, 4, 2465797, 2917042, 0, 0, 0⟩, ⟨11, 259, 3, 2917043, 3561588, 22818267374, 22117016066, 0⟩, ⟨11, 246, 2, 3561589, 4484809, 150466123229, 149928575389, 0⟩, ⟨11, 250, 2, 4484810, 6000000, 0, 0, 0⟩]
private def mask_g8_2_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543168, 91117352, 32405206, 18123925112)
  | 2 => (462105, 75602520, 25498788, 14743670760)
  | 11 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_14 : checkProfileCanon false 14 8 2 ivs_g8_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_14) (mask := mask_g8_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_14_2.symm | inr hi => subst hi; exact hst_g8_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_15_0 : statsWU 290 92 45 = (540960, 90474824, 32270173, 17936949464) := groupStats_290_92_45
private theorem hst_g8_2_15_2 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) := groupStats_285_85_41
private theorem hst_g8_2_15_11 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_41
private def ivs_g8_2_15 : List AQInterval := [⟨2, 274, 4, 1953057, 2609866, 22336442413, 21146757529, 0⟩, ⟨0, 286, 4, 2609867, 3045204, 0, 0, 0⟩, ⟨11, 262, 3, 3045205, 3709533, 21136899965, 20163178505, 0⟩, ⟨11, 248, 2, 3709534, 4632875, 143834563086, 143314634797, 0⟩, ⟨11, 252, 2, 4632876, 6000000, 0, 0, 0⟩]
private def mask_g8_2_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (540960, 90474824, 32270173, 17936949464)
  | 2 => (460215, 75061980, 25392059, 14589076320)
  | 11 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_15 : checkProfileCanon false 15 8 2 ivs_g8_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_15) (mask := mask_g8_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_15_2.symm | inr hi => subst hi; exact hst_g8_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_16_2 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) := groupStats_284_85_41
private theorem hst_g8_2_16_11 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_41
private def ivs_g8_2_16 : List AQInterval := [⟨2, 278, 4, 2084128, 2725360, 6953950888, 6037427499, 0⟩, ⟨11, 254, 3, 2725361, 3178324, 48761314234, 47462424613, 0⟩, ⟨11, 264, 3, 3178325, 3853013, 1237566552, 649865850, 0⟩, ⟨11, 250, 2, 3853014, 4726383, 144004596830, 143046448539, 0⟩, ⟨11, 253, 2, 4726384, 6000000, 0, 0, 0⟩]
private def mask_g8_2_16 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (458325, 74523330, 25285330, 14435561070)
  | 11 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_16 : checkProfileCanon false 16 8 2 ivs_g8_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_16) (mask := mask_g8_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_16_2.symm | inr hi => subst hi; exact hst_g8_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_17_0 : statsWU 288 92 45 = (536544, 89196392, 32000107, 17566842296) := groupStats_288_92_45
private theorem hst_g8_2_17_11 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_41
private def ivs_g8_2_17 : List AQInterval := [⟨0, 281, 4, 2215199, 2781765, 49079395337, 47784960290, 0⟩, ⟨11, 255, 3, 2781766, 3241390, 42538829807, 41698896097, 0⟩, ⟨11, 265, 3, 3241391, 3891137, 0, 0, 0⟩, ⟨0, 293, 3, 3891138, 4748084, 32486450117, 31673659745, 0⟩, ⟨0, 265, 2, 4748085, 6000000, 0, 0, 0⟩]
private def mask_g8_2_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536544, 89196392, 32000107, 17566842296)
  | 11 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_17 : checkProfileCanon false 17 8 2 ivs_g8_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_17) (mask := mask_g8_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_17_0.symm | inr hi => subst hi; exact hst_g8_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_18_0 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) := groupStats_287_92_45
private theorem hst_g8_2_18_2 : statsWU 282 85 41 = (454545, 73451700, 25071872, 14131753020) := groupStats_282_85_41
private theorem hst_g8_2_18_11 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_41
private def ivs_g8_2_18 : List AQInterval := [⟨0, 285, 4, 2346270, 2945434, 18435733293, 16961163488, 0⟩, ⟨11, 259, 3, 2945435, 3471527, 34567152563, 33278261137, 0⟩, ⟨2, 280, 3, 3471528, 4128870, 36472313624, 35638582148, 0⟩, ⟨0, 298, 3, 4128871, 5008167, 10866284889, 10049184023, 0⟩, ⟨0, 266, 2, 5008168, 6000000, 0, 0, 0⟩]
private def mask_g8_2_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534336, 88560488, 31865074, 17383701944)
  | 2 => (454545, 73451700, 25071872, 14131753020)
  | 11 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_18 : checkProfileCanon false 18 8 2 ivs_g8_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_18) (mask := mask_g8_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_18_2.symm | inr hi => subst hi; exact hst_g8_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_19_0 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) := groupStats_286_92_45
private theorem hst_g8_2_19_11 : statsWU 265 80 41 = (379906, 57700325, 19729200, 10433571965) := groupStats_265_80_41
private def ivs_g8_2_19 : List AQInterval := [⟨0, 290, 4, 2477341, 3072880, 8146047391, 7065822183, 0⟩, ⟨11, 261, 3, 3072881, 3624746, 13929377842, 13337709324, 0⟩, ⟨0, 287, 3, 3624747, 4326649, 96905961550, 95071528880, 0⟩, ⟨11, 256, 2, 4326650, 5342059, 100992803875, 100512752916, 0⟩, ⟨11, 257, 2, 5342060, 6000000, 0, 0, 0⟩]
private def mask_g8_2_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532128, 87926792, 31730041, 17201831192)
  | 11 => (379906, 57700325, 19729200, 10433571965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_19 : checkProfileCanon false 19 8 2 ivs_g8_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_19) (mask := mask_g8_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_19_0.symm | inr hi => subst hi; exact hst_g8_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_20_0 : statsWU 285 92 45 = (529920, 87295304, 31595008, 17021225624) := groupStats_285_92_45
private theorem hst_g8_2_20_11 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_41
private def ivs_g8_2_20 : List AQInterval := [⟨0, 291, 4, 2608412, 3074080, 0, 0, 0⟩, ⟨11, 261, 3, 3074081, 3604225, 16525785305, 15933574194, 0⟩, ⟨0, 286, 3, 3604226, 4274910, 89593947954, 88353690689, 0⟩, ⟨0, 300, 3, 4274911, 5095905, 0, 0, 0⟩, ⟨0, 269, 2, 5095906, 6000000, 0, 0, 0⟩]
private def mask_g8_2_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529920, 87295304, 31595008, 17021225624)
  | 11 => (378225, 57254860, 19639820, 10315523740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_20 : checkProfileCanon false 20 8 2 ivs_g8_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_20) (mask := mask_g8_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_20_0.symm | inr hi => subst hi; exact hst_g8_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_21_0 : statsWU 284 92 45 = (527712, 86666024, 31459975, 16841880824) := groupStats_284_92_45
private theorem hst_g8_2_21_2 : statsWU 279 85 41 = (448875, 71858430, 24751685, 13684040370) := groupStats_279_85_41
private theorem hst_g8_2_21_11 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) := groupStats_263_80_41
private def ivs_g8_2_21 : List AQInterval := [⟨0, 290, 4, 2739483, 3012866, 0, 0, 0⟩, ⟨11, 260, 3, 3012867, 3489269, 30114804056, 29355747846, 0⟩, ⟨2, 280, 3, 3489270, 4068747, 51990128645, 51144719748, 0⟩, ⟨0, 296, 3, 4068748, 4887065, 11508237360, 10482741084, 0⟩, ⟨0, 273, 2, 4887066, 6000000, 113792657168, 113261185024, 0⟩]
private def mask_g8_2_21 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527712, 86666024, 31459975, 16841880824)
  | 2 => (448875, 71858430, 24751685, 13684040370)
  | 11 => (376544, 56811076, 19550440, 10198364764)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_21 : checkProfileCanon false 21 8 2 ivs_g8_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_21) (mask := mask_g8_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_21_2.symm | inr hi => subst hi; exact hst_g8_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_22_0 : statsWU 283 92 45 = (525504, 86038952, 31324942, 16663792376) := groupStats_283_92_45
private theorem hst_g8_2_22_11 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_41
private def ivs_g8_2_22 : List AQInterval := [⟨0, 292, 4, 2870554, 2983922, 0, 0, 0⟩, ⟨11, 260, 3, 2983923, 3422036, 40732743323, 38988159794, 0⟩, ⟨11, 268, 3, 3422037, 3963621, 0, 0, 0⟩, ⟨0, 293, 3, 3963622, 4731580, 7882704399, 7068963766, 0⟩, ⟨11, 261, 2, 4731581, 5765143, 74266312939, 73701303739, 0⟩, ⟨11, 260, 2, 5765144, 6000000, 0, 0, 0⟩]
private def mask_g8_2_22 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525504, 86038952, 31324942, 16663792376)
  | 11 => (374863, 56368973, 19461060, 10082091675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_22 : checkProfileCanon false 22 8 2 ivs_g8_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_22) (mask := mask_g8_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_22_0.symm | inr hi => subst hi; exact hst_g8_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_23_0 : statsWU 282 92 45 = (523296, 85414088, 31189909, 16486955864) := groupStats_282_92_45
private theorem hst_g8_2_23_2 : statsWU 277 85 41 = (445095, 70805700, 24538227, 13390854120) := groupStats_277_85_41
private theorem hst_g8_2_23_11 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_41
private def ivs_g8_2_23 : List AQInterval := [⟨11, 262, 3, 3001625, 3514384, 37707673625, 34750029807, 0⟩, ⟨2, 280, 3, 3514385, 4042280, 50952947377, 50091451919, 0⟩, ⟨0, 295, 3, 4042281, 4809426, 17360751678, 16360858121, 0⟩, ⟨11, 262, 2, 4809427, 5798186, 75267780802, 74533476998, 0⟩, ⟨11, 261, 2, 5798187, 6000000, 0, 0, 0⟩]
private def mask_g8_2_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (523296, 85414088, 31189909, 16486955864)
  | 2 => (445095, 70805700, 24538227, 13390854120)
  | 11 => (373182, 55928551, 19371680, 9966701111)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_23 : checkProfileCanon false 23 8 2 ivs_g8_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_23) (mask := mask_g8_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_2_2.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_2_23_2.symm | inr hi => subst hi; exact hst_g8_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_24_0 : statsWU 281 92 45 = (521088, 84791432, 31054876, 16311366872) := groupStats_281_92_45
private theorem hst_g8_2_24_11 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_41
private def ivs_g8_2_24 : List AQInterval := [⟨11, 265, 3, 3132696, 3713472, 21181623788, 20458884283, 0⟩, ⟨0, 288, 3, 3713473, 4323495, 94940237410, 93716585064, 0⟩, ⟨0, 301, 3, 4323496, 5100517, 1452138487, 603512802, 0⟩, ⟨0, 277, 2, 5100518, 6000000, 176002678371, 175397988079, 0⟩]
private def mask_g8_2_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521088, 84791432, 31054876, 16311366872)
  | 11 => (371501, 55489810, 19282300, 9852189710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_24 : checkProfileCanon false 24 8 2 ivs_g8_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_24) (mask := mask_g8_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_24_0.symm | inr hi => subst hi; exact hst_g8_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_25_0 : statsWU 280 92 45 = (518880, 84170984, 30919843, 16137020984) := groupStats_280_92_45
private theorem hst_g8_2_25_11 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_41
private def ivs_g8_2_25 : List AQInterval := [⟨11, 268, 3, 3263767, 3872763, 10224288039, 9375020412, 0⟩, ⟨0, 291, 3, 3872764, 4541592, 47513829955, 46505369809, 0⟩, ⟨0, 305, 3, 4541593, 5257662, 0, 0, 0⟩, ⟨0, 277, 2, 5257663, 6000000, 143193665666, 142672360310, 0⟩]
private def mask_g8_2_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518880, 84170984, 30919843, 16137020984)
  | 11 => (369820, 55052750, 19192920, 9738554110)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_25 : checkProfileCanon false 25 8 2 ivs_g8_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_25) (mask := mask_g8_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_25_0.symm | inr hi => subst hi; exact hst_g8_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_26_0 : statsWU 279 92 45 = (516672, 83552744, 30784810, 15963913784) := groupStats_279_92_45
private theorem hst_g8_2_26_11 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) := groupStats_258_80_41
private def ivs_g8_2_26 : List AQInterval := [⟨11, 271, 3, 3394838, 4006705, 2136265587, 1535475842, 0⟩, ⟨0, 294, 3, 4006706, 4712665, 28145954240, 27253578863, 0⟩, ⟨0, 308, 3, 4712666, 5351211, 0, 0, 0⟩, ⟨0, 278, 2, 5351212, 6000000, 133441657248, 132869740577, 0⟩]
private def mask_g8_2_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516672, 83552744, 30784810, 15963913784)
  | 11 => (368139, 54617371, 19103540, 9625790949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_26 : checkProfileCanon false 26 8 2 ivs_g8_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_26) (mask := mask_g8_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_26_0.symm | inr hi => subst hi; exact hst_g8_2_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_27_0 : statsWU 278 92 45 = (514464, 82936712, 30649777, 15792040856) := groupStats_278_92_45
private theorem hst_g8_2_27_11 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_41
private def ivs_g8_2_27 : List AQInterval := [⟨11, 274, 3, 3525909, 4081780, 0, 0, 0⟩, ⟨0, 295, 3, 4081781, 4791530, 0, 0, 0⟩, ⟨0, 309, 3, 4791531, 5369360, 0, 0, 0⟩, ⟨0, 278, 2, 5369361, 6000000, 147188048328, 146562928322, 0⟩]
private def mask_g8_2_27 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514464, 82936712, 30649777, 15792040856)
  | 11 => (366458, 54183673, 19014160, 9513896865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_27 : checkProfileCanon false 27 8 2 ivs_g8_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_27) (mask := mask_g8_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_27_0.symm | inr hi => subst hi; exact hst_g8_2_27_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_28_0 : statsWU 277 92 45 = (512256, 82322888, 30514744, 15621397784) := groupStats_277_92_45
private def ivs_g8_2_28 : List AQInterval := [⟨0, 288, 3, 3656980, 4183396, 128068685916, 125900838623, 0⟩, ⟨0, 298, 3, 4183397, 4910793, 9401315653, 8579677093, 0⟩, ⟨0, 310, 3, 4910794, 5383013, 0, 0, 0⟩, ⟨0, 279, 2, 5383014, 6000000, 159386242537, 158529600981, 0⟩]
private def mask_g8_2_28 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512256, 82322888, 30514744, 15621397784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_28 : checkProfileCanon false 28 8 2 ivs_g8_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_28) (mask := mask_g8_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_28_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_29_0 : statsWU 276 92 45 = (510048, 81711272, 30379711, 15451980152) := groupStats_276_92_45
private def ivs_g8_2_29 : List AQInterval := [⟨0, 292, 3, 3788051, 4462508, 86814087699, 85366407415, 0⟩, ⟨0, 303, 3, 4462509, 5129799, 0, 0, 0⟩, ⟨0, 313, 3, 5129800, 5426442, 0, 0, 0⟩, ⟨0, 279, 2, 5426443, 6000000, 155743854773, 154755125054, 0⟩]
private def mask_g8_2_29 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510048, 81711272, 30379711, 15451980152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_29 : checkProfileCanon false 29 8 2 ivs_g8_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_29) (mask := mask_g8_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_29_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_30_0 : statsWU 275 92 45 = (507840, 81101864, 30244678, 15283783544) := groupStats_275_92_45
private def ivs_g8_2_30 : List AQInterval := [⟨0, 296, 3, 3919122, 4677803, 65219661746, 63930427610, 0⟩, ⟨0, 307, 3, 4677804, 5262699, 0, 0, 0⟩, ⟨0, 313, 3, 5262700, 5396303, 0, 0, 0⟩, ⟨0, 280, 2, 5396304, 6000000, 184149336312, 183107614912, 0⟩]
private def mask_g8_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_g8_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507840, 81101864, 30244678, 15283783544)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_30 : checkProfileCanon false 30 8 2 ivs_g8_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_30) (mask := mask_g8_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_0.symm)
    (by intro i hi; unfold mask_g8_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_30_0.symm)
    (by decide +kernel)

private theorem hst_g8_2_31_0 : statsWU 274 92 45 = (505632, 80494664, 30109645, 15116803544) := groupStats_274_92_45
private theorem hst_g8_2_31_11 : statsWU 253 80 41 = (359734, 52465691, 18656640, 9074944059) := groupStats_253_80_41
private def ivs_g8_2_31 : List AQInterval := [⟨0, 299, 3, 4050193, 4858318, 35977650678, 34966630251, 0⟩, ⟨0, 309, 3, 4858319, 5302641, 0, 0, 0⟩, ⟨11, 264, 2, 5302642, 6000000, 16944079014, 16530159687, 0⟩]
private def mask_g8_2_31 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (505632, 80494664, 30109645, 15116803544)
  | 11 => (359734, 52465691, 18656640, 9074944059)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_31 : checkProfileCanon false 31 8 2 ivs_g8_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_31) (mask := mask_g8_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_31_0.symm | inr hi => subst hi; exact hst_g8_2_31_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_32_0 : statsWU 273 92 45 = (503424, 79889672, 29974612, 14951035736) := groupStats_273_92_45
private theorem hst_g8_2_32_11 : statsWU 252 80 41 = (358053, 52040398, 18567260, 8967344930) := groupStats_252_80_41
private def ivs_g8_2_32 : List AQInterval := [⟨0, 302, 3, 4181264, 5021843, 11572303498, 10752167609, 0⟩, ⟨11, 261, 2, 5021844, 5509087, 70073354600, 69059043251, 0⟩, ⟨11, 264, 2, 5509088, 6000000, 0, 0, 0⟩]
private def mask_g8_2_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503424, 79889672, 29974612, 14951035736)
  | 11 => (358053, 52040398, 18567260, 8967344930)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_32 : checkProfileCanon false 32 8 2 ivs_g8_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_32) (mask := mask_g8_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_32_0.symm | inr hi => subst hi; exact hst_g8_2_32_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_33_0 : statsWU 272 92 45 = (501216, 79286888, 29839579, 14786475704) := groupStats_272_92_45
private theorem hst_g8_2_33_11 : statsWU 251 80 41 = (356372, 51616786, 18477880, 8860594706) := groupStats_251_80_41
private def ivs_g8_2_33 : List AQInterval := [⟨0, 306, 3, 4312335, 5146092, 10271878110, 9457361290, 0⟩, ⟨11, 264, 2, 5146093, 5846214, 58152359833, 57371646752, 0⟩, ⟨11, 264, 2, 5846215, 6000000, 0, 0, 0⟩]
private def mask_g8_2_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501216, 79286888, 29839579, 14786475704)
  | 11 => (356372, 51616786, 18477880, 8860594706)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_33 : checkProfileCanon false 33 8 2 ivs_g8_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_33) (mask := mask_g8_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_33_0.symm | inr hi => subst hi; exact hst_g8_2_33_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_34_0 : statsWU 271 92 45 = (499008, 78686312, 29704546, 14623119032) := groupStats_271_92_45
private theorem hst_g8_2_34_11 : statsWU 250 80 41 = (354691, 51194855, 18388500, 8754690025) := groupStats_250_80_41
private def ivs_g8_2_34 : List AQInterval := [⟨0, 309, 3, 4443406, 5230055, 0, 0, 0⟩, ⟨11, 266, 2, 5230056, 5978717, 60684974243, 59660695241, 0⟩, ⟨11, 265, 2, 5978718, 6000000, 0, 0, 0⟩]
private def mask_g8_2_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499008, 78686312, 29704546, 14623119032)
  | 11 => (354691, 51194855, 18388500, 8754690025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_34 : checkProfileCanon false 34 8 2 ivs_g8_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_34) (mask := mask_g8_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_34_0.symm | inr hi => subst hi; exact hst_g8_2_34_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_35_0 : statsWU 270 92 45 = (496800, 78087944, 29569513, 14460961304) := groupStats_270_92_45
private theorem hst_g8_2_35_11 : statsWU 249 80 41 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_41
private def ivs_g8_2_35 : List AQInterval := [⟨0, 309, 3, 4574477, 5194868, 0, 0, 0⟩, ⟨11, 264, 2, 5194869, 5812215, 56386076751, 55500447841, 0⟩, ⟨11, 265, 2, 5812216, 6000000, 0, 0, 0⟩]
private def mask_g8_2_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496800, 78087944, 29569513, 14460961304)
  | 11 => (353010, 50774605, 18299120, 8649627525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_35 : checkProfileCanon false 35 8 2 ivs_g8_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_35) (mask := mask_g8_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_0.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_35_0.symm | inr hi => subst hi; exact hst_g8_2_35_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_36_8 : statsWU 181 72 34 = (199290, 21466900, 9207800, 2688999950) := groupStats_181_72_34
private def ivs_g8_2_36 : List AQInterval := [⟨8, 221, 2, 4705548, 5906318, 0, 0, 0⟩, ⟨8, 184, 1, 5906319, 6000000, 106502067437, 106268394735, 0⟩]
private def mask_g8_2_36 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (199290, 21466900, 9207800, 2688999950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_36 : checkProfileCanon false 36 8 2 ivs_g8_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_36) (mask := mask_g8_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_36_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_37_8 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) := groupStats_180_72_34
private def ivs_g8_2_37 : List AQInterval := [⟨8, 223, 2, 4836619, 5895284, 0, 0, 0⟩, ⟨8, 185, 1, 5895285, 6000000, 122393767417, 122014268794, 0⟩]
private def mask_g8_2_37 (i : Nat) : Bool := (i == 8)
private def pSt_g8_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197925, 21219835, 9142595, 2644281185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_37 : checkProfileCanon false 37 8 2 ivs_g8_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_37) (mask := mask_g8_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_8.symm)
    (by intro i hi; unfold mask_g8_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_37_8.symm)
    (by decide +kernel)

private theorem hst_g8_2_38_8 : statsWU 179 72 34 = (196560, 20974135, 9077390, 2600055185) := groupStats_179_72_34
private theorem hst_g8_2_38_11 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_41
private def ivs_g8_2_38 : List AQInterval := [⟨8, 222, 2, 4967690, 5772399, 0, 0, 0⟩, ⟨11, 265, 2, 5772400, 6000000, 6010507314, 5720098976, 0⟩]
private def mask_g8_2_38 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196560, 20974135, 9077390, 2600055185)
  | 11 => (347967, 49523941, 18030980, 8339459491)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_38 : checkProfileCanon false 38 8 2 ivs_g8_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_38) (mask := mask_g8_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_2_8.symm | inr hi => subst hi; exact hpT_g8_2_11.symm)
    (by intro i hi; unfold mask_g8_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_2_38_8.symm | inr hi => subst hi; exact hst_g8_2_38_11.symm)
    (by decide +kernel)

private theorem hst_g8_2_39_21 : statsWU 235 83 40 = (350878, 48237156, 18802682, 7790192454) := groupStats_235_83_40
private def ivs_g8_2_39 : List AQInterval := [⟨21, 256, 2, 5098761, 5604084, 64352514631, 62800167122, 0⟩, ⟨21, 259, 2, 5604085, 6000000, 0, 0, 0⟩]
private def mask_g8_2_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (350878, 48237156, 18802682, 7790192454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_39 : checkProfileCanon false 39 8 2 ivs_g8_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_39) (mask := mask_g8_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_40_21 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) := groupStats_234_83_40
private def ivs_g8_2_40 : List AQInterval := [⟨21, 260, 2, 5229832, 6000000, 55408362166, 54372613158, 0⟩]
private def mask_g8_2_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (349074, 47813216, 18703216, 7690566554)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_40 : checkProfileCanon false 40 8 2 ivs_g8_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_40) (mask := mask_g8_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_2_41_21 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) := groupStats_233_83_40
private def ivs_g8_2_41 : List AQInterval := [⟨21, 259, 2, 5360903, 6000000, 21761768378, 21335193660, 0⟩]
private def mask_g8_2_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347270, 47391080, 18603750, 7591786730)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_2_41 : checkProfileCanon false 41 8 2 ivs_g8_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_2) (ySt := yStLit) (pSt := pSt_g8_2_41) (mask := mask_g8_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_2_21.symm)
    (by intro i hi; unfold mask_g8_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_2_41_21.symm)
    (by decide +kernel)

theorem groupLo_8_2_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g8_2_6, hpr_g8_2_6⟩
  | 7 => exact ⟨ivs_g8_2_7, hpr_g8_2_7⟩
  | 8 => exact ⟨ivs_g8_2_8, hpr_g8_2_8⟩
  | 9 => exact ⟨ivs_g8_2_9, hpr_g8_2_9⟩
  | 10 => exact ⟨ivs_g8_2_10, hpr_g8_2_10⟩
  | 11 => exact ⟨ivs_g8_2_11, hpr_g8_2_11⟩
  | 12 => exact ⟨ivs_g8_2_12, hpr_g8_2_12⟩
  | 13 => exact ⟨ivs_g8_2_13, hpr_g8_2_13⟩
  | 14 => exact ⟨ivs_g8_2_14, hpr_g8_2_14⟩
  | 15 => exact ⟨ivs_g8_2_15, hpr_g8_2_15⟩
  | 16 => exact ⟨ivs_g8_2_16, hpr_g8_2_16⟩
  | 17 => exact ⟨ivs_g8_2_17, hpr_g8_2_17⟩
  | 18 => exact ⟨ivs_g8_2_18, hpr_g8_2_18⟩
  | 19 => exact ⟨ivs_g8_2_19, hpr_g8_2_19⟩
  | 20 => exact ⟨ivs_g8_2_20, hpr_g8_2_20⟩
  | 21 => exact ⟨ivs_g8_2_21, hpr_g8_2_21⟩
  | 22 => exact ⟨ivs_g8_2_22, hpr_g8_2_22⟩
  | 23 => exact ⟨ivs_g8_2_23, hpr_g8_2_23⟩
  | 24 => exact ⟨ivs_g8_2_24, hpr_g8_2_24⟩
  | 25 => exact ⟨ivs_g8_2_25, hpr_g8_2_25⟩
  | 26 => exact ⟨ivs_g8_2_26, hpr_g8_2_26⟩
  | 27 => exact ⟨ivs_g8_2_27, hpr_g8_2_27⟩
  | 28 => exact ⟨ivs_g8_2_28, hpr_g8_2_28⟩
  | 29 => exact ⟨ivs_g8_2_29, hpr_g8_2_29⟩
  | 30 => exact ⟨ivs_g8_2_30, hpr_g8_2_30⟩
  | 31 => exact ⟨ivs_g8_2_31, hpr_g8_2_31⟩
  | 32 => exact ⟨ivs_g8_2_32, hpr_g8_2_32⟩
  | 33 => exact ⟨ivs_g8_2_33, hpr_g8_2_33⟩
  | 34 => exact ⟨ivs_g8_2_34, hpr_g8_2_34⟩
  | 35 => exact ⟨ivs_g8_2_35, hpr_g8_2_35⟩
  | 36 => exact ⟨ivs_g8_2_36, hpr_g8_2_36⟩
  | 37 => exact ⟨ivs_g8_2_37, hpr_g8_2_37⟩
  | 38 => exact ⟨ivs_g8_2_38, hpr_g8_2_38⟩
  | 39 => exact ⟨ivs_g8_2_39, hpr_g8_2_39⟩
  | 40 => exact ⟨ivs_g8_2_40, hpr_g8_2_40⟩
  | 41 => exact ⟨ivs_g8_2_41, hpr_g8_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
