import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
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

private abbrev pB_g11_5_0 := baseRank_89_42
private abbrev pT_g11_5_0 := tailRank_89_42
private theorem hpT_g11_5_0 : buildWUTables 89 42 = (pB_g11_5_0, pT_g11_5_0) := rank_eq_89_42
private abbrev pB_g11_5_2 := baseRank_82_38
private abbrev pT_g11_5_2 := tailRank_82_38
private theorem hpT_g11_5_2 : buildWUTables 82 38 = (pB_g11_5_2, pT_g11_5_2) := rank_eq_82_38
private abbrev pB_g11_5_11 := baseRank_77_38
private abbrev pT_g11_5_11 := tailRank_77_38
private theorem hpT_g11_5_11 : buildWUTables 77 38 = (pB_g11_5_11, pT_g11_5_11) := rank_eq_77_38
private abbrev pB_g11_5_12 := baseRank_66_33
private abbrev pT_g11_5_12 := tailRank_66_33
private theorem hpT_g11_5_12 : buildWUTables 66 33 = (pB_g11_5_12, pT_g11_5_12) := rank_eq_66_33
private abbrev pB_g11_5_14 := baseRank_68_31
private abbrev pT_g11_5_14 := tailRank_68_31
private theorem hpT_g11_5_14 : buildWUTables 68 31 = (pB_g11_5_14, pT_g11_5_14) := rank_eq_68_31
private abbrev pB_g11_5_16 := baseRank_73_33
private abbrev pT_g11_5_16 := tailRank_73_33
private theorem hpT_g11_5_16 : buildWUTables 73 33 = (pB_g11_5_16, pT_g11_5_16) := rank_eq_73_33
private abbrev pB_g11_5_20 := baseRank_63_29
private abbrev pT_g11_5_20 := tailRank_63_29
private theorem hpT_g11_5_20 : buildWUTables 63 29 = (pB_g11_5_20, pT_g11_5_20) := rank_eq_63_29
private abbrev pB_g11_5_22 := baseRank_63_31
private abbrev pT_g11_5_22 := tailRank_63_31
private theorem hpT_g11_5_22 : buildWUTables 63 31 = (pB_g11_5_22, pT_g11_5_22) := rank_eq_63_31
private def pTbl_g11_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_5_0, pT_g11_5_0)
  | 2 => (pB_g11_5_2, pT_g11_5_2)
  | 11 => (pB_g11_5_11, pT_g11_5_11)
  | 12 => (pB_g11_5_12, pT_g11_5_12)
  | 14 => (pB_g11_5_14, pT_g11_5_14)
  | 16 => (pB_g11_5_16, pT_g11_5_16)
  | 20 => (pB_g11_5_20, pT_g11_5_20)
  | 22 => (pB_g11_5_22, pT_g11_5_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_5_6_11 : statsWU 278 77 38 = (375180, 59169500, 18791240, 11188592480) := groupStats_278_77_38
private def ivs_g11_5_6 : List AQInterval := [⟨11, 235, 3, 765615, 1783362, 62300939700, 61867633653, 0⟩, ⟨11, 234, 3, 1783363, 2033016, 0, 0, 0⟩, ⟨11, 248, 3, 2033017, 2588435, 0, 0, 0⟩, ⟨11, 238, 2, 2588436, 3698040, 101427346374, 101147723394, 0⟩, ⟨11, 238, 2, 3698041, 4398277, 0, 0, 0⟩, ⟨11, 256, 2, 4398278, 6000000, 0, 0, 0⟩]
private def mask_g11_5_6 (i : Nat) : Bool := (i == 11)
private def pSt_g11_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375180, 59169500, 18791240, 11188592480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_6 : checkProfileCanon false 6 11 5 ivs_g11_5_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_6) (mask := mask_g11_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_6_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_7_2 : statsWU 293 82 38 = (444015, 73891350, 23622950, 14730518790) := groupStats_293_82_38
private def ivs_g11_5_7 : List AQInterval := [⟨2, 246, 4, 896686, 917806, 0, 0, 0⟩, ⟨2, 240, 3, 917807, 1481937, 166242006039, 165747378975, 0⟩, ⟨2, 251, 3, 1481938, 2274157, 75384412618, 74903669438, 0⟩, ⟨2, 264, 3, 2274158, 2977351, 0, 0, 0⟩, ⟨2, 258, 2, 2977352, 4282830, 262357597467, 262006443027, 0⟩, ⟨2, 233, 1, 4282831, 6000000, 0, 0, 0⟩]
private def mask_g11_5_7 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (444015, 73891350, 23622950, 14730518790)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_7 : checkProfileCanon false 7 11 5 ivs_g11_5_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_7) (mask := mask_g11_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_7_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_8_2 : statsWU 292 82 38 = (442260, 73377135, 23527530, 14579853795) := groupStats_292_82_38
private def ivs_g11_5_8 : List AQInterval := [⟨2, 247, 3, 1027757, 1689977, 175150760546, 174636967513, 0⟩, ⟨2, 247, 3, 1689978, 2130250, 18840479178, 18393175308, 0⟩, ⟨2, 258, 3, 2130251, 2727812, 0, 0, 0⟩, ⟨2, 271, 3, 2727813, 3156521, 0, 0, 0⟩, ⟨2, 236, 1, 3156522, 6000000, 564431613030, 564207961095, 0⟩]
private def mask_g11_5_8 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442260, 73377135, 23527530, 14579853795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_8 : checkProfileCanon false 8 11 5 ivs_g11_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_8) (mask := mask_g11_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_8_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_9_0 : statsWU 296 89 42 = (521160, 88370504, 30077898, 17843330912) := groupStats_296_89_42
private theorem hst_g11_5_9_11 : statsWU 275 77 38 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_38
private def ivs_g11_5_9 : List AQInterval := [⟨11, 243, 3, 1158828, 2252716, 24198945496, 23775503708, 0⟩, ⟨11, 242, 3, 2252717, 2357020, 0, 0, 0⟩, ⟨0, 266, 3, 2357021, 3027989, 0, 0, 0⟩, ⟨11, 244, 2, 3027990, 4113561, 85411338366, 85131715386, 0⟩, ⟨11, 243, 2, 4113562, 4534290, 0, 0, 0⟩, ⟨11, 260, 2, 4534291, 6000000, 0, 0, 0⟩]
private def mask_g11_5_9 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521160, 88370504, 30077898, 17843330912)
  | 11 => (370500, 57873140, 18551780, 10829497640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_9 : checkProfileCanon false 9 11 5 ivs_g11_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_9) (mask := mask_g11_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_9_0.symm | inr hi => subst hi; exact hst_g11_5_9_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_10_0 : statsWU 295 89 42 = (519096, 87759560, 29955950, 17662491488) := groupStats_295_89_42
private theorem hst_g11_5_10_11 : statsWU 274 77 38 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_38
private def ivs_g11_5_10 : List AQInterval := [⟨11, 242, 3, 1289899, 2344618, 0, 0, 0⟩, ⟨11, 244, 3, 2344619, 2415109, 0, 0, 0⟩, ⟨0, 268, 3, 2415110, 3119352, 3096263497, 2565287510, 0⟩, ⟨11, 244, 2, 3119353, 4131299, 73347346374, 73073297274, 0⟩, ⟨11, 245, 2, 4131300, 4628473, 0, 0, 0⟩, ⟨11, 261, 2, 4628474, 6000000, 0, 0, 0⟩]
private def mask_g11_5_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519096, 87759560, 29955950, 17662491488)
  | 11 => (368940, 57444140, 18471960, 10711522640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_10 : checkProfileCanon false 10 11 5 ivs_g11_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_10) (mask := mask_g11_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_10_0.symm | inr hi => subst hi; exact hst_g11_5_10_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_11_0 : statsWU 294 89 42 = (517032, 87150680, 29834002, 17482871888) := groupStats_294_89_42
private theorem hst_g11_5_11_11 : statsWU 273 77 38 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_38
private def ivs_g11_5_11 : List AQInterval := [⟨11, 247, 3, 1420970, 2485127, 0, 0, 0⟩, ⟨0, 269, 3, 2485128, 3160247, 0, 0, 0⟩, ⟨0, 270, 3, 3160248, 3208280, 0, 0, 0⟩, ⟨11, 245, 2, 3208281, 4154792, 74691342366, 74415435306, 0⟩, ⟨11, 245, 2, 4154793, 4500491, 0, 0, 0⟩, ⟨11, 262, 2, 4500492, 6000000, 0, 0, 0⟩]
private def mask_g11_5_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517032, 87150680, 29834002, 17482871888)
  | 11 => (367380, 57016700, 18392140, 10594404080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_11 : checkProfileCanon false 11 11 5 ivs_g11_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_11) (mask := mask_g11_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_11_0.symm | inr hi => subst hi; exact hst_g11_5_11_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_12_0 : statsWU 293 89 42 = (514968, 86543864, 29712054, 17304467984) := groupStats_293_89_42
private theorem hst_g11_5_12_2 : statsWU 288 82 38 = (435240, 71337825, 23145850, 13987425465) := groupStats_288_82_38
private theorem hst_g11_5_12_11 : statsWU 272 77 38 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_38
private def ivs_g11_5_12 : List AQInterval := [⟨2, 260, 3, 1552041, 2597140, 60590773434, 60096309537, 0⟩, ⟨2, 259, 3, 2597141, 2729802, 0, 0, 0⟩, ⟨0, 274, 3, 2729803, 3375557, 0, 0, 0⟩, ⟨11, 246, 2, 3375558, 4258095, 63987346374, 63715155234, 0⟩, ⟨11, 246, 2, 4258096, 4500780, 0, 0, 0⟩, ⟨11, 218, 1, 4500781, 6000000, 0, 0, 0⟩]
private def mask_g11_5_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514968, 86543864, 29712054, 17304467984)
  | 2 => (435240, 71337825, 23145850, 13987425465)
  | 11 => (365820, 56590820, 18312320, 10478138840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_12 : checkProfileCanon false 12 11 5 ivs_g11_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_12) (mask := mask_g11_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_12_2.symm | inr hi => subst hi; exact hst_g11_5_12_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_13_0 : statsWU 292 89 42 = (512904, 85939112, 29590106, 17127275648) := groupStats_292_89_42
private theorem hst_g11_5_13_2 : statsWU 287 82 38 = (433485, 70832385, 23050430, 13841858745) := groupStats_287_82_38
private theorem hst_g11_5_13_11 : statsWU 271 77 38 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_38
private def ivs_g11_5_13 : List AQInterval := [⟨2, 262, 3, 1683112, 2732013, 36757179913, 36268245035, 0⟩, ⟨2, 262, 3, 2732014, 2838399, 0, 0, 0⟩, ⟨0, 276, 3, 2838400, 3443852, 0, 0, 0⟩, ⟨11, 248, 2, 3443853, 4365254, 66691338366, 66415431306, 0⟩, ⟨11, 248, 2, 4365255, 4637426, 0, 0, 0⟩, ⟨11, 220, 1, 4637427, 6000000, 0, 0, 0⟩]
private def mask_g11_5_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512904, 85939112, 29590106, 17127275648)
  | 2 => (433485, 70832385, 23050430, 13841858745)
  | 11 => (364260, 56166500, 18232500, 10362723800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_13 : checkProfileCanon false 13 11 5 ivs_g11_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_13) (mask := mask_g11_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_13_2.symm | inr hi => subst hi; exact hst_g11_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_14_0 : statsWU 291 89 42 = (510840, 85336424, 29468158, 16951290752) := groupStats_291_89_42
private theorem hst_g11_5_14_2 : statsWU 286 82 38 = (431730, 70328700, 22955010, 13697301150) := groupStats_286_82_38
private theorem hst_g11_5_14_11 : statsWU 270 77 38 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_38
private def ivs_g11_5_14 : List AQInterval := [⟨2, 262, 3, 1814183, 2826099, 0, 0, 0⟩, ⟨2, 264, 3, 2826100, 2895843, 0, 0, 0⟩, ⟨0, 277, 3, 2895844, 3468950, 0, 0, 0⟩, ⟨11, 247, 2, 3468951, 4332414, 53297350389, 53028875169, 0⟩, ⟨11, 248, 2, 4332415, 4562062, 0, 0, 0⟩, ⟨11, 223, 1, 4562063, 6000000, 0, 0, 0⟩]
private def mask_g11_5_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510840, 85336424, 29468158, 16951290752)
  | 2 => (431730, 70328700, 22955010, 13697301150)
  | 11 => (362700, 55743740, 18152680, 10248155840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_14 : checkProfileCanon false 14 11 5 ivs_g11_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_14) (mask := mask_g11_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_14_2.symm | inr hi => subst hi; exact hst_g11_5_14_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_15_0 : statsWU 290 89 42 = (508776, 84735800, 29346210, 16776509168) := groupStats_290_89_42
private theorem hst_g11_5_15_2 : statsWU 285 82 38 = (429975, 69826770, 22859590, 13553749170) := groupStats_285_82_38
private theorem hst_g11_5_15_11 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_38
private def ivs_g11_5_15 : List AQInterval := [⟨2, 267, 3, 1945254, 2963943, 0, 0, 0⟩, ⟨0, 278, 3, 2963944, 3490285, 0, 0, 0⟩, ⟨11, 247, 2, 3490286, 4309923, 53297350389, 53028875169, 0⟩, ⟨11, 249, 2, 4309924, 4635764, 8095374588, 7845478968, 0⟩, ⟨11, 226, 1, 4635765, 6000000, 219365682243, 219195988563, 0⟩]
private def mask_g11_5_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508776, 84735800, 29346210, 16776509168)
  | 2 => (429975, 69826770, 22859590, 13553749170)
  | 11 => (361140, 55322540, 18072860, 10134431840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_15 : checkProfileCanon false 15 11 5 ivs_g11_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_15) (mask := mask_g11_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_15_2.symm | inr hi => subst hi; exact hst_g11_5_15_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_16_0 : statsWU 289 89 42 = (506712, 84137240, 29224262, 16602926768) := groupStats_289_89_42
private theorem hst_g11_5_16_2 : statsWU 284 82 38 = (428220, 69326595, 22764170, 13411199295) := groupStats_284_82_38
private theorem hst_g11_5_16_11 : statsWU 268 77 38 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_38
private def ivs_g11_5_16 : List AQInterval := [⟨2, 269, 3, 2076325, 2966659, 0, 0, 0⟩, ⟨0, 278, 3, 2966660, 3475245, 0, 0, 0⟩, ⟨11, 246, 2, 3475246, 4206613, 51979354410, 51712737150, 0⟩, ⟨11, 248, 2, 4206614, 4507046, 6825378633, 6577340973, 0⟩, ⟨0, 274, 2, 4507047, 5956643, 0, 0, 0⟩, ⟨0, 276, 2, 5956644, 6000000, 0, 0, 0⟩]
private def mask_g11_5_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506712, 84137240, 29224262, 16602926768)
  | 2 => (428220, 69326595, 22764170, 13411199295)
  | 11 => (359580, 54902900, 17993040, 10021548680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_16 : checkProfileCanon false 16 11 5 ivs_g11_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_16) (mask := mask_g11_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_16_2.symm | inr hi => subst hi; exact hst_g11_5_16_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_17_0 : statsWU 288 89 42 = (504648, 83540744, 29102314, 16430539424) := groupStats_288_89_42
private theorem hst_g11_5_17_11 : statsWU 267 77 38 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_38
private def ivs_g11_5_17 : List AQInterval := [⟨0, 270, 3, 2207396, 2834768, 101032181052, 100456324215, 0⟩, ⟨0, 272, 3, 2834769, 3227557, 0, 0, 0⟩, ⟨0, 282, 3, 3227558, 3559839, 0, 0, 0⟩, ⟨11, 248, 2, 3559840, 4353270, 54627346374, 54357013194, 0⟩, ⟨11, 248, 2, 4353271, 4485131, 6825378633, 6577340973, 0⟩, ⟨11, 261, 2, 4485132, 5593204, 0, 0, 0⟩, ⟨11, 268, 2, 5593205, 5998181, 0, 0, 0⟩, ⟨11, 269, 2, 5998182, 6000000, 0, 0, 0⟩]
private def mask_g11_5_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504648, 83540744, 29102314, 16430539424)
  | 11 => (358020, 54484820, 17913220, 9909503240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_17 : checkProfileCanon false 17 11 5 ivs_g11_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_17) (mask := mask_g11_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_17_0.symm | inr hi => subst hi; exact hst_g11_5_17_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_18_0 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) := groupStats_287_89_42
private theorem hst_g11_5_18_11 : statsWU 266 77 38 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_38
private def ivs_g11_5_18 : List AQInterval := [⟨0, 275, 3, 2338467, 3194959, 47332988422, 46766719532, 0⟩, ⟨0, 274, 3, 3194960, 3298088, 0, 0, 0⟩, ⟨0, 282, 3, 3298089, 3531681, 0, 0, 0⟩, ⟨11, 246, 2, 3531682, 4164161, 51979354410, 51712737150, 0⟩, ⟨11, 248, 2, 4164162, 4462655, 18729370545, 18475759005, 0⟩, ⟨11, 261, 2, 4462656, 5581161, 0, 0, 0⟩, ⟨11, 269, 2, 5581162, 6000000, 0, 0, 0⟩]
private def mask_g11_5_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502584, 82946312, 28980366, 16259343008)
  | 11 => (356460, 54068300, 17833400, 9798292400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_18 : checkProfileCanon false 18 11 5 ivs_g11_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_18) (mask := mask_g11_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_18_0.symm | inr hi => subst hi; exact hst_g11_5_18_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_19_0 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) := groupStats_286_89_42
private theorem hst_g11_5_19_11 : statsWU 265 77 38 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_38
private def ivs_g11_5_19 : List AQInterval := [⟨0, 277, 3, 2469538, 3335834, 19022595820, 18462776195, 0⟩, ⟨0, 277, 3, 3335835, 3391736, 0, 0, 0⟩, ⟨0, 282, 3, 3391737, 3493904, 0, 0, 0⟩, ⟨11, 246, 2, 3493905, 3982349, 76051338366, 75773573346, 0⟩, ⟨11, 247, 2, 3982350, 4317001, 29369366505, 29112039045, 0⟩, ⟨11, 258, 2, 4317002, 5359409, 0, 0, 0⟩, ⟨11, 269, 2, 5359410, 6000000, 0, 0, 0⟩]
private def mask_g11_5_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500520, 82353944, 28858418, 16089333392)
  | 11 => (354900, 53653340, 17753580, 9687913040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_19 : checkProfileCanon false 19 11 5 ivs_g11_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_19) (mask := mask_g11_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_19_0.symm | inr hi => subst hi; exact hst_g11_5_19_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_20_0 : statsWU 285 89 42 = (498456, 81763640, 28736470, 15920506448) := groupStats_285_89_42
private theorem hst_g11_5_20_11 : statsWU 264 77 38 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_38
private theorem hst_g11_5_20_12 : statsWU 249 66 33 = (250852, 35258867, 10774379, 5964299635) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 66 33 = (38148, 1757987, 1449811, 87819875)) (by decide +kernel : tailPlate 66 33 = (1156, 50677)) (by decide +kernel)
private def ivs_g11_5_20 : List AQInterval := [⟨0, 280, 3, 2600609, 3445882, 0, 0, 0⟩, ⟨12, 238, 2, 3445883, 4470417, 0, 0, 0⟩, ⟨11, 262, 2, 4470418, 5620437, 0, 0, 0⟩, ⟨0, 280, 2, 5620438, 6000000, 0, 0, 0⟩]
private def mask_g11_5_20 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 12))))
private def pSt_g11_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498456, 81763640, 28736470, 15920506448)
  | 11 => (353340, 53239940, 17673760, 9578362040)
  | 12 => (250852, 35258867, 10774379, 5964299635)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_20 : checkProfileCanon false 20 11 5 ivs_g11_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_20) (mask := mask_g11_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => subst hi; exact hpT_g11_5_12.symm)
    (by intro i hi; unfold mask_g11_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_20_11.symm | inr hi => subst hi; exact hst_g11_5_20_12.symm)
    (by decide +kernel)

private theorem hst_g11_5_21_11 : statsWU 263 77 38 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_38
private theorem hst_g11_5_21_16 : statsWU 246 73 33 = (293437, 41283310, 13845106, 6926168458) := groupStats_246_73_33
private theorem hst_g11_5_21_20 : statsWU 234 63 29 = (213675, 28272475, 8728555, 4497121475) := groupStats_234_63_29
private def ivs_g11_5_21 : List AQInterval := [⟨20, 225, 2, 2731680, 3768206, 29020353929, 28839663349, 0⟩, ⟨20, 224, 2, 3768207, 3979492, 0, 0, 0⟩, ⟨16, 242, 2, 3979493, 5076472, 0, 0, 0⟩, ⟨11, 269, 2, 5076473, 5997267, 0, 0, 0⟩, ⟨11, 270, 2, 5997268, 6000000, 0, 0, 0⟩]
private def mask_g11_5_21 (i : Nat) : Bool := (i == 11) || ((i == 16) || ((i == 20)))
private def pSt_g11_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (351780, 52828100, 17593940, 9469636280)
  | 16 => (293437, 41283310, 13845106, 6926168458)
  | 20 => (213675, 28272475, 8728555, 4497121475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_21 : checkProfileCanon false 21 11 5 ivs_g11_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_21) (mask := mask_g11_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_16.symm | inr hi => subst hi; exact hpT_g11_5_20.symm)
    (by intro i hi; unfold mask_g11_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_21_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_21_16.symm | inr hi => subst hi; exact hst_g11_5_21_20.symm)
    (by decide +kernel)

private theorem hst_g11_5_22_11 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_38
private theorem hst_g11_5_22_16 : statsWU 245 73 33 = (292043, 40940386, 13777769, 6841809154) := groupStats_245_73_33
private theorem hst_g11_5_22_20 : statsWU 233 63 29 = (212625, 28026775, 8684750, 4439627675) := groupStats_233_63_29
private def ivs_g11_5_22 : List AQInterval := [⟨20, 226, 2, 2862751, 3896025, 17938756751, 17760561316, 0⟩, ⟨20, 225, 2, 3896026, 4006134, 0, 0, 0⟩, ⟨16, 243, 2, 4006135, 5122973, 0, 0, 0⟩, ⟨11, 270, 2, 5122974, 6000000, 365314563, 93123423, 0⟩]
private def mask_g11_5_22 (i : Nat) : Bool := (i == 11) || ((i == 16) || ((i == 20)))
private def pSt_g11_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (350220, 52417820, 17514120, 9361732640)
  | 16 => (292043, 40940386, 13777769, 6841809154)
  | 20 => (212625, 28026775, 8684750, 4439627675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_22 : checkProfileCanon false 22 11 5 ivs_g11_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_22) (mask := mask_g11_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_16.symm | inr hi => subst hi; exact hpT_g11_5_20.symm)
    (by intro i hi; unfold mask_g11_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_22_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_22_16.symm | inr hi => subst hi; exact hst_g11_5_22_20.symm)
    (by decide +kernel)

private theorem hst_g11_5_23_11 : statsWU 261 77 38 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_38
private theorem hst_g11_5_23_16 : statsWU 244 73 33 = (290649, 40598856, 13710432, 6758134304) := groupStats_244_73_33
private theorem hst_g11_5_23_22 : statsWU 236 63 31 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_31
private def ivs_g11_5_23 : List AQInterval := [⟨22, 230, 2, 2993822, 4026114, 9721148434, 9540670646, 0⟩, ⟨22, 230, 2, 4026115, 4110866, 0, 0, 0⟩, ⟨16, 245, 2, 4110867, 5226847, 0, 0, 0⟩, ⟨11, 270, 2, 5226848, 6000000, 0, 0, 0⟩]
private def mask_g11_5_23 (i : Nat) : Bool := (i == 11) || ((i == 16) || ((i == 22)))
private def pSt_g11_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348660, 52009100, 17434300, 9254648000)
  | 16 => (290649, 40598856, 13710432, 6758134304)
  | 22 => (217008, 28931936, 8892400, 4639984624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_23 : checkProfileCanon false 23 11 5 ivs_g11_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_23) (mask := mask_g11_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_5_16.symm | inr hi => subst hi; exact hpT_g11_5_22.symm)
    (by intro i hi; unfold mask_g11_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_23_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_5_23_16.symm | inr hi => subst hi; exact hst_g11_5_23_22.symm)
    (by decide +kernel)

private theorem hst_g11_5_24_11 : statsWU 260 77 38 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_38
private theorem hst_g11_5_24_12 : statsWU 245 66 33 = (246228, 34114427, 10571671, 5681044955) := groupStats_245_66_33
private def ivs_g11_5_24 : List AQInterval := [⟨12, 235, 2, 3124893, 4063184, 20636307057, 20438048433, 0⟩, ⟨12, 237, 2, 4063185, 4303563, 0, 0, 0⟩, ⟨11, 257, 2, 4303564, 5213391, 0, 0, 0⟩, ⟨11, 270, 2, 5213392, 6000000, 0, 0, 0⟩]
private def mask_g11_5_24 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (347100, 51601940, 17354480, 9148379240)
  | 12 => (246228, 34114427, 10571671, 5681044955)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_24 : checkProfileCanon false 24 11 5 ivs_g11_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_24) (mask := mask_g11_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => subst hi; exact hpT_g11_5_12.symm)
    (by intro i hi; unfold mask_g11_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_24_11.symm | inr hi => subst hi; exact hst_g11_5_24_12.symm)
    (by decide +kernel)

private theorem hst_g11_5_25_11 : statsWU 259 77 38 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_38
private theorem hst_g11_5_25_12 : statsWU 244 66 33 = (245072, 33831207, 10520994, 5611656055) := groupStats_244_66_33
private def ivs_g11_5_25 : List AQInterval := [⟨12, 239, 2, 3255964, 4215935, 25301894653, 25098132815, 0⟩, ⟨12, 239, 2, 4215936, 4401517, 0, 0, 0⟩, ⟨11, 258, 2, 4401518, 5274534, 0, 0, 0⟩, ⟨11, 271, 2, 5274535, 6000000, 0, 0, 0⟩]
private def mask_g11_5_25 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345540, 51196340, 17274660, 9042923240)
  | 12 => (245072, 33831207, 10520994, 5611656055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_25 : checkProfileCanon false 25 11 5 ivs_g11_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_25) (mask := mask_g11_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => subst hi; exact hpT_g11_5_12.symm)
    (by intro i hi; unfold mask_g11_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_25_11.symm | inr hi => subst hi; exact hst_g11_5_25_12.symm)
    (by decide +kernel)

private theorem hst_g11_5_26_11 : statsWU 258 77 38 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_38
private theorem hst_g11_5_26_12 : statsWU 243 66 33 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_33
private def ivs_g11_5_26 : List AQInterval := [⟨12, 241, 2, 3387035, 4366907, 14204294653, 14001909611, 0⟩, ⟨12, 241, 2, 4366908, 4481155, 0, 0, 0⟩, ⟨11, 260, 2, 4481156, 5405188, 0, 0, 0⟩, ⟨11, 271, 2, 5405189, 6000000, 0, 0, 0⟩]
private def mask_g11_5_26 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (343980, 50792300, 17194840, 8938276880)
  | 12 => (243916, 33549143, 10470317, 5542832439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_26 : checkProfileCanon false 26 11 5 ivs_g11_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_26) (mask := mask_g11_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => subst hi; exact hpT_g11_5_12.symm)
    (by intro i hi; unfold mask_g11_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_26_11.symm | inr hi => subst hi; exact hst_g11_5_26_12.symm)
    (by decide +kernel)

private theorem hst_g11_5_27_11 : statsWU 257 77 38 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_38
private theorem hst_g11_5_27_14 : statsWU 247 68 31 = (260224, 36436528, 11463616, 6121595408) := groupStats_247_68_31
private def ivs_g11_5_27 : List AQInterval := [⟨14, 244, 2, 3518106, 4467048, 16575472573, 16364027594, 0⟩, ⟨14, 245, 2, 4467049, 4623526, 0, 0, 0⟩, ⟨11, 262, 2, 4623527, 5524526, 0, 0, 0⟩, ⟨11, 272, 2, 5524527, 6000000, 0, 0, 0⟩]
private def mask_g11_5_27 (i : Nat) : Bool := (i == 11) || ((i == 14))
private def pSt_g11_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (342420, 50389820, 17115020, 8834437040)
  | 14 => (260224, 36436528, 11463616, 6121595408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_27 : checkProfileCanon false 27 11 5 ivs_g11_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_27) (mask := mask_g11_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_27_11.symm | inr hi => subst hi; exact hst_g11_5_27_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_28_11 : statsWU 256 77 38 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_38
private theorem hst_g11_5_28_14 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) := groupStats_246_68_31
private def ivs_g11_5_28 : List AQInterval := [⟨14, 245, 2, 3649177, 4573698, 3599475813, 3390926949, 0⟩, ⟨14, 246, 2, 4573699, 4649413, 0, 0, 0⟩, ⟨11, 263, 2, 4649414, 5570942, 0, 0, 0⟩, ⟨11, 272, 2, 5570943, 6000000, 0, 0, 0⟩]
private def mask_g11_5_28 (i : Nat) : Bool := (i == 11) || ((i == 14))
private def pSt_g11_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340860, 49988900, 17035200, 8731400600)
  | 14 => (259008, 36136176, 11408880, 6047408464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_28 : checkProfileCanon false 28 11 5 ivs_g11_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_28) (mask := mask_g11_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_11.symm | inr hi => subst hi; exact hpT_g11_5_14.symm)
    (by intro i hi; unfold mask_g11_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_28_11.symm | inr hi => subst hi; exact hst_g11_5_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_5_29_2 : statsWU 271 82 38 = (405405, 62984025, 21523710, 11647645425) := groupStats_271_82_38
private theorem hst_g11_5_29_16 : statsWU 238 73 33 = (282285, 38578950, 13306410, 6270302610) := groupStats_238_73_33
private def ivs_g11_5_29 : List AQInterval := [⟨16, 242, 2, 3780248, 4725241, 29868230347, 29638372508, 0⟩, ⟨16, 243, 2, 4725242, 4954793, 0, 0, 0⟩, ⟨2, 276, 2, 4954794, 5874767, 0, 0, 0⟩, ⟨2, 278, 2, 5874768, 6000000, 0, 0, 0⟩]
private def mask_g11_5_29 (i : Nat) : Bool := (i == 2) || ((i == 16))
private def pSt_g11_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (405405, 62984025, 21523710, 11647645425)
  | 16 => (282285, 38578950, 13306410, 6270302610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_29 : checkProfileCanon false 29 11 5 ivs_g11_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_29) (mask := mask_g11_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => subst hi; exact hpT_g11_5_16.symm)
    (by intro i hi; unfold mask_g11_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_29_2.symm | inr hi => subst hi; exact hst_g11_5_29_16.symm)
    (by decide +kernel)

private theorem hst_g11_5_30_0 : statsWU 275 89 42 = (477816, 75974120, 27516990, 14296375808) := groupStats_275_89_42
private theorem hst_g11_5_30_16 : statsWU 237 73 33 = (280891, 38247178, 13239073, 6191340874) := groupStats_237_73_33
private def ivs_g11_5_30 : List AQInterval := [⟨16, 244, 2, 3911319, 4897717, 16485830347, 16257632762, 0⟩, ⟨16, 245, 2, 4897718, 5052587, 0, 0, 0⟩, ⟨0, 282, 2, 5052588, 6000000, 86331901395, 85964444547, 0⟩]
private def mask_g11_5_30 (i : Nat) : Bool := (i == 0) || ((i == 16))
private def pSt_g11_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (477816, 75974120, 27516990, 14296375808)
  | 16 => (280891, 38247178, 13239073, 6191340874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_30 : checkProfileCanon false 30 11 5 ivs_g11_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_30) (mask := mask_g11_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_16.symm)
    (by intro i hi; unfold mask_g11_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_30_0.symm | inr hi => subst hi; exact hst_g11_5_30_16.symm)
    (by decide +kernel)

private theorem hst_g11_5_31_2 : statsWU 269 82 38 = (401895, 62034570, 21332870, 11390816970) := groupStats_269_82_38
private theorem hst_g11_5_31_11 : statsWU 253 77 38 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_38
private def ivs_g11_5_31 : List AQInterval := [⟨11, 256, 2, 4042390, 4645648, 52679322455, 52399880110, 0⟩, ⟨11, 256, 2, 4645649, 5004268, 0, 0, 0⟩, ⟨2, 275, 2, 5004269, 5766663, 0, 0, 0⟩, ⟨2, 279, 2, 5766664, 6000000, 0, 0, 0⟩]
private def mask_g11_5_31 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (401895, 62034570, 21332870, 11390816970)
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_31 : checkProfileCanon false 31 11 5 ivs_g11_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_31) (mask := mask_g11_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_2.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_31_2.symm | inr hi => subst hi; exact hst_g11_5_31_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_32_0 : statsWU 273 89 42 = (473688, 74840984, 27273094, 13985328944) := groupStats_273_89_42
private theorem hst_g11_5_32_11 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_38
private def ivs_g11_5_32 : List AQInterval := [⟨11, 258, 2, 4173461, 4965215, 31581330391, 31309226591, 0⟩, ⟨11, 259, 2, 4965216, 5231055, 0, 0, 0⟩, ⟨0, 281, 2, 5231056, 6000000, 0, 0, 0⟩]
private def mask_g11_5_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (473688, 74840984, 27273094, 13985328944)
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_32 : checkProfileCanon false 32 11 5 ivs_g11_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_32) (mask := mask_g11_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_32_0.symm | inr hi => subst hi; exact hst_g11_5_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_33_0 : statsWU 272 89 42 = (471624, 74277512, 27151146, 13831501088) := groupStats_272_89_42
private theorem hst_g11_5_33_11 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_38
private def ivs_g11_5_33 : List AQInterval := [⟨11, 260, 2, 4304532, 5147016, 22221330391, 21951084551, 0⟩, ⟨11, 261, 2, 5147017, 5358598, 0, 0, 0⟩, ⟨0, 280, 2, 5358599, 6000000, 0, 0, 0⟩]
private def mask_g11_5_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (471624, 74277512, 27151146, 13831501088)
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_33 : checkProfileCanon false 33 11 5 ivs_g11_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_33) (mask := mask_g11_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_33_0.symm | inr hi => subst hi; exact hst_g11_5_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_34_0 : statsWU 271 89 42 = (469560, 73716104, 27029198, 13678798112) := groupStats_271_89_42
private theorem hst_g11_5_34_11 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_38
private def ivs_g11_5_34 : List AQInterval := [⟨11, 262, 2, 4435603, 5321043, 12861330391, 12592942511, 0⟩, ⟨11, 263, 2, 5321044, 5468348, 0, 0, 0⟩, ⟨0, 280, 2, 5468349, 6000000, 0, 0, 0⟩]
private def mask_g11_5_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (469560, 73716104, 27029198, 13678798112)
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_34 : checkProfileCanon false 34 11 5 ivs_g11_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_34) (mask := mask_g11_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_5_0.symm | inr hi => subst hi; exact hpT_g11_5_11.symm)
    (by intro i hi; unfold mask_g11_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_5_34_0.symm | inr hi => subst hi; exact hst_g11_5_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_5_35_2 : statsWU 265 82 38 = (394875, 60156720, 20951190, 10888483320) := groupStats_265_82_38
private def ivs_g11_5_35 : List AQInterval := [⟨2, 272, 2, 4566674, 5127343, 98015215010, 97691413870, 0⟩, ⟨2, 273, 2, 5127344, 5521130, 0, 0, 0⟩, ⟨2, 279, 2, 5521131, 6000000, 0, 0, 0⟩]
private def mask_g11_5_35 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394875, 60156720, 20951190, 10888483320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_35 : checkProfileCanon false 35 11 5 ivs_g11_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_35) (mask := mask_g11_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_35_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_36_2 : statsWU 264 82 38 = (393120, 59691645, 20855770, 10765238445) := groupStats_264_82_38
private def ivs_g11_5_36 : List AQInterval := [⟨2, 274, 2, 4697745, 5435614, 59650423846, 59334890231, 0⟩, ⟨2, 276, 2, 5435615, 5766545, 0, 0, 0⟩, ⟨2, 280, 2, 5766546, 6000000, 0, 0, 0⟩]
private def mask_g11_5_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393120, 59691645, 20855770, 10765238445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_36 : checkProfileCanon false 36 11 5 ivs_g11_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_36) (mask := mask_g11_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_37_2 : statsWU 263 82 38 = (391365, 59228325, 20760350, 10642921965) := groupStats_263_82_38
private def ivs_g11_5_37 : List AQInterval := [⟨2, 277, 2, 4828816, 5682214, 45285619423, 44970112010, 0⟩, ⟨2, 278, 2, 5682215, 5899807, 0, 0, 0⟩, ⟨2, 280, 2, 5899808, 6000000, 0, 0, 0⟩]
private def mask_g11_5_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391365, 59228325, 20760350, 10642921965)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_37 : checkProfileCanon false 37 11 5 ivs_g11_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_37) (mask := mask_g11_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_38_2 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) := groupStats_262_82_38
private def ivs_g11_5_38 : List AQInterval := [⟨2, 279, 2, 4959887, 5858955, 28437619423, 28124202215, 0⟩, ⟨2, 280, 2, 5858956, 6000000, 0, 0, 0⟩]
private def mask_g11_5_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389610, 58766760, 20664930, 10521530370)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_38 : checkProfileCanon false 38 11 5 ivs_g11_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_38) (mask := mask_g11_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_39_2 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) := groupStats_261_82_38
private def ivs_g11_5_39 : List AQInterval := [⟨2, 281, 2, 5090958, 6000000, 11589619423, 11278292420, 0⟩]
private def mask_g11_5_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387855, 58306950, 20569510, 10401060150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_39 : checkProfileCanon false 39 11 5 ivs_g11_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_39) (mask := mask_g11_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_40_2 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) := groupStats_260_82_38
private def ivs_g11_5_40 : List AQInterval := [⟨2, 281, 2, 5222029, 6000000, 0, 0, 0⟩]
private def mask_g11_5_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386100, 57848895, 20474090, 10281507795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_40 : checkProfileCanon false 40 11 5 ivs_g11_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_40) (mask := mask_g11_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_5_41_2 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) := groupStats_259_82_38
private def ivs_g11_5_41 : List AQInterval := [⟨2, 281, 2, 5353100, 6000000, 0, 0, 0⟩]
private def mask_g11_5_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384345, 57392595, 20378670, 10162869795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_5_41 : checkProfileCanon false 41 11 5 ivs_g11_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_5) (ySt := yStLit) (pSt := pSt_g11_5_41) (mask := mask_g11_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_5_2.symm)
    (by intro i hi; unfold mask_g11_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_5_41_2.symm)
    (by decide +kernel)

theorem groupLo_11_5_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g11_5_6, hpr_g11_5_6⟩
  | 7 => exact ⟨ivs_g11_5_7, hpr_g11_5_7⟩
  | 8 => exact ⟨ivs_g11_5_8, hpr_g11_5_8⟩
  | 9 => exact ⟨ivs_g11_5_9, hpr_g11_5_9⟩
  | 10 => exact ⟨ivs_g11_5_10, hpr_g11_5_10⟩
  | 11 => exact ⟨ivs_g11_5_11, hpr_g11_5_11⟩
  | 12 => exact ⟨ivs_g11_5_12, hpr_g11_5_12⟩
  | 13 => exact ⟨ivs_g11_5_13, hpr_g11_5_13⟩
  | 14 => exact ⟨ivs_g11_5_14, hpr_g11_5_14⟩
  | 15 => exact ⟨ivs_g11_5_15, hpr_g11_5_15⟩
  | 16 => exact ⟨ivs_g11_5_16, hpr_g11_5_16⟩
  | 17 => exact ⟨ivs_g11_5_17, hpr_g11_5_17⟩
  | 18 => exact ⟨ivs_g11_5_18, hpr_g11_5_18⟩
  | 19 => exact ⟨ivs_g11_5_19, hpr_g11_5_19⟩
  | 20 => exact ⟨ivs_g11_5_20, hpr_g11_5_20⟩
  | 21 => exact ⟨ivs_g11_5_21, hpr_g11_5_21⟩
  | 22 => exact ⟨ivs_g11_5_22, hpr_g11_5_22⟩
  | 23 => exact ⟨ivs_g11_5_23, hpr_g11_5_23⟩
  | 24 => exact ⟨ivs_g11_5_24, hpr_g11_5_24⟩
  | 25 => exact ⟨ivs_g11_5_25, hpr_g11_5_25⟩
  | 26 => exact ⟨ivs_g11_5_26, hpr_g11_5_26⟩
  | 27 => exact ⟨ivs_g11_5_27, hpr_g11_5_27⟩
  | 28 => exact ⟨ivs_g11_5_28, hpr_g11_5_28⟩
  | 29 => exact ⟨ivs_g11_5_29, hpr_g11_5_29⟩
  | 30 => exact ⟨ivs_g11_5_30, hpr_g11_5_30⟩
  | 31 => exact ⟨ivs_g11_5_31, hpr_g11_5_31⟩
  | 32 => exact ⟨ivs_g11_5_32, hpr_g11_5_32⟩
  | 33 => exact ⟨ivs_g11_5_33, hpr_g11_5_33⟩
  | 34 => exact ⟨ivs_g11_5_34, hpr_g11_5_34⟩
  | 35 => exact ⟨ivs_g11_5_35, hpr_g11_5_35⟩
  | 36 => exact ⟨ivs_g11_5_36, hpr_g11_5_36⟩
  | 37 => exact ⟨ivs_g11_5_37, hpr_g11_5_37⟩
  | 38 => exact ⟨ivs_g11_5_38, hpr_g11_5_38⟩
  | 39 => exact ⟨ivs_g11_5_39, hpr_g11_5_39⟩
  | 40 => exact ⟨ivs_g11_5_40, hpr_g11_5_40⟩
  | 41 => exact ⟨ivs_g11_5_41, hpr_g11_5_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
