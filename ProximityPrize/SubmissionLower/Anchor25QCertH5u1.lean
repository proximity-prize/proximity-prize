import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g5_1_0 := baseRank_66_31
private abbrev pT_g5_1_0 := tailRank_66_31
private theorem hpT_g5_1_0 : buildWUTables 66 31 = (pB_g5_1_0, pT_g5_1_0) := rank_eq_66_31
private abbrev pB_g5_1_5 := baseRank_83_42
private abbrev pT_g5_1_5 := tailRank_83_42
private theorem hpT_g5_1_5 : buildWUTables 83 42 = (pB_g5_1_5, pT_g5_1_5) := rank_eq_83_42
private abbrev pB_g5_1_6 := baseRank_72_37
private abbrev pT_g5_1_6 := tailRank_72_37
private theorem hpT_g5_1_6 : buildWUTables 72 37 = (pB_g5_1_6, pT_g5_1_6) := rank_eq_72_37
private abbrev pB_g5_1_14 := baseRank_74_35
private abbrev pT_g5_1_14 := tailRank_74_35
private theorem hpT_g5_1_14 : buildWUTables 74 35 = (pB_g5_1_14, pT_g5_1_14) := rank_eq_74_35
private abbrev pB_g5_1_16 := baseRank_55_26
private abbrev pT_g5_1_16 := tailRank_55_26
private theorem hpT_g5_1_16 : buildWUTables 55 26 = (pB_g5_1_16, pT_g5_1_16) := rank_eq_55_26
private abbrev pB_g5_1_20 := baseRank_78_37
private abbrev pT_g5_1_20 := tailRank_78_37
private theorem hpT_g5_1_20 : buildWUTables 78 37 = (pB_g5_1_20, pT_g5_1_20) := rank_eq_78_37
private abbrev pB_g5_1_33 := baseRank_113_56
private abbrev pT_g5_1_33 := tailRank_113_56
private theorem hpT_g5_1_33 : buildWUTables 113 56 = (pB_g5_1_33, pT_g5_1_33) := rank_eq_113_56
private abbrev pB_g5_1_36 := baseRank_95_46
private abbrev pT_g5_1_36 := tailRank_95_46
private theorem hpT_g5_1_36 : buildWUTables 95 46 = (pB_g5_1_36, pT_g5_1_36) := rank_eq_95_46
private abbrev pB_g5_1_39 := baseRank_58_27
private abbrev pT_g5_1_39 := tailRank_58_27
private theorem hpT_g5_1_39 : buildWUTables 58 27 = (pB_g5_1_39, pT_g5_1_39) := rank_eq_58_27
private abbrev pB_g5_1_46 := baseRank_113_56
private abbrev pT_g5_1_46 := tailRank_113_56
private theorem hpT_g5_1_46 : buildWUTables 113 56 = (pB_g5_1_46, pT_g5_1_46) := rank_eq_113_56
private abbrev pB_g5_1_48 := baseRank_117_54
private abbrev pT_g5_1_48 := tailRank_117_54
private theorem hpT_g5_1_48 : buildWUTables 117 54 = (pB_g5_1_48, pT_g5_1_48) := rank_eq_117_54
private abbrev pB_g5_1_55 := baseRank_66_30
private abbrev pT_g5_1_55 := tailRank_66_30
private theorem hpT_g5_1_55 : buildWUTables 66 30 = (pB_g5_1_55, pT_g5_1_55) := rank_eq_66_30
private abbrev pB_g5_1_63 := baseRank_130_61
private abbrev pT_g5_1_63 := tailRank_130_61
private theorem hpT_g5_1_63 : buildWUTables 130 61 = (pB_g5_1_63, pT_g5_1_63) := rank_eq_130_61
private abbrev pB_g5_1_64 := baseRank_118_59
private abbrev pT_g5_1_64 := tailRank_118_59
private theorem hpT_g5_1_64 : buildWUTables 118 59 = (pB_g5_1_64, pT_g5_1_64) := rank_eq_118_59
private abbrev pB_g5_1_68 := baseRank_138_69
private abbrev pT_g5_1_68 := tailRank_138_69
private theorem hpT_g5_1_68 : buildWUTables 138 69 = (pB_g5_1_68, pT_g5_1_68) := rank_eq_138_69
private abbrev pB_g5_1_72 := baseRank_76_37
private abbrev pT_g5_1_72 := tailRank_76_37
private theorem hpT_g5_1_72 : buildWUTables 76 37 = (pB_g5_1_72, pT_g5_1_72) := rank_eq_76_37
private abbrev pB_g5_1_73 := baseRank_139_69
private abbrev pT_g5_1_73 := tailRank_139_69
private theorem hpT_g5_1_73 : buildWUTables 139 69 = (pB_g5_1_73, pT_g5_1_73) := rank_eq_139_69
private abbrev pB_g5_1_74 := baseRank_96_45
private abbrev pT_g5_1_74 := tailRank_96_45
private theorem hpT_g5_1_74 : buildWUTables 96 45 = (pB_g5_1_74, pT_g5_1_74) := rank_eq_96_45
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g5_1_0, pT_g5_1_0)
  | 5 => (pB_g5_1_5, pT_g5_1_5)
  | 6 => (pB_g5_1_6, pT_g5_1_6)
  | 14 => (pB_g5_1_14, pT_g5_1_14)
  | 16 => (pB_g5_1_16, pT_g5_1_16)
  | 20 => (pB_g5_1_20, pT_g5_1_20)
  | 33 => (pB_g5_1_33, pT_g5_1_33)
  | 36 => (pB_g5_1_36, pT_g5_1_36)
  | 39 => (pB_g5_1_39, pT_g5_1_39)
  | 46 => (pB_g5_1_46, pT_g5_1_46)
  | 48 => (pB_g5_1_48, pT_g5_1_48)
  | 55 => (pB_g5_1_55, pT_g5_1_55)
  | 63 => (pB_g5_1_63, pT_g5_1_63)
  | 64 => (pB_g5_1_64, pT_g5_1_64)
  | 68 => (pB_g5_1_68, pT_g5_1_68)
  | 72 => (pB_g5_1_72, pT_g5_1_72)
  | 73 => (pB_g5_1_73, pT_g5_1_73)
  | 74 => (pB_g5_1_74, pT_g5_1_74)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_14 : statsWU 270 74 35 = (336960, 51549720, 16198860, 9464380440) := groupStats_270_74_35
private def ivs_g5_1_4 : List AQInterval := [⟨14, 232, 7, 517421, 1559581, 15713310070, 14412797582, 0⟩, ⟨14, 197, 2, 1559582, 6950000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 14)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (336960, 51549720, 16198860, 9464380440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon true 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_14 : statsWU 269 74 35 = (335520, 51160920, 16128150, 9359404440) := groupStats_269_74_35
private def ivs_g5_1_5 : List AQInterval := [⟨14, 237, 7, 648492, 1593934, 0, 0, 0⟩, ⟨14, 186, 1, 1593935, 6950000, 123251370666, 123346057172, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 14)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (335520, 51160920, 16128150, 9359404440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon true 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_14 : statsWU 268 74 35 = (334080, 50773560, 16057440, 9255204600) := groupStats_268_74_35
private def ivs_g5_1_6 : List AQInterval := [⟨14, 235, 7, 779563, 942435, 0, 0, 0⟩, ⟨14, 230, 6, 942436, 1886796, 44671325811, 43114538899, 0⟩, ⟨14, 199, 2, 1886797, 6950000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 14)
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (334080, 50773560, 16057440, 9255204600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon true 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_6_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_5 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := groupStats_277_83_42
private def ivs_g5_1_7 : List AQInterval := [⟨5, 249, 7, 910634, 1467572, 4726359051, 3038035927, 0⟩, ⟨5, 258, 6, 1467573, 2259627, 5576463374, 4138187932, 0⟩, ⟨5, 218, 2, 2259628, 6950000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 5)
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon true 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_5.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_7_5.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_5 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := groupStats_276_83_42
private theorem hst_g5_1_8_6 : statsWU 261 72 37 = (309394, 45788943, 14488608, 8128611363) := groupStats_261_72_37
private theorem hst_g5_1_8_39 : statsWU 209 58 27 = (162176, 19231520, 6096258, 2735471648) := groupStats_209_58_27
private def ivs_g5_1_8 : List AQInterval := [⟨6, 234, 6, 1041705, 1460965, 0, 0, 0⟩, ⟨39, 187, 4, 1460966, 2955260, 14099336934, 13617223905, 0⟩, ⟨5, 271, 3, 2955261, 6950000, 0, 0, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 39)))
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (425313, 67246711, 22919645, 12661898809)
  | 6 => (309394, 45788943, 14488608, 8128611363)
  | 39 => (162176, 19231520, 6096258, 2735471648)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon true 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_6.symm | inr hi => subst hi; exact hpT_g5_1_39.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_8_6.symm | inr hi => subst hi; exact hst_g5_1_8_39.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_14 : statsWU 265 74 35 = (329760, 49620120, 15845310, 8947233240) := groupStats_265_74_35
private def ivs_g5_1_9 : List AQInterval := [⟨14, 243, 6, 1172776, 2050011, 17729257908, 16617419627, 0⟩, ⟨14, 207, 2, 2050012, 5418212, 244491660543, 244136131366, 0⟩, ⟨14, 317, 4, 5418213, 6950000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 14)
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (329760, 49620120, 15845310, 8947233240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon true 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_14.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_9_14.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_0 : statsWU 181 66 31 = (171648, 18255072, 7289456, 2275514592) := groupStats_181_66_31
private theorem hst_g5_1_10_72 : statsWU 289 76 37 = (383040, 62434380, 18953412, 12252087300) := groupStats_289_76_37
private def ivs_g5_1_10 : List AQInterval := [⟨72, 264, 6, 1303847, 2167123, 19011797662, 17744842942, 0⟩, ⟨0, 130, 1, 2167124, 6950000, 101564035147, 101566661343, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 0) || ((i == 72))
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (171648, 18255072, 7289456, 2275514592)
  | 72 => (383040, 62434380, 18953412, 12252087300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon true 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_72.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_10_0.symm | inr hi => subst hi; exact hst_g5_1_10_72.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_0 : statsWU 180 66 31 = (170496, 18046560, 7239040, 2237773920) := groupStats_180_66_31
private theorem hst_g5_1_11_64 : statsWU 419 118 59 = (1299600, 309524700, 99862810, 88221782700) := groupStats_419_118_59
private def ivs_g5_1_11 : List AQInterval := [⟨64, 397, 9, 1434918, 2227044, 12666584397, 6232148186, 0⟩, ⟨0, 130, 1, 2227045, 6950000, 123151355877, 123209560957, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 0) || ((i == 64))
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (170496, 18046560, 7239040, 2237773920)
  | 64 => (1299600, 309524700, 99862810, 88221782700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon true 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_64.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_11_0.symm | inr hi => subst hi; exact hst_g5_1_11_64.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_5 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) := groupStats_272_83_42
private theorem hst_g5_1_12_16 : statsWU 179 55 26 = (123525, 12699045, 4393350, 1553264505) := groupStats_179_55_26
private theorem hst_g5_1_12_73 : statsWU 454 139 69 = (1915935, 499437785, 173107585, 154709681245) := groupStats_454_139_69
private def ivs_g5_1_12 : List AQInterval := [⟨73, 438, 10, 1565989, 2096309, 15072019469, 381331412, 0⟩, ⟨16, 170, 3, 2096310, 4168017, 6601037602, 6349403313, 0⟩, ⟨5, 278, 3, 4168018, 6950000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 5) || ((i == 16) || ((i == 73)))
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (418089, 65263723, 22521121, 12117559573)
  | 16 => (123525, 12699045, 4393350, 1553264505)
  | 73 => (1915935, 499437785, 173107585, 154709681245)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon true 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_16.symm | inr hi => subst hi; exact hpT_g5_1_73.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_12_16.symm | inr hi => subst hi; exact hst_g5_1_12_73.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_0 : statsWU 178 66 31 = (168192, 17632992, 7138208, 2163537888) := groupStats_178_66_31
private theorem hst_g5_1_13_5 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) := groupStats_271_83_42
private theorem hst_g5_1_13_46 : statsWU 364 113 56 = (1019901, 213523520, 74841228, 53071564028) := groupStats_364_113_56
private def ivs_g5_1_13 : List AQInterval := [⟨46, 356, 8, 1697060, 2286335, 0, 0, 0⟩, ⟨0, 174, 3, 2286336, 4503945, 15357116908, 15057552674, 0⟩, ⟨5, 279, 3, 4503946, 6950000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 46)))
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (168192, 17632992, 7138208, 2163537888)
  | 5 => (416283, 64772491, 22421490, 11983944469)
  | 46 => (1019901, 213523520, 74841228, 53071564028)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon true 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => subst hi; exact hpT_g5_1_46.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_13_5.symm | inr hi => subst hi; exact hst_g5_1_13_46.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_0 : statsWU 177 66 31 = (167040, 17427936, 7087792, 2127037920) := groupStats_177_66_31
private theorem hst_g5_1_14_5 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) := groupStats_270_83_42
private theorem hst_g5_1_14_68 : statsWU 426 138 69 = (1754200, 432164075, 157097360, 125916950075) := groupStats_426_138_69
private def ivs_g5_1_14 : List AQInterval := [⟨68, 420, 9, 1828131, 2589252, 101690931085, 92704330736, 0⟩, ⟨0, 159, 2, 2589253, 5818698, 58014739597, 57819900907, 0⟩, ⟨5, 283, 3, 5818699, 6950000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 68)))
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (167040, 17427936, 7087792, 2127037920)
  | 5 => (414477, 64283065, 22321859, 11851310023)
  | 68 => (1754200, 432164075, 157097360, 125916950075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon true 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => subst hi; exact hpT_g5_1_68.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_14_5.symm | inr hi => subst hi; exact hst_g5_1_14_68.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_0 : statsWU 176 66 31 = (165888, 17224032, 7037376, 2090946912) := groupStats_176_66_31
private theorem hst_g5_1_15_68 : statsWU 425 138 69 = (1749300, 430076675, 156647365, 125027717675) := groupStats_425_138_69
private def ivs_g5_1_15 : List AQInterval := [⟨68, 430, 9, 1959202, 2763797, 0, 0, 0⟩, ⟨0, 133, 1, 2763798, 6950000, 95011288783, 94992572579, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 0) || ((i == 68))
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (165888, 17224032, 7037376, 2090946912)
  | 68 => (1749300, 430076675, 156647365, 125027717675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon true 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_68.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_15_0.symm | inr hi => subst hi; exact hst_g5_1_15_68.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_0 : statsWU 175 66 31 = (164736, 17021280, 6986960, 2055262560) := groupStats_175_66_31
private theorem hst_g5_1_16_5 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) := groupStats_268_83_42
private theorem hst_g5_1_16_33 : statsWU 344 113 56 = (953781, 190083980, 69871208, 44760048608) := groupStats_344_113_56
private def ivs_g5_1_16 : List AQInterval := [⟨33, 348, 7, 2090273, 2775014, 51197856198, 47099946301, 0⟩, ⟨0, 161, 2, 2775015, 5942628, 49619954024, 49406756093, 0⟩, ⟨5, 285, 3, 5942629, 6950000, 0, 0, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 33)))
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (164736, 17021280, 6986960, 2055262560)
  | 5 => (410865, 63309631, 22122597, 11588968657)
  | 33 => (953781, 190083980, 69871208, 44760048608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon true 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => subst hi; exact hpT_g5_1_33.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g5_1_16_5.symm | inr hi => subst hi; exact hst_g5_1_16_33.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_0 : statsWU 174 66 31 = (163584, 16819680, 6936544, 2019982560) := groupStats_174_66_31
private theorem hst_g5_1_17_48 : statsWU 338 117 54 = (987360, 194700000, 74555580, 45158882560) := groupStats_338_117_54
private def ivs_g5_1_17 : List AQInterval := [⟨48, 351, 7, 2221344, 3122459, 48231215669, 44205894974, 0⟩, ⟨0, 135, 1, 3122460, 6950000, 60383045049, 60360265797, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 0) || ((i == 48))
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (163584, 16819680, 6936544, 2019982560)
  | 48 => (987360, 194700000, 74555580, 45158882560)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon true 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_0.symm | inr hi => subst hi; exact hpT_g5_1_48.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_17_0.symm | inr hi => subst hi; exact hst_g5_1_17_48.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_5 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) := groupStats_266_83_42
private theorem hst_g5_1_18_63 : statsWU 348 130 61 = (1232560, 252942795, 103269866, 60639546555) := groupStats_348_130_61
private def ivs_g5_1_18 : List AQInterval := [⟨63, 366, 7, 2352415, 3386097, 95582296529, 90747883910, 0⟩, ⟨5, 233, 2, 3386098, 5711057, 242254479402, 241692020161, 0⟩, ⟨5, 287, 3, 5711058, 6950000, 0, 0, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 5) || ((i == 63))
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (407253, 62343421, 21923335, 11330506579)
  | 63 => (1232560, 252942795, 103269866, 60639546555)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon true 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => subst hi; exact hpT_g5_1_63.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_18_5.symm | inr hi => subst hi; exact hst_g5_1_18_63.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_5 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) := groupStats_265_83_42
private theorem hst_g5_1_19_74 : statsWU 253 96 45 = (492752, 73678982, 30438338, 12857831818) := groupStats_253_96_45
private def ivs_g5_1_19 : List AQInterval := [⟨74, 270, 5, 2483486, 3714758, 15557446021, 10829699837, 0⟩, ⟨5, 206, 1, 3714759, 6950000, 346185012126, 346041236649, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 5) || ((i == 74))
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (405447, 61863025, 21823704, 11202721243)
  | 74 => (492752, 73678982, 30438338, 12857831818)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon true 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => subst hi; exact hpT_g5_1_74.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_19_5.symm | inr hi => subst hi; exact hst_g5_1_19_74.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_5 : statsWU 264 83 42 = (403641, 61384435, 21724073, 11075894893) := groupStats_264_83_42
private theorem hst_g5_1_20_20 : statsWU 203 78 37 = (263340, 31650941, 13207717, 4436575297) := groupStats_203_78_37
private def ivs_g5_1_20 : List AQInterval := [⟨20, 225, 4, 2614557, 4032362, 3436741701, 2849065073, 0⟩, ⟨5, 235, 2, 4032363, 6950000, 0, 0, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403641, 61384435, 21724073, 11075894893)
  | 20 => (263340, 31650941, 13207717, 4436575297)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon true 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g5_1_5.symm | inr hi => subst hi; exact hpT_g5_1_20.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g5_1_20_5.symm | inr hi => subst hi; exact hst_g5_1_20_20.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_36 : statsWU 284 95 46 = (558125, 92048325, 34318225, 17913510675) := groupStats_284_95_46
private def ivs_g5_1_21 : List AQInterval := [⟨36, 302, 5, 2745628, 3512986, 33255840649, 31570110926, 0⟩, ⟨36, 302, 4, 3512987, 4871577, 13743076477, 12466487761, 0⟩, ⟨36, 300, 3, 4871578, 6950000, 0, 0, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 36)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (558125, 92048325, 34318225, 17913510675)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon true 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_36.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_36.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_0 : statsWU 169 66 31 = (157824, 15828960, 6684464, 1849567200) := groupStats_169_66_31
private def ivs_g5_1_22 : List AQInterval := [⟨0, 190, 3, 2876699, 4794170, 5822591469, 5542062650, 0⟩, ⟨0, 172, 2, 4794171, 6950000, 0, 0, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (157824, 15828960, 6684464, 1849567200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon true 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_0 : statsWU 168 66 31 = (156672, 15634272, 6634048, 1816664928) := groupStats_168_66_31
private def ivs_g5_1_23 : List AQInterval := [⟨0, 195, 3, 3007770, 4981263, 862074553, 649303356, 0⟩, ⟨0, 173, 2, 4981264, 6950000, 0, 0, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (156672, 15634272, 6634048, 1816664928)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon true 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_0 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) := groupStats_167_66_31
private def ivs_g5_1_24 : List AQInterval := [⟨0, 198, 3, 3138841, 4967964, 0, 0, 0⟩, ⟨0, 174, 2, 4967965, 6950000, 0, 0, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (155520, 15440736, 6583632, 1784150880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon true 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_0 : statsWU 166 66 31 = (154368, 15248352, 6533216, 1752022752) := groupStats_166_66_31
private def ivs_g5_1_25 : List AQInterval := [⟨0, 196, 3, 3269912, 3665776, 0, 0, 0⟩, ⟨0, 175, 2, 3665777, 6950000, 5104742178, 4936957341, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (154368, 15248352, 6533216, 1752022752)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon true 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_55 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) := groupStats_184_66_30
private def ivs_g5_1_26 : List AQInterval := [⟨55, 214, 3, 3400983, 4247508, 0, 0, 0⟩, ⟨55, 200, 2, 4247509, 6038447, 19124121766, 18887874516, 0⟩, ⟨55, 211, 2, 6038448, 6950000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 55)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (174344, 18805065, 7392074, 2380845105)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon true 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_55.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_55.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_55 : statsWU 183 66 30 = (173197, 18594017, 7341978, 2342012273) := groupStats_183_66_30
private def ivs_g5_1_27 : List AQInterval := [⟨55, 217, 3, 3532054, 4276853, 0, 0, 0⟩, ⟨55, 200, 2, 4276854, 6016781, 17885593921, 17649231540, 0⟩, ⟨55, 212, 2, 6016782, 6950000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 55)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (173197, 18594017, 7341978, 2342012273)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon true 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_55.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_55.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_0 : statsWU 163 66 31 = (150912, 14678112, 6381968, 1657930848) := groupStats_163_66_31
private def ivs_g5_1_28 : List AQInterval := [⟨0, 176, 2, 3663125, 6398084, 41045662106, 40604364469, 0⟩, ⟨0, 189, 2, 6398085, 6950000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150912, 14678112, 6381968, 1657930848)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon true 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_29_0 : statsWU 162 66 31 = (149760, 14490336, 6331552, 1627323360) := groupStats_162_66_31
private def ivs_g5_1_29 : List AQInterval := [⟨0, 180, 2, 3794196, 6819046, 26897755559, 26652699197, 0⟩, ⟨0, 194, 2, 6819047, 6950000, 0, 0, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149760, 14490336, 6331552, 1627323360)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_29 : checkProfileCanon true 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_30_0 : statsWU 161 66 31 = (148608, 14303712, 6281136, 1597090272) := groupStats_161_66_31
private def ivs_g5_1_30 : List AQInterval := [⟨0, 179, 2, 3925267, 6950000, 4669032559, 4475012962, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148608, 14303712, 6281136, 1597090272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_30 : checkProfileCanon true 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_31_0 : statsWU 160 66 31 = (147456, 14118240, 6230720, 1567229280) := groupStats_160_66_31
private def ivs_g5_1_31 : List AQInterval := [⟨0, 179, 2, 4056338, 6950000, 0, 0, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147456, 14118240, 6230720, 1567229280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_31 : checkProfileCanon true 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_31_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_32_0 : statsWU 159 66 31 = (146304, 13933920, 6180304, 1537738080) := groupStats_159_66_31
private def ivs_g5_1_32 : List AQInterval := [⟨0, 180, 2, 4187409, 6950000, 0, 0, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146304, 13933920, 6180304, 1537738080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_32 : checkProfileCanon true 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_32_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_33_0 : statsWU 158 66 31 = (145152, 13750752, 6129888, 1508614368) := groupStats_158_66_31
private def ivs_g5_1_33 : List AQInterval := [⟨0, 182, 2, 4318480, 6950000, 0, 0, 0⟩]
private def mask_g5_1_33 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145152, 13750752, 6129888, 1508614368)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_33 : checkProfileCanon true 33 5 1 ivs_g5_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_33) (mask := mask_g5_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_33_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_34_0 : statsWU 157 66 31 = (144000, 13568736, 6079472, 1479855840) := groupStats_157_66_31
private def ivs_g5_1_34 : List AQInterval := [⟨0, 183, 2, 4449551, 6950000, 0, 0, 0⟩]
private def mask_g5_1_34 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144000, 13568736, 6079472, 1479855840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_34 : checkProfileCanon true 34 5 1 ivs_g5_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_34) (mask := mask_g5_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_34_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_35_0 : statsWU 156 66 31 = (142848, 13387872, 6029056, 1451460192) := groupStats_156_66_31
private def ivs_g5_1_35 : List AQInterval := [⟨0, 184, 2, 4580622, 6950000, 0, 0, 0⟩]
private def mask_g5_1_35 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142848, 13387872, 6029056, 1451460192)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_35 : checkProfileCanon true 35 5 1 ivs_g5_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_35) (mask := mask_g5_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_35_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_36_0 : statsWU 155 66 31 = (141696, 13208160, 5978640, 1423425120) := groupStats_155_66_31
private def ivs_g5_1_36 : List AQInterval := [⟨0, 185, 2, 4711693, 6950000, 0, 0, 0⟩]
private def mask_g5_1_36 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (141696, 13208160, 5978640, 1423425120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_36 : checkProfileCanon true 36 5 1 ivs_g5_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_36) (mask := mask_g5_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_36_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_37_0 : statsWU 154 66 31 = (140544, 13029600, 5928224, 1395748320) := groupStats_154_66_31
private def ivs_g5_1_37 : List AQInterval := [⟨0, 187, 2, 4842764, 6950000, 0, 0, 0⟩]
private def mask_g5_1_37 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (140544, 13029600, 5928224, 1395748320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_37 : checkProfileCanon true 37 5 1 ivs_g5_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_37) (mask := mask_g5_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_37_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_38_0 : statsWU 153 66 31 = (139392, 12852192, 5877808, 1368427488) := groupStats_153_66_31
private def ivs_g5_1_38 : List AQInterval := [⟨0, 188, 2, 4973835, 6950000, 0, 0, 0⟩]
private def mask_g5_1_38 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (139392, 12852192, 5877808, 1368427488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_38 : checkProfileCanon true 38 5 1 ivs_g5_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_38) (mask := mask_g5_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_38_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_39_0 : statsWU 152 66 31 = (138240, 12675936, 5827392, 1341460320) := groupStats_152_66_31
private def ivs_g5_1_39 : List AQInterval := [⟨0, 191, 2, 5104906, 6950000, 0, 0, 0⟩]
private def mask_g5_1_39 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (138240, 12675936, 5827392, 1341460320)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_39 : checkProfileCanon true 39 5 1 ivs_g5_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_39) (mask := mask_g5_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_39_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_40_0 : statsWU 151 66 31 = (137088, 12500832, 5776976, 1314844512) := groupStats_151_66_31
private def ivs_g5_1_40 : List AQInterval := [⟨0, 194, 2, 5235977, 6950000, 0, 0, 0⟩]
private def mask_g5_1_40 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (137088, 12500832, 5776976, 1314844512)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_40 : checkProfileCanon true 40 5 1 ivs_g5_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_40) (mask := mask_g5_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_40_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_41_0 : statsWU 150 66 31 = (135936, 12326880, 5726560, 1288577760) := groupStats_150_66_31
private def ivs_g5_1_41 : List AQInterval := [⟨0, 149, 1, 5367048, 6950000, 40273943824, 40307289287, 0⟩]
private def mask_g5_1_41 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (135936, 12326880, 5726560, 1288577760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_41 : checkProfileCanon true 41 5 1 ivs_g5_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_41) (mask := mask_g5_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_41_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_42_0 : statsWU 149 66 31 = (134784, 12154080, 5676144, 1262657760) := groupStats_149_66_31
private def ivs_g5_1_42 : List AQInterval := [⟨0, 148, 1, 5498119, 6950000, 26128061900, 26138688853, 0⟩]
private def mask_g5_1_42 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (134784, 12154080, 5676144, 1262657760)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_42 : checkProfileCanon true 42 5 1 ivs_g5_1_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_42) (mask := mask_g5_1_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_42_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_43_0 : statsWU 148 66 31 = (133632, 11982432, 5625728, 1237082208) := groupStats_148_66_31
private def ivs_g5_1_43 : List AQInterval := [⟨0, 149, 1, 5629190, 6950000, 15016990540, 15008601108, 0⟩]
private def mask_g5_1_43 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (133632, 11982432, 5625728, 1237082208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_43 : checkProfileCanon true 43 5 1 ivs_g5_1_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_43) (mask := mask_g5_1_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_43_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_44_0 : statsWU 147 66 31 = (132480, 11811936, 5575312, 1211848800) := groupStats_147_66_31
private def ivs_g5_1_44 : List AQInterval := [⟨0, 150, 1, 5760261, 6950000, 6318078055, 6296764227, 0⟩]
private def mask_g5_1_44 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (132480, 11811936, 5575312, 1211848800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_44 : checkProfileCanon true 44 5 1 ivs_g5_1_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_44) (mask := mask_g5_1_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_44_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_45_0 : statsWU 146 66 31 = (131328, 11642592, 5524896, 1186955232) := groupStats_146_66_31
private def ivs_g5_1_45 : List AQInterval := [⟨0, 150, 1, 5891332, 6950000, 0, 0, 0⟩]
private def mask_g5_1_45 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (131328, 11642592, 5524896, 1186955232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_45 : checkProfileCanon true 45 5 1 ivs_g5_1_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_45) (mask := mask_g5_1_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_45_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_46_0 : statsWU 145 66 31 = (130176, 11474400, 5474480, 1162399200) := groupStats_145_66_31
private def ivs_g5_1_46 : List AQInterval := [⟨0, 151, 1, 6022403, 6950000, 0, 0, 0⟩]
private def mask_g5_1_46 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (130176, 11474400, 5474480, 1162399200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_46 : checkProfileCanon true 46 5 1 ivs_g5_1_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_46) (mask := mask_g5_1_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_46_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_47_0 : statsWU 144 66 31 = (129024, 11307360, 5424064, 1138178400) := groupStats_144_66_31
private def ivs_g5_1_47 : List AQInterval := [⟨0, 152, 1, 6153474, 6950000, 0, 0, 0⟩]
private def mask_g5_1_47 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (129024, 11307360, 5424064, 1138178400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_47 : checkProfileCanon true 47 5 1 ivs_g5_1_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_47) (mask := mask_g5_1_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_47_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_48_0 : statsWU 143 66 31 = (127872, 11141472, 5373648, 1114290528) := groupStats_143_66_31
private def ivs_g5_1_48 : List AQInterval := [⟨0, 153, 1, 6284545, 6950000, 0, 0, 0⟩]
private def mask_g5_1_48 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (127872, 11141472, 5373648, 1114290528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_48 : checkProfileCanon true 48 5 1 ivs_g5_1_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_48) (mask := mask_g5_1_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_48_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_49_0 : statsWU 142 66 31 = (126720, 10976736, 5323232, 1090733280) := groupStats_142_66_31
private def ivs_g5_1_49 : List AQInterval := [⟨0, 153, 1, 6415616, 6950000, 0, 0, 0⟩]
private def mask_g5_1_49 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (126720, 10976736, 5323232, 1090733280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_49 : checkProfileCanon true 49 5 1 ivs_g5_1_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_49) (mask := mask_g5_1_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_49_0.symm)
    (by decide +kernel)

private theorem hst_g5_1_50_0 : statsWU 141 66 31 = (125568, 10813152, 5272816, 1067504352) := groupStats_141_66_31
private def ivs_g5_1_50 : List AQInterval := [⟨0, 154, 1, 6546687, 6950000, 0, 0, 0⟩]
private def mask_g5_1_50 (i : Nat) : Bool := (i == 0)
private def pSt_g5_1_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (125568, 10813152, 5272816, 1067504352)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_50 : checkProfileCanon true 50 5 1 ivs_g5_1_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_50) (mask := mask_g5_1_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_0.symm)
    (by intro i hi; unfold mask_g5_1_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_50_0.symm)
    (by decide +kernel)

theorem groupHi_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, hpr_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, hpr_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, hpr_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, hpr_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, hpr_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, hpr_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, hpr_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, hpr_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, hpr_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, hpr_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, hpr_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, hpr_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, hpr_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, hpr_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, hpr_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, hpr_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, hpr_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, hpr_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, hpr_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, hpr_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, hpr_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, hpr_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, hpr_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, hpr_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, hpr_g5_1_28⟩
  | 29 => exact ⟨ivs_g5_1_29, hpr_g5_1_29⟩
  | 30 => exact ⟨ivs_g5_1_30, hpr_g5_1_30⟩
  | 31 => exact ⟨ivs_g5_1_31, hpr_g5_1_31⟩
  | 32 => exact ⟨ivs_g5_1_32, hpr_g5_1_32⟩
  | 33 => exact ⟨ivs_g5_1_33, hpr_g5_1_33⟩
  | 34 => exact ⟨ivs_g5_1_34, hpr_g5_1_34⟩
  | 35 => exact ⟨ivs_g5_1_35, hpr_g5_1_35⟩
  | 36 => exact ⟨ivs_g5_1_36, hpr_g5_1_36⟩
  | 37 => exact ⟨ivs_g5_1_37, hpr_g5_1_37⟩
  | 38 => exact ⟨ivs_g5_1_38, hpr_g5_1_38⟩
  | 39 => exact ⟨ivs_g5_1_39, hpr_g5_1_39⟩
  | 40 => exact ⟨ivs_g5_1_40, hpr_g5_1_40⟩
  | 41 => exact ⟨ivs_g5_1_41, hpr_g5_1_41⟩
  | 42 => exact ⟨ivs_g5_1_42, hpr_g5_1_42⟩
  | 43 => exact ⟨ivs_g5_1_43, hpr_g5_1_43⟩
  | 44 => exact ⟨ivs_g5_1_44, hpr_g5_1_44⟩
  | 45 => exact ⟨ivs_g5_1_45, hpr_g5_1_45⟩
  | 46 => exact ⟨ivs_g5_1_46, hpr_g5_1_46⟩
  | 47 => exact ⟨ivs_g5_1_47, hpr_g5_1_47⟩
  | 48 => exact ⟨ivs_g5_1_48, hpr_g5_1_48⟩
  | 49 => exact ⟨ivs_g5_1_49, hpr_g5_1_49⟩
  | 50 => exact ⟨ivs_g5_1_50, hpr_g5_1_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
