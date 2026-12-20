import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup43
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

private abbrev pB_g6_1_0 := baseRank_94_46
private abbrev pT_g6_1_0 := tailRank_94_46
private theorem hpT_g6_1_0 : buildWUTables 94 46 = (pB_g6_1_0, pT_g6_1_0) := rank_eq_94_46
private abbrev pB_g6_1_1 := baseRank_65_30
private abbrev pT_g6_1_1 := tailRank_65_30
private theorem hpT_g6_1_1 : buildWUTables 65 30 = (pB_g6_1_1, pT_g6_1_1) := rank_eq_65_30
private abbrev pB_g6_1_2 := baseRank_87_42
private abbrev pT_g6_1_2 := tailRank_87_42
private theorem hpT_g6_1_2 : buildWUTables 87 42 = (pB_g6_1_2, pT_g6_1_2) := rank_eq_87_42
private abbrev pB_g6_1_10 := baseRank_52_24
private abbrev pT_g6_1_10 := tailRank_52_24
private theorem hpT_g6_1_10 : buildWUTables 52 24 = (pB_g6_1_10, pT_g6_1_10) := rank_eq_52_24
private abbrev pB_g6_1_11 := baseRank_82_42
private abbrev pT_g6_1_11 := tailRank_82_42
private theorem hpT_g6_1_11 : buildWUTables 82 42 = (pB_g6_1_11, pT_g6_1_11) := rank_eq_82_42
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 1 => (pB_g6_1_1, pT_g6_1_1)
  | 2 => (pB_g6_1_2, pT_g6_1_2)
  | 10 => (pB_g6_1_10, pT_g6_1_10)
  | 11 => (pB_g6_1_11, pT_g6_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_2 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) := groupStats_295_87_42
private theorem hst_g6_1_5_11 : statsWU 279 82 42 = (421596, 67196199, 22460333, 12778662519) := groupStats_279_82_42
private def ivs_g6_1_5 : List AQInterval := [⟨11, 242, 6, 647549, 1133805, 34000867853, 32552866362, 0⟩, ⟨2, 261, 6, 1133806, 1424288, 36210492852, 34162023897, 0⟩, ⟨11, 250, 5, 1424289, 1770162, 27802460207, 26527125011, 0⟩, ⟨11, 249, 4, 1770163, 2263308, 94852419019, 94041952978, 0⟩, ⟨11, 229, 2, 2263309, 6000000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (499445, 84204449, 28216858, 16932313949)
  | 11 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon false 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_5_2.symm | inr hi => subst hi; exact hst_g6_1_5_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_2 : statsWU 294 87 42 = (497467, 83620939, 28102521, 16760178499) := groupStats_294_87_42
private theorem hst_g6_1_6_11 : statsWU 278 82 42 = (419832, 66704043, 22364188, 12641350995) := groupStats_278_82_42
private def ivs_g6_1_6 : List AQInterval := [⟨11, 247, 6, 778620, 1278855, 10188652866, 9012439063, 0⟩, ⟨2, 266, 6, 1278856, 1567699, 0, 0, 0⟩, ⟨11, 254, 5, 1567700, 1921312, 964573152, 0, 0⟩, ⟨11, 252, 4, 1921313, 2395058, 71952441398, 71151990331, 0⟩, ⟨11, 230, 2, 2395059, 6000000, 0, 0, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (497467, 83620939, 28102521, 16760178499)
  | 11 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon false 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_6_2.symm | inr hi => subst hi; exact hst_g6_1_6_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_2 : statsWU 293 87 42 = (495489, 83039407, 27988184, 16589208091) := groupStats_293_87_42
private theorem hst_g6_1_7_11 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := groupStats_277_82_42
private def ivs_g6_1_7 : List AQInterval := [⟨11, 252, 6, 909691, 1345111, 0, 0, 0⟩, ⟨2, 269, 6, 1345112, 1633179, 0, 0, 0⟩, ⟨11, 256, 5, 1633180, 1978084, 0, 0, 0⟩, ⟨11, 253, 4, 1978085, 2379734, 81917561315, 80857200665, 0⟩, ⟨11, 232, 2, 2379735, 6000000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (495489, 83039407, 27988184, 16589208091)
  | 11 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon false 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_7_2.symm | inr hi => subst hi; exact hst_g6_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_2 : statsWU 292 87 42 = (493511, 82459853, 27873847, 16419398769) := groupStats_292_87_42
private theorem hst_g6_1_8_11 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) := groupStats_276_82_42
private def ivs_g6_1_8 : List AQInterval := [⟨2, 266, 6, 1040762, 1486241, 67063308461, 65308373629, 0⟩, ⟨11, 252, 5, 1486242, 1792527, 35470057497, 34031560430, 0⟩, ⟨2, 272, 5, 1792528, 2124323, 72501359223, 70976214496, 0⟩, ⟨11, 256, 4, 2124324, 2533631, 53492180370, 52486018643, 0⟩, ⟨11, 233, 2, 2533632, 6000000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (493511, 82459853, 27873847, 16419398769)
  | 11 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon false 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_8_2.symm | inr hi => subst hi; exact hst_g6_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_2 : statsWU 291 87 42 = (491533, 81882277, 27759510, 16250746577) := groupStats_291_87_42
private theorem hst_g6_1_9_11 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) := groupStats_275_82_42
private def ivs_g6_1_9 : List AQInterval := [⟨2, 271, 6, 1171833, 1634598, 22766918990, 21383456804, 0⟩, ⟨11, 256, 5, 1634599, 1952350, 3731135750, 2736792269, 0⟩, ⟨2, 277, 5, 1952351, 2307831, 32257268144, 31092117902, 0⟩, ⟨11, 261, 4, 2307832, 2768747, 33066464856, 32054231007, 0⟩, ⟨11, 235, 2, 2768748, 6000000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491533, 81882277, 27759510, 16250746577)
  | 11 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon false 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_9_2.symm | inr hi => subst hi; exact hst_g6_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_2 : statsWU 290 87 42 = (489555, 81306679, 27645173, 16083247559) := groupStats_290_87_42
private theorem hst_g6_1_10_11 : statsWU 274 82 42 = (412776, 64753059, 21979608, 12101895099) := groupStats_274_82_42
private def ivs_g6_1_10 : List AQInterval := [⟨2, 276, 6, 1302904, 1713101, 0, 0, 0⟩, ⟨11, 259, 5, 1713102, 2031196, 5456984094, 4431103904, 0⟩, ⟨2, 279, 5, 2031197, 2382430, 2288512837, 1101125547, 0⟩, ⟨11, 263, 4, 2382431, 2847274, 29625577723, 28701067678, 0⟩, ⟨11, 236, 2, 2847275, 6000000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489555, 81306679, 27645173, 16083247559)
  | 11 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon false 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_10_2.symm | inr hi => subst hi; exact hst_g6_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_0 : statsWU 294 94 46 = (571144, 96937876, 34806320, 19489432284) := groupStats_294_94_46
private theorem hst_g6_1_11_2 : statsWU 289 87 42 = (487577, 80733059, 27530836, 15916897759) := groupStats_289_87_42
private theorem hst_g6_1_11_11 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := groupStats_273_82_42
private def ivs_g6_1_11 : List AQInterval := [⟨11, 255, 5, 1433975, 1822621, 40974267747, 39666553284, 0⟩, ⟨11, 262, 5, 1822622, 2114073, 0, 0, 0⟩, ⟨2, 282, 5, 2114074, 2443175, 26863739871, 23704524008, 0⟩, ⟨11, 264, 4, 2443176, 2892425, 18131718876, 17168328697, 0⟩, ⟨0, 255, 2, 2892426, 4529724, 629351071044, 628696591315, 0⟩, ⟨0, 295, 3, 4529725, 6000000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571144, 96937876, 34806320, 19489432284)
  | 2 => (487577, 80733059, 27530836, 15916897759)
  | 11 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon false 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_11_2.symm | inr hi => subst hi; exact hst_g6_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_0 : statsWU 293 94 46 = (568841, 96260794, 34662406, 19290370176) := groupStats_293_94_46
private theorem hst_g6_1_12_2 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) := groupStats_288_87_42
private theorem hst_g6_1_12_11 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := groupStats_272_82_42
private def ivs_g6_1_12 : List AQInterval := [⟨11, 260, 5, 1565046, 1999136, 19871969404, 18881556538, 0⟩, ⟨2, 278, 5, 1999137, 2311201, 26892139886, 25715340973, 0⟩, ⟨0, 291, 5, 2311202, 2679538, 7963907270, 6607383577, 0⟩, ⟨11, 271, 4, 2679539, 3173217, 12803811001, 12003460088, 0⟩, ⟨11, 239, 2, 3173218, 6000000, 0, 0, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (568841, 96260794, 34662406, 19290370176)
  | 2 => (485599, 80161417, 27416499, 15751693221)
  | 11 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon false 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_12_2.symm | inr hi => subst hi; exact hst_g6_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_0 : statsWU 292 94 46 = (566538, 95586015, 34518492, 19092659929) := groupStats_292_94_46
private theorem hst_g6_1_13_2 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) := groupStats_287_87_42
private theorem hst_g6_1_13_11 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_42
private def ivs_g6_1_13 : List AQInterval := [⟨11, 264, 5, 1696117, 2131387, 757938397, 0, 0⟩, ⟨2, 282, 5, 2131388, 2449449, 0, 0, 0⟩, ⟨11, 264, 4, 2449450, 2853681, 28792295302, 27821880817, 0⟩, ⟨0, 289, 4, 2853682, 3339322, 120716888610, 119007046341, 0⟩, ⟨0, 255, 2, 3339323, 6000000, 66506216256, 65945068804, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (566538, 95586015, 34518492, 19092659929)
  | 2 => (483621, 79591753, 27302162, 15587629989)
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon false 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_13_2.symm | inr hi => subst hi; exact hst_g6_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_0 : statsWU 291 94 46 = (564235, 94913539, 34374578, 18896296937) := groupStats_291_94_46
private theorem hst_g6_1_14_2 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) := groupStats_286_87_42
private theorem hst_g6_1_14_11 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_42
private def ivs_g6_1_14 : List AQInterval := [⟨2, 276, 5, 1827188, 2160725, 81478498305, 79843006555, 0⟩, ⟨2, 283, 5, 2160726, 2466469, 0, 0, 0⟩, ⟨11, 264, 4, 2466470, 2842862, 26866864146, 25882090030, 0⟩, ⟨2, 285, 4, 2842863, 3294264, 60220462726, 59030529316, 0⟩, ⟨0, 279, 3, 3294265, 4071672, 287728563199, 286884792221, 0⟩, ⟨0, 300, 3, 4071673, 6000000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (564235, 94913539, 34374578, 18896296937)
  | 2 => (481643, 79024067, 27187825, 15424704107)
  | 11 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon false 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_14_2.symm | inr hi => subst hi; exact hst_g6_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_0 : statsWU 290 94 46 = (561932, 94243366, 34230664, 18701276594) := groupStats_290_94_46
private theorem hst_g6_1_15_2 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) := groupStats_285_87_42
private theorem hst_g6_1_15_11 : statsWU 269 82 42 = (403956, 62354019, 21498883, 11449338579) := groupStats_269_82_42
private def ivs_g6_1_15 : List AQInterval := [⟨2, 282, 5, 1958259, 2365286, 46940511782, 45701263020, 0⟩, ⟨0, 293, 5, 2365287, 2704640, 16469338317, 15087583835, 0⟩, ⟨11, 271, 4, 2704641, 3128142, 18318894431, 17513827432, 0⟩, ⟨0, 296, 4, 3128143, 3686666, 35898611063, 34606714569, 0⟩, ⟨0, 258, 2, 3686667, 6000000, 92959691294, 92428081528, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (561932, 94243366, 34230664, 18701276594)
  | 2 => (479665, 78458359, 27073488, 15262911619)
  | 11 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon false 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_15_2.symm | inr hi => subst hi; exact hst_g6_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_0 : statsWU 289 94 46 = (559629, 93575496, 34086750, 18507594294) := groupStats_289_94_46
private theorem hst_g6_1_16_2 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) := groupStats_284_87_42
private theorem hst_g6_1_16_11 : statsWU 268 82 42 = (402192, 61879503, 21402738, 11321693775) := groupStats_268_82_42
private def ivs_g6_1_16 : List AQInterval := [⟨2, 286, 5, 2089330, 2504359, 10427668007, 8151608435, 0⟩, ⟨11, 264, 4, 2504360, 2818457, 22172539292, 21145951309, 0⟩, ⟨11, 273, 4, 2818458, 3228899, 0, 0, 0⟩, ⟨0, 299, 4, 3228900, 3802005, 34990483321, 33542987514, 0⟩, ⟨0, 263, 2, 3802006, 6000000, 268028942900, 267431676196, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (559629, 93575496, 34086750, 18507594294)
  | 2 => (477687, 77894629, 26959151, 15102248569)
  | 11 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon false 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_16_2.symm | inr hi => subst hi; exact hst_g6_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_0 : statsWU 288 94 46 = (557326, 92909929, 33942836, 18315245431) := groupStats_288_94_46
private theorem hst_g6_1_17_11 : statsWU 267 82 42 = (400428, 61406751, 21306593, 11194996239) := groupStats_267_82_42
private def ivs_g6_1_17 : List AQInterval := [⟨0, 293, 5, 2220401, 2620855, 57951050482, 55855899140, 0⟩, ⟨11, 268, 4, 2620856, 2964977, 25974461486, 24459425235, 0⟩, ⟨0, 291, 4, 2964978, 3413302, 90561447123, 89254861439, 0⟩, ⟨0, 304, 4, 3413303, 4000593, 17398521858, 16288244497, 0⟩, ⟨0, 263, 2, 4000594, 6000000, 149941047894, 149381718513, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (557326, 92909929, 33942836, 18315245431)
  | 11 => (400428, 61406751, 21306593, 11194996239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon false 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_17_0.symm | inr hi => subst hi; exact hst_g6_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_0 : statsWU 287 94 46 = (555023, 92246665, 33798922, 18124225399) := groupStats_287_94_46
private theorem hst_g6_1_18_10 : statsWU 162 52 24 = (99325, 9292325, 3329700, 1030724525) := groupStats_162_52_24
private theorem hst_g6_1_18_11 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) := groupStats_266_82_42
private def ivs_g6_1_18 : List AQInterval := [⟨0, 298, 5, 2351472, 2789959, 16964964334, 15596596078, 0⟩, ⟨11, 272, 4, 2789960, 3163013, 0, 0, 0⟩, ⟨0, 297, 4, 3163014, 3675531, 68055229408, 66719382324, 0⟩, ⟨10, 175, 2, 3675532, 4315056, 3809712995, 3704744288, 0⟩, ⟨10, 149, 1, 4315057, 6000000, 0, 0, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 0) || ((i == 10) || ((i == 11)))
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555023, 92246665, 33798922, 18124225399)
  | 10 => (99325, 9292325, 3329700, 1030724525)
  | 11 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon false 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_10.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_18_10.symm | inr hi => subst hi; exact hst_g6_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_0 : statsWU 286 94 46 = (552720, 91585704, 33655008, 17934529592) := groupStats_286_94_46
private theorem hst_g6_1_19_11 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := groupStats_265_82_42
private def ivs_g6_1_19 : List AQInterval := [⟨0, 302, 5, 2482543, 2853472, 0, 0, 0⟩, ⟨11, 274, 4, 2853473, 3225951, 0, 0, 0⟩, ⟨0, 298, 4, 3225952, 3738138, 30249239736, 28813838327, 0⟩, ⟨11, 272, 3, 3738139, 4370921, 54026227084, 52943085136, 0⟩, ⟨11, 250, 2, 4370922, 6000000, 11840491232, 11474920990, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552720, 91585704, 33655008, 17934529592)
  | 11 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon false 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_19_0.symm | inr hi => subst hi; exact hst_g6_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_0 : statsWU 285 94 46 = (550417, 90927046, 33511094, 17746153404) := groupStats_285_94_46
private theorem hst_g6_1_20_11 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_42
private def ivs_g6_1_20 : List AQInterval := [⟨11, 269, 4, 2613614, 2922740, 32816014726, 31370560170, 0⟩, ⟨11, 276, 4, 2922741, 3275195, 1244639769, 433177271, 0⟩, ⟨0, 299, 4, 3275196, 3781949, 13813279342, 12741179601, 0⟩, ⟨11, 272, 3, 3781950, 4409509, 36213729428, 35434375642, 0⟩, ⟨0, 270, 2, 4409510, 6000000, 318749446840, 318168822039, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550417, 90927046, 33511094, 17746153404)
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon false 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_20_0.symm | inr hi => subst hi; exact hst_g6_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_0 : statsWU 284 94 46 = (548114, 90270691, 33367180, 17559092229) := groupStats_284_94_46
private theorem hst_g6_1_21_1 : statsWU 189 65 30 = (175770, 19361670, 7358160, 2512541940) := groupStats_189_65_30
private theorem hst_g6_1_21_11 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_42
private def ivs_g6_1_21 : List AQInterval := [⟨11, 274, 4, 2744685, 3127782, 18370909834, 17439296035, 0⟩, ⟨0, 295, 4, 3127783, 3570369, 58645749716, 57357447375, 0⟩, ⟨0, 307, 4, 3570370, 4093725, 0, 0, 0⟩, ⟨1, 201, 2, 4093726, 4893519, 45184651130, 44851165607, 0⟩, ⟨1, 213, 2, 4893520, 6000000, 0, 0, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (548114, 90270691, 33367180, 17559092229)
  | 1 => (175770, 19361670, 7358160, 2512541940)
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon false 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_21_1.symm | inr hi => subst hi; exact hst_g6_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_0 : statsWU 283 94 46 = (545811, 89616639, 33223266, 17373341461) := groupStats_283_94_46
private theorem hst_g6_1_22_1 : statsWU 188 65 30 = (174654, 19150746, 7310110, 2472677304) := groupStats_188_65_30
private theorem hst_g6_1_22_10 : statsWU 158 52 24 = (96425, 8826875, 3229900, 956016175) := groupStats_158_52_24
private theorem hst_g6_1_22_11 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_42
private def ivs_g6_1_22 : List AQInterval := [⟨11, 277, 4, 2875756, 3264558, 0, 0, 0⟩, ⟨0, 299, 4, 3264559, 3745466, 33101648568, 31553474892, 0⟩, ⟨10, 175, 2, 3745467, 4293863, 0, 0, 0⟩, ⟨1, 204, 2, 4293864, 5207423, 26131182701, 25891866538, 0⟩, ⟨1, 214, 2, 5207424, 6000000, 0, 0, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545811, 89616639, 33223266, 17373341461)
  | 1 => (174654, 19150746, 7310110, 2472677304)
  | 10 => (96425, 8826875, 3229900, 956016175)
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon false 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_10.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_22_10.symm | inr hi => subst hi; exact hst_g6_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_0 : statsWU 282 94 46 = (543508, 88964890, 33079352, 17188896494) := groupStats_282_94_46
private theorem hst_g6_1_23_1 : statsWU 187 65 30 = (173538, 18940938, 7262060, 2433233400) := groupStats_187_65_30
private theorem hst_g6_1_23_2 : statsWU 277 87 42 = (463841, 74003903, 26158792, 14008899179) := groupStats_277_87_42
private theorem hst_g6_1_23_11 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_42
private def ivs_g6_1_23 : List AQInterval := [⟨2, 288, 4, 3006827, 3319037, 44510350727, 42920171301, 0⟩, ⟨0, 301, 4, 3319038, 3820792, 27901592529, 26815788354, 0⟩, ⟨11, 272, 3, 3820793, 4364316, 37456627282, 36652074706, 0⟩, ⟨1, 205, 2, 4364317, 5301034, 20629203766, 20375926836, 0⟩, ⟨1, 215, 2, 5301035, 6000000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 2) || ((i == 11))))
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543508, 88964890, 33079352, 17188896494)
  | 1 => (173538, 18940938, 7262060, 2433233400)
  | 2 => (463841, 74003903, 26158792, 14008899179)
  | 11 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon false 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_2.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_23_2.symm | inr hi => subst hi; exact hst_g6_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_0 : statsWU 281 94 46 = (541205, 88315444, 32935438, 17005752722) := groupStats_281_94_46
private theorem hst_g6_1_24_1 : statsWU 186 65 30 = (172422, 18732246, 7214010, 2394207996) := groupStats_186_65_30
private def ivs_g6_1_24 : List AQInterval := [⟨0, 298, 4, 3137898, 3608818, 91928254876, 89374694605, 0⟩, ⟨0, 309, 4, 3608819, 4129264, 1230775710, 116510151, 0⟩, ⟨1, 201, 2, 4129265, 4884241, 41899935499, 41536205659, 0⟩, ⟨0, 275, 2, 4884242, 6000000, 354554739299, 353886346640, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541205, 88315444, 32935438, 17005752722)
  | 1 => (172422, 18732246, 7214010, 2394207996)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon false 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_24_0.symm | inr hi => subst hi; exact hst_g6_1_24_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_0 : statsWU 280 94 46 = (538902, 87668301, 32791524, 16823905539) := groupStats_280_94_46
private theorem hst_g6_1_25_1 : statsWU 185 65 30 = (171306, 18524670, 7165960, 2355598860) := groupStats_185_65_30
private theorem hst_g6_1_25_10 : statsWU 155 52 24 = (94250, 8485400, 3155050, 902403150) := groupStats_155_52_24
private def ivs_g6_1_25 : List AQInterval := [⟨0, 303, 4, 3268969, 3822103, 61277838338, 59703353459, 0⟩, ⟨10, 176, 2, 3822104, 4277689, 4446991938, 4343976922, 0⟩, ⟨1, 203, 2, 4277690, 5112610, 25014872901, 24805558186, 0⟩, ⟨1, 215, 2, 5112611, 6000000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (538902, 87668301, 32791524, 16823905539)
  | 1 => (171306, 18524670, 7165960, 2355598860)
  | 10 => (94250, 8485400, 3155050, 902403150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon false 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_25_1.symm | inr hi => subst hi; exact hst_g6_1_25_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_0 : statsWU 279 94 46 = (536599, 87023461, 32647610, 16643350339) := groupStats_279_94_46
private theorem hst_g6_1_26_1 : statsWU 184 65 30 = (170190, 18318210, 7117910, 2317403760) := groupStats_184_65_30
private theorem hst_g6_1_26_11 : statsWU 258 82 42 = (384552, 57231363, 20441288, 10096763355) := groupStats_258_82_42
private def ivs_g6_1_26 : List AQInterval := [⟨0, 308, 4, 3400040, 4003407, 42247976453, 40814193921, 0⟩, ⟨11, 275, 3, 4003408, 4534330, 19342257950, 18644271710, 0⟩, ⟨1, 207, 2, 4534331, 5483922, 6530345287, 6349024887, 0⟩, ⟨1, 215, 2, 5483923, 6000000, 0, 0, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536599, 87023461, 32647610, 16643350339)
  | 1 => (170190, 18318210, 7117910, 2317403760)
  | 11 => (384552, 57231363, 20441288, 10096763355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon false 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_1_26_1.symm | inr hi => subst hi; exact hst_g6_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_0 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) := groupStats_278_94_46
private def ivs_g6_1_27 : List AQInterval := [⟨0, 311, 4, 3531111, 4151695, 0, 0, 0⟩, ⟨0, 292, 3, 4151696, 4698419, 143072438904, 141873284545, 0⟩, ⟨0, 305, 3, 4698420, 5586855, 21343203657, 20543194724, 0⟩, ⟨0, 313, 3, 5586856, 6000000, 0, 0, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534296, 86380924, 32503696, 16464082516)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon false 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_0 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) := groupStats_277_94_46
private def ivs_g6_1_28 : List AQInterval := [⟨0, 315, 4, 3662182, 4230417, 0, 0, 0⟩, ⟨0, 294, 3, 4230418, 4819553, 133551329532, 132207937153, 0⟩, ⟨0, 308, 3, 4819554, 5731422, 22524110206, 21594146538, 0⟩, ⟨0, 313, 3, 5731423, 6000000, 0, 0, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (531993, 85740690, 32359782, 16286097464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon false 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_0 : statsWU 276 94 46 = (529690, 85102759, 32215868, 16109390577) := groupStats_276_94_46
private def ivs_g6_1_29 : List AQInterval := [⟨0, 316, 4, 3793253, 4204778, 0, 0, 0⟩, ⟨0, 293, 3, 4204779, 4729867, 145078099605, 143792607500, 0⟩, ⟨0, 306, 3, 4729868, 5593957, 43849707013, 42870268550, 0⟩, ⟨0, 314, 3, 5593958, 6000000, 0, 0, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (529690, 85102759, 32215868, 16109390577)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon false 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_0 : statsWU 275 94 46 = (527387, 84467131, 32071954, 15933957249) := groupStats_275_94_46
private def ivs_g6_1_30 : List AQInterval := [⟨0, 314, 4, 3924324, 4149164, 0, 0, 0⟩, ⟨0, 290, 3, 4149165, 4470591, 165566168616, 163607537741, 0⟩, ⟨0, 300, 3, 4470592, 5198105, 95520428095, 93974776531, 0⟩, ⟨0, 314, 3, 5198106, 6000000, 0, 0, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527387, 84467131, 32071954, 15933957249)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon false 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_30_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_1 : statsWU 179 65 30 = (164610, 17302650, 6877660, 2132560680) := groupStats_179_65_30
private theorem hst_g6_1_31_11 : statsWU 253 82 42 = (375732, 54973443, 19960563, 9518718195) := groupStats_253_82_42
private def ivs_g6_1_31 : List AQInterval := [⟨11, 275, 3, 4055395, 4403382, 32789091954, 31124821083, 0⟩, ⟨1, 204, 2, 4403383, 5171608, 16796579441, 16592791812, 0⟩, ⟨1, 216, 2, 5171609, 6000000, 0, 0, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 1) || ((i == 11))
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164610, 17302650, 6877660, 2132560680)
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon false 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_1.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_31_1.symm | inr hi => subst hi; exact hst_g6_1_31_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_1 : statsWU 178 65 30 = (163494, 17102886, 6829610, 2096802924) := groupStats_178_65_30
private def ivs_g6_1_32 : List AQInterval := [⟨1, 200, 2, 4186466, 4662594, 46788260397, 46338757332, 0⟩, ⟨1, 209, 2, 4662595, 5549064, 10564439898, 10381128573, 0⟩, ⟨1, 216, 2, 5549065, 6000000, 0, 0, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163494, 17102886, 6829610, 2096802924)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon false 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_33_1 : statsWU 177 65 30 = (162378, 16904238, 6781560, 2061443580) := groupStats_177_65_30
private def ivs_g6_1_33 : List AQInterval := [⟨1, 204, 2, 4317537, 4997728, 42037563162, 41660711128, 0⟩, ⟨1, 214, 2, 4997729, 5906974, 0, 0, 0⟩, ⟨1, 216, 2, 5906975, 6000000, 0, 0, 0⟩]
private def mask_g6_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162378, 16904238, 6781560, 2061443580)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_33 : checkProfileCanon false 33 6 1 ivs_g6_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_33) (mask := mask_g6_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_33_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_34_2 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) := groupStats_266_87_42
private def ivs_g6_1_34 : List AQInterval := [⟨2, 293, 3, 4448608, 4823770, 68655132965, 67592902471, 0⟩, ⟨2, 302, 3, 4823771, 5431003, 0, 0, 0⟩, ⟨2, 314, 3, 5431004, 5943437, 0, 0, 0⟩, ⟨2, 316, 3, 5943438, 6000000, 0, 0, 0⟩]
private def mask_g6_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442083, 68085727, 24901085, 12398937727)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_34 : checkProfileCanon false 34 6 1 ivs_g6_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_34) (mask := mask_g6_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_35_2 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) := groupStats_265_87_42
private def ivs_g6_1_35 : List AQInterval := [⟨2, 297, 3, 4579679, 5071635, 49556196174, 48705061695, 0⟩, ⟨2, 308, 3, 5071636, 5684653, 6010573140, 5278184295, 0⟩, ⟨2, 317, 3, 5684654, 6000000, 0, 0, 0⟩]
private def mask_g6_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440105, 67559579, 24786748, 12258982359)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_35 : checkProfileCanon false 35 6 1 ivs_g6_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_35) (mask := mask_g6_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_36_2 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private def ivs_g6_1_36 : List AQInterval := [⟨2, 301, 3, 4710750, 5278691, 40123216126, 39077528024, 0⟩, ⟨2, 311, 3, 5278692, 5805351, 0, 0, 0⟩, ⟨2, 318, 3, 5805352, 6000000, 0, 0, 0⟩]
private def mask_g6_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g6_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438127, 67035409, 24672411, 12120077309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_36 : checkProfileCanon false 36 6 1 ivs_g6_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_36) (mask := mask_g6_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_2.symm)
    (by intro i hi; unfold mask_g6_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g6_1_37_1 : statsWU 173 65 30 = (157914, 16120806, 6589360, 1923945684) := groupStats_173_65_30
private def ivs_g6_1_37 : List AQInterval := [⟨1, 214, 2, 4841821, 5830204, 4839685420, 4656403944, 0⟩, ⟨1, 217, 2, 5830205, 6000000, 0, 0, 0⟩]
private def mask_g6_1_37 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157914, 16120806, 6589360, 1923945684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_37 : checkProfileCanon false 37 6 1 ivs_g6_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_37) (mask := mask_g6_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_37_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_38_1 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) := groupStats_172_65_30
private def ivs_g6_1_38 : List AQInterval := [⟨1, 216, 2, 4972892, 5953570, 0, 0, 0⟩, ⟨1, 217, 2, 5953571, 6000000, 0, 0, 0⟩]
private def mask_g6_1_38 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (156798, 15927738, 6541310, 1890544920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_38 : checkProfileCanon false 38 6 1 ivs_g6_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_38) (mask := mask_g6_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_38_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_39_1 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) := groupStats_171_65_30
private def ivs_g6_1_39 : List AQInterval := [⟨1, 218, 2, 5103963, 6000000, 0, 0, 0⟩]
private def mask_g6_1_39 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155682, 15735786, 6493260, 1857529176)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_39 : checkProfileCanon false 39 6 1 ivs_g6_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_39) (mask := mask_g6_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_39_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_40_1 : statsWU 170 65 30 = (154566, 15544950, 6445210, 1824896220) := groupStats_170_65_30
private def ivs_g6_1_40 : List AQInterval := [⟨1, 218, 2, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_1_40 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154566, 15544950, 6445210, 1824896220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_40 : checkProfileCanon false 40 6 1 ivs_g6_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_40) (mask := mask_g6_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_40_1.symm)
    (by decide +kernel)

private theorem hst_g6_1_41_1 : statsWU 169 65 30 = (153450, 15355230, 6397160, 1792643820) := groupStats_169_65_30
private def ivs_g6_1_41 : List AQInterval := [⟨1, 219, 2, 5366105, 6000000, 0, 0, 0⟩]
private def mask_g6_1_41 (i : Nat) : Bool := (i == 1)
private def pSt_g6_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (153450, 15355230, 6397160, 1792643820)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_41 : checkProfileCanon false 41 6 1 ivs_g6_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_41) (mask := mask_g6_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_1.symm)
    (by intro i hi; unfold mask_g6_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_41_1.symm)
    (by decide +kernel)

theorem groupLo_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, hpr_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, hpr_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, hpr_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, hpr_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, hpr_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, hpr_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, hpr_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, hpr_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, hpr_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, hpr_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, hpr_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, hpr_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, hpr_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, hpr_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, hpr_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, hpr_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, hpr_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, hpr_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, hpr_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, hpr_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, hpr_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, hpr_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, hpr_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, hpr_g6_1_28⟩
  | 29 => exact ⟨ivs_g6_1_29, hpr_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, hpr_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, hpr_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, hpr_g6_1_32⟩
  | 33 => exact ⟨ivs_g6_1_33, hpr_g6_1_33⟩
  | 34 => exact ⟨ivs_g6_1_34, hpr_g6_1_34⟩
  | 35 => exact ⟨ivs_g6_1_35, hpr_g6_1_35⟩
  | 36 => exact ⟨ivs_g6_1_36, hpr_g6_1_36⟩
  | 37 => exact ⟨ivs_g6_1_37, hpr_g6_1_37⟩
  | 38 => exact ⟨ivs_g6_1_38, hpr_g6_1_38⟩
  | 39 => exact ⟨ivs_g6_1_39, hpr_g6_1_39⟩
  | 40 => exact ⟨ivs_g6_1_40, hpr_g6_1_40⟩
  | 41 => exact ⟨ivs_g6_1_41, hpr_g6_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
