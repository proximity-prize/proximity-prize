import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g2_1_b_2 := baseRank_69_30
private abbrev pT_g2_1_b_2 := tailRank_69_30
private theorem hpT_g2_1_b_2 : buildWUTables 69 30 = (pB_g2_1_b_2, pT_g2_1_b_2) := rank_eq_69_30
private abbrev pB_g2_1_b_8 := baseRank_86_42
private abbrev pT_g2_1_b_8 := tailRank_86_42
private theorem hpT_g2_1_b_8 : buildWUTables 86 42 = (pB_g2_1_b_8, pT_g2_1_b_8) := rank_eq_86_42
private abbrev pB_g2_1_b_10 := baseRank_106_48
private abbrev pT_g2_1_b_10 := tailRank_106_48
private theorem hpT_g2_1_b_10 : buildWUTables 106 48 = (pB_g2_1_b_10, pT_g2_1_b_10) := rank_eq_106_48
private abbrev pB_g2_1_b_15 := baseRank_111_48
private abbrev pT_g2_1_b_15 := tailRank_111_48
private theorem hpT_g2_1_b_15 : buildWUTables 111 48 = (pB_g2_1_b_15, pT_g2_1_b_15) := rank_eq_111_48
private def pTbl_g2_1_b (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (pB_g2_1_b_2, pT_g2_1_b_2)
  | 8 => (pB_g2_1_b_8, pT_g2_1_b_8)
  | 10 => (pB_g2_1_b_10, pT_g2_1_b_10)
  | 15 => (pB_g2_1_b_15, pT_g2_1_b_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_b_8_2 : statsWU 202 69 30 = (208940, 24574940, 9242340, 3406969440) := groupStats_202_69_30
private theorem hst_g2_1_b_8_10 : statsWU 291 106 48 = (690949, 118134933, 47102083, 23655581481) := groupStats_291_106_48
private theorem hst_g2_1_b_8_15 : statsWU 276 111 48 = (694624, 114285248, 49183848, 21830020576) := groupStats_276_111_48
private def ivs_g2_1_b_8 : List AQInterval := [⟨10, 308, 14, 1051166, 1224823, 103975179716, 99395465488, 0⟩, ⟨15, 295, 12, 1224824, 1443729, 2495895052, 0, 0⟩, ⟨15, 293, 10, 1443730, 1723936, 162346822785, 159513885816, 0⟩, ⟨2, 148, 0, 1723937, 3930000, 516749844740, 516728508562, 0⟩]
private def mask_g2_1_b_8 (i : Nat) : Bool := (i == 2) || ((i == 10) || ((i == 15)))
private def pSt_g2_1_b_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208940, 24574940, 9242340, 3406969440)
  | 10 => (690949, 118134933, 47102083, 23655581481)
  | 15 => (694624, 114285248, 49183848, 21830020576)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_8 : checkProfileCanon false 8 2 1 ivs_g2_1_b_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_8) (mask := mask_g2_1_b_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_b_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g2_1_b_10.symm | inr hi => subst hi; exact hpT_g2_1_b_15.symm)
    (by intro i hi; unfold mask_g2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_b_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g2_1_b_8_10.symm | inr hi => subst hi; exact hst_g2_1_b_8_15.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_9_8 : statsWU 275 86 42 = (450855, 71373765, 25144508, 13411197975) := groupStats_275_86_42
private def ivs_g2_1_b_9 : List AQInterval := [⟨8, 287, 12, 1182237, 1283814, 8445298660, 6043667895, 0⟩, ⟨8, 286, 11, 1283815, 1435806, 3571677676, 1458554436, 0⟩, ⟨8, 287, 10, 1435807, 1625510, 8588695157, 6678268181, 0⟩, ⟨8, 289, 9, 1625511, 1872262, 23055541215, 21311761550, 0⟩, ⟨8, 210, 1, 1872263, 3930000, 502176407861, 501889231144, 0⟩]
private def mask_g2_1_b_9 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (450855, 71373765, 25144508, 13411197975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_9 : checkProfileCanon false 9 2 1 ivs_g2_1_b_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_9) (mask := mask_g2_1_b_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_9_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_10_8 : statsWU 274 86 42 = (448920, 70841640, 25033912, 13264863600) := groupStats_274_86_42
private def ivs_g2_1_b_10 : List AQInterval := [⟨8, 287, 11, 1313308, 1429458, 5486080658, 3514619649, 0⟩, ⟨8, 285, 10, 1429459, 1571878, 7803213388, 6113081936, 0⟩, ⟨8, 296, 10, 1571879, 1759487, 18303694001, 16170361667, 0⟩, ⟨8, 285, 8, 1759488, 2025747, 57348826372, 53432633324, 0⟩, ⟨8, 224, 2, 2025748, 3930000, 416392695534, 415912850735, 0⟩]
private def mask_g2_1_b_10 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (448920, 70841640, 25033912, 13264863600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_10 : checkProfileCanon false 10 2 1 ivs_g2_1_b_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_10) (mask := mask_g2_1_b_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_10_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_11_2 : statsWU 199 69 30 = (205220, 23827220, 9073080, 3256675240) := groupStats_199_69_30
private def ivs_g2_1_b_11 : List AQInterval := [⟨2, 222, 8, 1444379, 1629475, 0, 0, 0⟩, ⟨2, 219, 7, 1629476, 1865938, 0, 0, 0⟩, ⟨2, 218, 6, 1865939, 2184253, 33232041578, 32391433578, 0⟩, ⟨2, 176, 2, 2184254, 3653958, 308037566720, 307826837103, 0⟩, ⟨2, 123, 0, 3653959, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_11 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_b_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205220, 23827220, 9073080, 3256675240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_11 : checkProfileCanon false 11 2 1 ivs_g2_1_b_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_11) (mask := mask_g2_1_b_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_2.symm)
    (by intro i hi; unfold mask_g2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_11_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_12_8 : statsWU 272 86 42 = (445050, 69783195, 24812720, 12975377925) := groupStats_272_86_42
private def ivs_g2_1_b_12 : List AQInterval := [⟨8, 294, 10, 1575450, 1675287, 21255279438, 19139637504, 0⟩, ⟨8, 290, 9, 1675288, 1841860, 29103604223, 27344428559, 0⟩, ⟨8, 301, 9, 1841861, 2078699, 0, 0, 0⟩, ⟨8, 287, 7, 2078700, 2391882, 49432465271, 47818738005, 0⟩, ⟨8, 200, 0, 2391883, 3930000, 547865527874, 547746234065, 0⟩]
private def mask_g2_1_b_12 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (445050, 69783195, 24812720, 12975377925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_12 : checkProfileCanon false 12 2 1 ivs_g2_1_b_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_12) (mask := mask_g2_1_b_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_12_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_13_8 : statsWU 271 86 42 = (443115, 69256875, 24702124, 12832218885) := groupStats_271_86_42
private def ivs_g2_1_b_13 : List AQInterval := [⟨8, 291, 9, 1706521, 1834939, 35123788166, 33340453185, 0⟩, ⟨8, 301, 9, 1834940, 2062392, 227608195, 0, 0⟩, ⟨8, 301, 8, 2062393, 2347485, 35208877482, 33569806593, 0⟩, ⟨8, 301, 7, 2347486, 2742197, 40059335075, 38661798819, 0⟩, ⟨8, 189, 0, 2742198, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_13 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (443115, 69256875, 24702124, 12832218885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_13 : checkProfileCanon false 13 2 1 ivs_g2_1_b_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_13) (mask := mask_g2_1_b_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_13_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_14_8 : statsWU 270 86 42 = (441180, 68732490, 24591528, 12690110550) := groupStats_270_86_42
private def ivs_g2_1_b_14 : List AQInterval := [⟨8, 301, 9, 1837592, 2041247, 0, 0, 0⟩, ⟨8, 299, 8, 2041248, 2296626, 24620448350, 23016019387, 0⟩, ⟨8, 297, 7, 2296627, 2642212, 19958934345, 18602302261, 0⟩, ⟨8, 247, 3, 2642213, 3623076, 300666689854, 299235882051, 0⟩, ⟨8, 174, 0, 3623077, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_14 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (441180, 68732490, 24591528, 12690110550)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_14 : checkProfileCanon false 14 2 1 ivs_g2_1_b_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_14) (mask := mask_g2_1_b_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_14_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_15_8 : statsWU 269 86 42 = (439245, 68210040, 24480932, 12549049050) := groupStats_269_86_42
private def ivs_g2_1_b_15 : List AQInterval := [⟨8, 291, 8, 1968663, 2092312, 14446772347, 13069320370, 0⟩, ⟨8, 302, 8, 2092313, 2330374, 36125614745, 34433281432, 0⟩, ⟨8, 299, 7, 2330375, 2670962, 32698030215, 31319968382, 0⟩, ⟨8, 280, 5, 2670963, 3147330, 136850651448, 135586406122, 0⟩, ⟨8, 186, 0, 3147331, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_15 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (439245, 68210040, 24480932, 12549049050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_15 : checkProfileCanon false 15 2 1 ivs_g2_1_b_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_15) (mask := mask_g2_1_b_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_15_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_16_8 : statsWU 268 86 42 = (437310, 67689525, 24370336, 12409030515) := groupStats_268_86_42
private def ivs_g2_1_b_16 : List AQInterval := [⟨8, 302, 8, 2099734, 2310358, 30999797416, 29288377203, 0⟩, ⟨8, 297, 7, 2310359, 2606931, 28478421214, 27120305378, 0⟩, ⟨8, 294, 6, 2606932, 3020981, 46002028861, 44607718778, 0⟩, ⟨8, 231, 2, 3020982, 3930000, 360312087243, 359228374448, 0⟩]
private def mask_g2_1_b_16 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (437310, 67689525, 24370336, 12409030515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_16 : checkProfileCanon false 16 2 1 ivs_g2_1_b_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_16) (mask := mask_g2_1_b_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_16_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_17_8 : statsWU 267 86 42 = (435375, 67170945, 24259740, 12270051075) := groupStats_267_86_42
private def ivs_g2_1_b_17 : List AQInterval := [⟨8, 310, 8, 2230805, 2486413, 0, 0, 0⟩, ⟨8, 306, 7, 2486414, 2823897, 15588508888, 10397068758, 0⟩, ⟨8, 303, 6, 2823898, 3292488, 19448365975, 18269765473, 0⟩, ⟨8, 195, 0, 3292489, 3930000, 498590816388, 498582026525, 0⟩]
private def mask_g2_1_b_17 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (435375, 67170945, 24259740, 12270051075)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_17 : checkProfileCanon false 17 2 1 ivs_g2_1_b_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_17) (mask := mask_g2_1_b_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_17_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_18_8 : statsWU 266 86 42 = (433440, 66654300, 24149144, 12132106860) := groupStats_266_86_42
private def ivs_g2_1_b_18 : List AQInterval := [⟨8, 299, 7, 2361876, 2615606, 32590140635, 31208666326, 0⟩, ⟨8, 293, 6, 2615607, 2951608, 50507345240, 47547317744, 0⟩, ⟨8, 308, 6, 2951609, 3439895, 0, 0, 0⟩, ⟨8, 196, 0, 3439896, 3930000, 503872956639, 503824449811, 0⟩]
private def mask_g2_1_b_18 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (433440, 66654300, 24149144, 12132106860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_18 : checkProfileCanon false 18 2 1 ivs_g2_1_b_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_18) (mask := mask_g2_1_b_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_18_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_19_8 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) := groupStats_265_86_42
private def ivs_g2_1_b_19 : List AQInterval := [⟨8, 306, 7, 2492947, 2801864, 2928366005, 1557594778, 0⟩, ⟨8, 301, 6, 2801865, 3204490, 19945754397, 18782408963, 0⟩, ⟨8, 297, 5, 3204491, 3786852, 49989787390, 48729540259, 0⟩, ⟨8, 189, 0, 3786853, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_19 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (431505, 66139590, 24038548, 11995194000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_19 : checkProfileCanon false 19 2 1 ivs_g2_1_b_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_19) (mask := mask_g2_1_b_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_19_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_20_8 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) := groupStats_264_86_42
private def ivs_g2_1_b_20 : List AQInterval := [⟨8, 313, 7, 2624018, 2930595, 7314213378, 5825306314, 0⟩, ⟨8, 307, 6, 2930596, 3358159, 21246566500, 20017476956, 0⟩, ⟨8, 279, 4, 3358160, 3930000, 136312835914, 135154678689, 0⟩]
private def mask_g2_1_b_20 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (429570, 65626815, 23927952, 11859308625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_20 : checkProfileCanon false 20 2 1 ivs_g2_1_b_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_20) (mask := mask_g2_1_b_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_20_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_21_8 : statsWU 263 86 42 = (427635, 65115975, 23817356, 11724446865) := groupStats_263_86_42
private def ivs_g2_1_b_21 : List AQInterval := [⟨8, 299, 6, 2755089, 3060243, 60559984709, 58775090368, 0⟩, ⟨8, 312, 6, 3060244, 3502390, 805732064, 0, 0⟩, ⟨8, 279, 4, 3502391, 3930000, 66322102833, 65498033534, 0⟩]
private def mask_g2_1_b_21 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (427635, 65115975, 23817356, 11724446865)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_21 : checkProfileCanon false 21 2 1 ivs_g2_1_b_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_21) (mask := mask_g2_1_b_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_21_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_22_8 : statsWU 262 86 42 = (425700, 64607070, 23706760, 11590604850) := groupStats_262_86_42
private def ivs_g2_1_b_22 : List AQInterval := [⟨8, 305, 6, 2886160, 3256447, 28867920948, 27666040233, 0⟩, ⟨8, 298, 5, 3256448, 3760711, 59864172763, 58397483387, 0⟩, ⟨8, 262, 3, 3760712, 3930000, 195363565069, 194453738451, 0⟩]
private def mask_g2_1_b_22 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (425700, 64607070, 23706760, 11590604850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_22 : checkProfileCanon false 22 2 1 ivs_g2_1_b_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_22) (mask := mask_g2_1_b_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_22_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_23_8 : statsWU 261 86 42 = (423765, 64100100, 23596164, 11457778710) := groupStats_261_86_42
private def ivs_g2_1_b_23 : List AQInterval := [⟨8, 311, 6, 3017231, 3435278, 5970282762, 4780883671, 0⟩, ⟨8, 302, 5, 3435279, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_23 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (423765, 64100100, 23596164, 11457778710)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_23 : checkProfileCanon false 23 2 1 ivs_g2_1_b_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_23) (mask := mask_g2_1_b_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_23_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_24_8 : statsWU 260 86 42 = (421830, 63595065, 23485568, 11325964575) := groupStats_260_86_42
private def ivs_g2_1_b_24 : List AQInterval := [⟨8, 317, 6, 3148302, 3563987, 6373786528, 5102086978, 0⟩, ⟨8, 280, 4, 3563988, 3930000, 86882572808, 85536818570, 0⟩]
private def mask_g2_1_b_24 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (421830, 63595065, 23485568, 11325964575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_24 : checkProfileCanon false 24 2 1 ivs_g2_1_b_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_24) (mask := mask_g2_1_b_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_24_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_25_8 : statsWU 259 86 42 = (419895, 63091965, 23374972, 11195158575) := groupStats_259_86_42
private def ivs_g2_1_b_25 : List AQInterval := [⟨8, 322, 6, 3279373, 3664417, 0, 0, 0⟩, ⟨8, 281, 4, 3664418, 3930000, 60600590234, 59591702691, 0⟩]
private def mask_g2_1_b_25 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (419895, 63091965, 23374972, 11195158575)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_25 : checkProfileCanon false 25 2 1 ivs_g2_1_b_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_25) (mask := mask_g2_1_b_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_25_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_26_8 : statsWU 258 86 42 = (417960, 62590800, 23264376, 11065356840) := groupStats_258_86_42
private def ivs_g2_1_b_26 : List AQInterval := [⟨8, 303, 5, 3410444, 3875863, 47264935925, 45952588527, 0⟩, ⟨8, 281, 4, 3875864, 3930000, 70947778659, 64783462363, 0⟩]
private def mask_g2_1_b_26 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (417960, 62590800, 23264376, 11065356840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_26 : checkProfileCanon false 26 2 1 ivs_g2_1_b_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_26) (mask := mask_g2_1_b_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_26_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_27_8 : statsWU 257 86 42 = (416025, 62091570, 23153780, 10936555500) := groupStats_257_86_42
private def ivs_g2_1_b_27 : List AQInterval := [⟨8, 304, 5, 3541515, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_27 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (416025, 62091570, 23153780, 10936555500)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_27 : checkProfileCanon false 27 2 1 ivs_g2_1_b_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_27) (mask := mask_g2_1_b_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_27_8.symm)
    (by decide +kernel)

private theorem hst_g2_1_b_28_8 : statsWU 256 86 42 = (414090, 61594275, 23043184, 10808750685) := groupStats_256_86_42
private def ivs_g2_1_b_28 : List AQInterval := [⟨8, 305, 5, 3672586, 3930000, 0, 0, 0⟩]
private def mask_g2_1_b_28 (i : Nat) : Bool := (i == 8)
private def pSt_g2_1_b_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (414090, 61594275, 23043184, 10808750685)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_b_28 : checkProfileCanon false 28 2 1 ivs_g2_1_b_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_b) (ySt := yStLit) (pSt := pSt_g2_1_b_28) (mask := mask_g2_1_b_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_b_8.symm)
    (by intro i hi; unfold mask_g2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_b_28_8.symm)
    (by decide +kernel)

theorem groupLo_2_1_b_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g2_1_b_8, hpr_g2_1_b_8⟩
  | 9 => exact ⟨ivs_g2_1_b_9, hpr_g2_1_b_9⟩
  | 10 => exact ⟨ivs_g2_1_b_10, hpr_g2_1_b_10⟩
  | 11 => exact ⟨ivs_g2_1_b_11, hpr_g2_1_b_11⟩
  | 12 => exact ⟨ivs_g2_1_b_12, hpr_g2_1_b_12⟩
  | 13 => exact ⟨ivs_g2_1_b_13, hpr_g2_1_b_13⟩
  | 14 => exact ⟨ivs_g2_1_b_14, hpr_g2_1_b_14⟩
  | 15 => exact ⟨ivs_g2_1_b_15, hpr_g2_1_b_15⟩
  | 16 => exact ⟨ivs_g2_1_b_16, hpr_g2_1_b_16⟩
  | 17 => exact ⟨ivs_g2_1_b_17, hpr_g2_1_b_17⟩
  | 18 => exact ⟨ivs_g2_1_b_18, hpr_g2_1_b_18⟩
  | 19 => exact ⟨ivs_g2_1_b_19, hpr_g2_1_b_19⟩
  | 20 => exact ⟨ivs_g2_1_b_20, hpr_g2_1_b_20⟩
  | 21 => exact ⟨ivs_g2_1_b_21, hpr_g2_1_b_21⟩
  | 22 => exact ⟨ivs_g2_1_b_22, hpr_g2_1_b_22⟩
  | 23 => exact ⟨ivs_g2_1_b_23, hpr_g2_1_b_23⟩
  | 24 => exact ⟨ivs_g2_1_b_24, hpr_g2_1_b_24⟩
  | 25 => exact ⟨ivs_g2_1_b_25, hpr_g2_1_b_25⟩
  | 26 => exact ⟨ivs_g2_1_b_26, hpr_g2_1_b_26⟩
  | 27 => exact ⟨ivs_g2_1_b_27, hpr_g2_1_b_27⟩
  | 28 => exact ⟨ivs_g2_1_b_28, hpr_g2_1_b_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
