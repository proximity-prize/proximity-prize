import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup14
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

private abbrev pB_g2_1_0 := baseRank_98_46
private abbrev pT_g2_1_0 := tailRank_98_46
private theorem hpT_g2_1_0 : buildWUTables 98 46 = (pB_g2_1_0, pT_g2_1_0) := rank_eq_98_46
private abbrev pB_g2_1_1 := baseRank_69_30
private abbrev pT_g2_1_1 := tailRank_69_30
private theorem hpT_g2_1_1 : buildWUTables 69 30 = (pB_g2_1_1, pT_g2_1_1) := rank_eq_69_30
private abbrev pB_g2_1_2 := baseRank_91_42
private abbrev pT_g2_1_2 := tailRank_91_42
private theorem hpT_g2_1_2 : buildWUTables 91 42 = (pB_g2_1_2, pT_g2_1_2) := rank_eq_91_42
private def pTbl_g2_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g2_1_0, pT_g2_1_0)
  | 1 => (pB_g2_1_1, pT_g2_1_1)
  | 2 => (pB_g2_1_2, pT_g2_1_2)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_12_0 : statsWU 293 98 46 = (610295, 103839826, 38662482, 20847831642) := groupStats_293_98_46
private theorem hst_g2_1_12_1 : statsWU 198 69 30 = (203980, 23580460, 9016660, 3207570000) := groupStats_198_69_30
private def ivs_g2_1_12 : List AQInterval := [⟨0, 322, 11, 1575450, 1656869, 63374106313, 61344049592, 0⟩, ⟨0, 323, 11, 1656870, 1689200, 0, 0, 0⟩, ⟨1, 221, 7, 1689201, 1821292, 0, 0, 0⟩, ⟨1, 215, 6, 1821293, 1977090, 38411880020, 38041882372, 0⟩, ⟨1, 222, 6, 1977091, 2202490, 13947872375, 13577874727, 0⟩, ⟨1, 217, 5, 2202491, 2477050, 63791217459, 63472634487, 0⟩, ⟨1, 217, 5, 2477051, 2521286, 0, 0, 0⟩, ⟨1, 162, 1, 2521287, 6000000, 0, 0, 0⟩]
private def mask_g2_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g2_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (610295, 103839826, 38662482, 20847831642)
  | 1 => (203980, 23580460, 9016660, 3207570000)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_12 : checkProfileCanon false 12 2 1 ivs_g2_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_12) (mask := mask_g2_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_0.symm | inr hi => subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_12_0.symm | inr hi => subst hi; exact hst_g2_1_12_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_13_1 : statsWU 197 69 30 = (202740, 23334940, 8960240, 3158957040) := groupStats_197_69_30
private def ivs_g2_1_13 : List AQInterval := [⟨1, 224, 7, 1706521, 1865721, 14341278141, 13894120764, 0⟩, ⟨1, 224, 7, 1865722, 1877384, 0, 0, 0⟩, ⟨1, 218, 6, 1877385, 2050437, 44763857180, 44384004007, 0⟩, ⟨1, 218, 6, 2050438, 2082279, 3023103121, 2666666993, 0⟩, ⟨1, 225, 6, 2082280, 2284223, 0, 0, 0⟩, ⟨1, 219, 5, 2284224, 2526289, 68674404881, 68350222621, 0⟩, ⟨1, 219, 5, 2526290, 2596488, 0, 0, 0⟩, ⟨1, 168, 1, 2596489, 5593205, 335804644753, 335701350911, 0⟩, ⟨1, 167, 1, 5593206, 6000000, 0, 0, 0⟩]
private def mask_g2_1_13 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (202740, 23334940, 8960240, 3158957040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_13 : checkProfileCanon false 13 2 1 ivs_g2_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_13) (mask := mask_g2_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_13_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_14_0 : statsWU 291 98 46 = (605313, 102382591, 38338370, 20421589159) := groupStats_291_98_46
private theorem hst_g2_1_14_1 : statsWU 196 69 30 = (201500, 23090660, 8903820, 3110833880) := groupStats_196_69_30
private def ivs_g2_1_14 : List AQInterval := [⟨0, 331, 10, 1837592, 2016674, 0, 0, 0⟩, ⟨0, 332, 10, 2016675, 2033105, 0, 0, 0⟩, ⟨1, 224, 6, 2033106, 2238315, 16987857180, 16611449967, 0⟩, ⟨1, 224, 6, 2238316, 2249325, 0, 0, 0⟩, ⟨1, 218, 5, 2249326, 2492190, 64943211155, 64621982575, 0⟩, ⟨1, 218, 5, 2492191, 2547926, 0, 0, 0⟩, ⟨1, 227, 5, 2547927, 2869493, 0, 0, 0⟩, ⟨1, 188, 2, 2869494, 5999109, 0, 0, 0⟩, ⟨1, 189, 2, 5999110, 6000000, 0, 0, 0⟩]
private def mask_g2_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g2_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (605313, 102382591, 38338370, 20421589159)
  | 1 => (201500, 23090660, 8903820, 3110833880)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_14 : checkProfileCanon false 14 2 1 ivs_g2_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_14) (mask := mask_g2_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g2_1_0.symm | inr hi => subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g2_1_14_0.symm | inr hi => subst hi; exact hst_g2_1_14_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_15_1 : statsWU 195 69 30 = (200260, 22847620, 8847400, 3063198040) := groupStats_195_69_30
private def ivs_g2_1_15 : List AQInterval := [⟨1, 220, 6, 1968663, 2125206, 0, 0, 0⟩, ⟨1, 222, 6, 2125207, 2184092, 0, 0, 0⟩, ⟨1, 230, 6, 2184093, 2398711, 0, 0, 0⟩, ⟨1, 222, 5, 2398712, 2699181, 0, 0, 0⟩, ⟨1, 223, 5, 2699182, 2732728, 0, 0, 0⟩, ⟨1, 216, 4, 2732729, 3160269, 43538596916, 43293770986, 0⟩, ⟨1, 216, 4, 3160270, 3198295, 0, 0, 0⟩, ⟨1, 190, 2, 3198296, 6000000, 0, 0, 0⟩]
private def mask_g2_1_15 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (200260, 22847620, 8847400, 3063198040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_15 : checkProfileCanon false 15 2 1 ivs_g2_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_15) (mask := mask_g2_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_15_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_16_1 : statsWU 194 69 30 = (199020, 22605820, 8790980, 3016047040) := groupStats_194_69_30
private def ivs_g2_1_16 : List AQInterval := [⟨1, 228, 6, 2099734, 2337413, 0, 0, 0⟩, ⟨1, 229, 6, 2337414, 2362534, 0, 0, 0⟩, ⟨1, 222, 5, 2362535, 2654200, 37500017459, 37184696239, 0⟩, ⟨1, 214, 4, 2654201, 2945167, 100053766402, 99789814997, 0⟩, ⟨1, 213, 4, 2945168, 3013230, 33967412416, 33729927413, 0⟩, ⟨1, 206, 3, 3013231, 3589397, 152559522916, 152351193593, 0⟩, ⟨1, 205, 3, 3589398, 4030275, 0, 0, 0⟩, ⟨1, 191, 2, 4030276, 6000000, 0, 0, 0⟩]
private def mask_g2_1_16 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (199020, 22605820, 8790980, 3016047040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_16 : checkProfileCanon false 16 2 1 ivs_g2_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_16) (mask := mask_g2_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_16_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_17_1 : statsWU 193 69 30 = (197780, 22365260, 8734560, 2969378400) := groupStats_193_69_30
private def ivs_g2_1_17 : List AQInterval := [⟨1, 234, 6, 2230805, 2457651, 0, 0, 0⟩, ⟨1, 224, 5, 2457652, 2753460, 0, 0, 0⟩, ⟨1, 225, 5, 2753461, 2786175, 0, 0, 0⟩, ⟨1, 218, 4, 2786176, 3153227, 80213766402, 79952276397, 0⟩, ⟨1, 217, 4, 3153228, 3214609, 14127412416, 13892388813, 0⟩, ⟨1, 190, 2, 3214610, 4226881, 224546885711, 224394255091, 0⟩, ⟨1, 189, 2, 4226882, 5638591, 0, 0, 0⟩, ⟨1, 237, 3, 5638592, 6000000, 0, 0, 0⟩]
private def mask_g2_1_17 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (197780, 22365260, 8734560, 2969378400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_17 : checkProfileCanon false 17 2 1 ivs_g2_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_17) (mask := mask_g2_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_17_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_18_1 : statsWU 192 69 30 = (196540, 22125940, 8678140, 2923189640) := groupStats_192_69_30
private def ivs_g2_1_18 : List AQInterval := [⟨1, 223, 5, 2361876, 2667776, 37644011155, 37326169382, 0⟩, ⟨1, 223, 5, 2667777, 2712679, 0, 0, 0⟩, ⟨1, 214, 4, 2712680, 3004304, 67884186664, 67632270314, 0⟩, ⟨1, 214, 4, 3004305, 3044946, 36636207235, 36396334277, 0⟩, ⟨1, 224, 4, 3044947, 3534262, 0, 0, 0⟩, ⟨1, 168, 1, 3534263, 6000000, 0, 0, 0⟩]
private def mask_g2_1_18 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (196540, 22125940, 8678140, 2923189640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_18 : checkProfileCanon false 18 2 1 ivs_g2_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_18) (mask := mask_g2_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_18_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_19_1 : statsWU 191 69 30 = (195300, 21887860, 8621720, 2877478280) := groupStats_191_69_30
private def ivs_g2_1_19 : List AQInterval := [⟨1, 226, 5, 2492947, 2803868, 0, 0, 0⟩, ⟨1, 228, 5, 2803869, 2867286, 0, 0, 0⟩, ⟨1, 220, 4, 2867287, 3280059, 53791376489, 53537169052, 0⟩, ⟨1, 219, 4, 3280060, 3299018, 0, 0, 0⟩, ⟨1, 231, 4, 3299019, 3803384, 0, 0, 0⟩, ⟨1, 195, 2, 3803385, 6000000, 0, 0, 0⟩]
private def mask_g2_1_19 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (195300, 21887860, 8621720, 2877478280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_19 : checkProfileCanon false 19 2 1 ivs_g2_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_19) (mask := mask_g2_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_19_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_20_1 : statsWU 190 69 30 = (194060, 21651020, 8565300, 2832241840) := groupStats_190_69_30
private def ivs_g2_1_20 : List AQInterval := [⟨1, 233, 5, 2624018, 3006952, 0, 0, 0⟩, ⟨1, 222, 4, 3006953, 3435344, 0, 0, 0⟩, ⟨1, 224, 4, 3435345, 3522454, 0, 0, 0⟩, ⟨1, 214, 3, 3522455, 4208489, 50290749614, 50105707120, 0⟩, ⟨1, 214, 3, 4208490, 4305278, 0, 0, 0⟩, ⟨1, 197, 2, 4305279, 6000000, 0, 0, 0⟩]
private def mask_g2_1_20 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (194060, 21651020, 8565300, 2832241840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_20 : checkProfileCanon false 20 2 1 ivs_g2_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_20) (mask := mask_g2_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_20_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_21_1 : statsWU 189 69 30 = (192820, 21415420, 8508880, 2787477840) := groupStats_189_69_30
private def ivs_g2_1_21 : List AQInterval := [⟨1, 238, 5, 2755089, 3122855, 0, 0, 0⟩, ⟨1, 226, 4, 3122856, 3596580, 0, 0, 0⟩, ⟨1, 227, 4, 3596581, 3636133, 0, 0, 0⟩, ⟨1, 217, 3, 3636134, 4332149, 60044338080, 59853506532, 0⟩, ⟨1, 217, 3, 4332150, 4455594, 0, 0, 0⟩, ⟨1, 198, 2, 4455595, 6000000, 0, 0, 0⟩]
private def mask_g2_1_21 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (192820, 21415420, 8508880, 2787477840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_21 : checkProfileCanon false 21 2 1 ivs_g2_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_21) (mask := mask_g2_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_21_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_22_1 : statsWU 188 69 30 = (191580, 21181060, 8452460, 2743183800) := groupStats_188_69_30
private def ivs_g2_1_22 : List AQInterval := [⟨1, 221, 4, 2886160, 3294976, 53580171434, 53323983364, 0⟩, ⟨1, 221, 4, 3294977, 3373702, 0, 0, 0⟩, ⟨1, 232, 4, 3373703, 3821363, 0, 0, 0⟩, ⟨1, 220, 3, 3821364, 4581424, 18546749614, 18365645360, 0⟩, ⟨1, 221, 3, 4581425, 4668248, 0, 0, 0⟩, ⟨1, 199, 2, 4668249, 6000000, 0, 0, 0⟩]
private def mask_g2_1_22 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (191580, 21181060, 8452460, 2743183800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_22 : checkProfileCanon false 22 2 1 ivs_g2_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_22) (mask := mask_g2_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_22_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_23_1 : statsWU 187 69 30 = (190340, 20947940, 8396040, 2699357240) := groupStats_187_69_30
private def ivs_g2_1_23 : List AQInterval := [⟨1, 226, 4, 3017231, 3431266, 63823346535, 63556002765, 0⟩, ⟨1, 226, 4, 3431267, 3583718, 0, 0, 0⟩, ⟨1, 214, 3, 3583719, 4176664, 49644349614, 49459387314, 0⟩, ⟨1, 214, 3, 4176665, 4240783, 0, 0, 0⟩, ⟨1, 204, 2, 4240784, 5379208, 160047680691, 159901059063, 0⟩, ⟨1, 201, 2, 5379209, 6000000, 0, 0, 0⟩]
private def mask_g2_1_23 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (190340, 20947940, 8396040, 2699357240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_23 : checkProfileCanon false 23 2 1 ivs_g2_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_23) (mask := mask_g2_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_23_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_24_1 : statsWU 186 69 30 = (189100, 20716060, 8339620, 2655995680) := groupStats_186_69_30
private def ivs_g2_1_24 : List AQInterval := [⟨1, 228, 4, 3148302, 3654817, 0, 0, 0⟩, ⟨1, 230, 4, 3654818, 3731098, 0, 0, 0⟩, ⟨1, 218, 3, 3731099, 4421121, 36991545756, 36806621568, 0⟩, ⟨1, 218, 3, 4421122, 4482895, 0, 0, 0⟩, ⟨1, 171, 1, 4482896, 6000000, 218630255051, 218545586464, 0⟩]
private def mask_g2_1_24 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (189100, 20716060, 8339620, 2655995680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_24 : checkProfileCanon false 24 2 1 ivs_g2_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_24) (mask := mask_g2_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_24_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_25_1 : statsWU 185 69 30 = (187860, 20485420, 8283200, 2613096640) := groupStats_185_69_30
private def ivs_g2_1_25 : List AQInterval := [⟨1, 233, 4, 3279373, 3832916, 0, 0, 0⟩, ⟨1, 234, 4, 3832917, 3868594, 0, 0, 0⟩, ⟨1, 221, 3, 3868595, 4611708, 21119545756, 20936590688, 0⟩, ⟨1, 221, 3, 4611709, 4650848, 0, 0, 0⟩, ⟨1, 203, 2, 4650849, 6000000, 0, 0, 0⟩]
private def mask_g2_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (187860, 20485420, 8283200, 2613096640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_25 : checkProfileCanon false 25 2 1 ivs_g2_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_25) (mask := mask_g2_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_25_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_26_1 : statsWU 184 69 30 = (186620, 20256020, 8226780, 2570657640) := groupStats_184_69_30
private def ivs_g2_1_26 : List AQInterval := [⟨1, 238, 4, 3410444, 3985452, 0, 0, 0⟩, ⟨1, 224, 3, 3985453, 4734251, 30153134264, 29964496141, 0⟩, ⟨1, 224, 3, 4734252, 4805410, 0, 0, 0⟩, ⟨1, 204, 2, 4805411, 6000000, 0, 0, 0⟩]
private def mask_g2_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (186620, 20256020, 8226780, 2570657640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_26 : checkProfileCanon false 26 2 1 ivs_g2_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_26) (mask := mask_g2_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_26_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_27_1 : statsWU 183 69 30 = (185380, 20027860, 8170360, 2528676200) := groupStats_183_69_30
private def ivs_g2_1_27 : List AQInterval := [⟨1, 214, 3, 3541515, 3993889, 95081126681, 94881422977, 0⟩, ⟨1, 214, 3, 3993890, 4206612, 0, 0, 0⟩, ⟨1, 226, 3, 4206613, 4900376, 0, 0, 0⟩, ⟨1, 205, 2, 4900377, 6000000, 0, 0, 0⟩]
private def mask_g2_1_27 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (185380, 20027860, 8170360, 2528676200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_27 : checkProfileCanon false 27 2 1 ivs_g2_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_27) (mask := mask_g2_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_27_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_28_1 : statsWU 182 69 30 = (184140, 19800940, 8113940, 2487149840) := groupStats_182_69_30
private def ivs_g2_1_28 : List AQInterval := [⟨1, 218, 3, 3672586, 4243195, 81804322916, 81604771660, 0⟩, ⟨1, 218, 3, 4243196, 4455378, 0, 0, 0⟩, ⟨1, 232, 3, 4455379, 5181120, 0, 0, 0⟩, ⟨1, 206, 2, 5181121, 6000000, 0, 0, 0⟩]
private def mask_g2_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184140, 19800940, 8113940, 2487149840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_28 : checkProfileCanon false 28 2 1 ivs_g2_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_28) (mask := mask_g2_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_28_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_29_1 : statsWU 181 69 30 = (182900, 19575260, 8057520, 2446076080) := groupStats_181_69_30
private def ivs_g2_1_29 : List AQInterval := [⟨1, 221, 3, 3803657, 4525601, 43090734264, 42900491070, 0⟩, ⟨1, 221, 3, 4525602, 4624422, 0, 0, 0⟩, ⟨1, 204, 2, 4624423, 5540612, 84191701030, 84062564870, 0⟩, ⟨1, 204, 2, 5540613, 5784463, 0, 0, 0⟩, ⟨1, 206, 2, 5784464, 6000000, 0, 0, 0⟩]
private def mask_g2_1_29 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (182900, 19575260, 8057520, 2446076080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_29 : checkProfileCanon false 29 2 1 ivs_g2_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_29) (mask := mask_g2_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_29_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_30_1 : statsWU 180 69 30 = (181660, 19350820, 8001100, 2405452440) := groupStats_180_69_30
private def ivs_g2_1_30 : List AQInterval := [⟨1, 224, 3, 3934728, 4714284, 27218734264, 27030460190, 0⟩, ⟨1, 225, 3, 4714285, 4831409, 0, 0, 0⟩, ⟨1, 209, 2, 4831410, 5931906, 82598093327, 82466096782, 0⟩, ⟨1, 207, 2, 5931907, 6000000, 0, 0, 0⟩]
private def mask_g2_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_g2_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (181660, 19350820, 8001100, 2405452440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_30 : checkProfileCanon false 30 2 1 ivs_g2_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_30) (mask := mask_g2_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_1.symm)
    (by intro i hi; unfold mask_g2_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_30_1.symm)
    (by decide +kernel)

private theorem hst_g2_1_31_2 : statsWU 269 91 42 = (482675, 75511225, 28345772, 13927533375) := groupStats_269_91_42
private def ivs_g2_1_31 : List AQInterval := [⟨2, 335, 5, 4065799, 4406492, 0, 0, 0⟩, ⟨2, 336, 5, 4406493, 4439116, 0, 0, 0⟩, ⟨2, 318, 4, 4439117, 4778002, 175390438856, 174748905118, 0⟩, ⟨2, 318, 4, 4778003, 4905710, 0, 0, 0⟩, ⟨2, 330, 4, 4905711, 5460452, 0, 0, 0⟩, ⟨2, 345, 4, 5460453, 6000000, 0, 0, 0⟩]
private def mask_g2_1_31 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (482675, 75511225, 28345772, 13927533375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_31 : checkProfileCanon false 31 2 1 ivs_g2_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_31) (mask := mask_g2_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_31_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_32_2 : statsWU 268 91 42 = (480525, 74932875, 28216041, 13771957225) := groupStats_268_91_42
private def ivs_g2_1_32 : List AQInterval := [⟨2, 340, 5, 4196870, 4542198, 0, 0, 0⟩, ⟨2, 341, 5, 4542199, 4567869, 0, 0, 0⟩, ⟨2, 322, 4, 4567870, 4980846, 140990438856, 140353172868, 0⟩, ⟨2, 321, 4, 4980847, 5047927, 0, 0, 0⟩, ⟨2, 335, 4, 5047928, 5649418, 0, 0, 0⟩, ⟨2, 345, 4, 5649419, 5999378, 0, 0, 0⟩, ⟨2, 346, 4, 5999379, 6000000, 0, 0, 0⟩]
private def mask_g2_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (480525, 74932875, 28216041, 13771957225)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_32 : checkProfileCanon false 32 2 1 ivs_g2_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_32) (mask := mask_g2_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_33_2 : statsWU 267 91 42 = (478375, 74356675, 28086310, 13617535625) := groupStats_267_91_42
private def ivs_g2_1_33 : List AQInterval := [⟨2, 344, 5, 4327941, 4622651, 0, 0, 0⟩, ⟨2, 321, 4, 4622652, 5034143, 24520118998, 23929118993, 0⟩, ⟨2, 324, 4, 5034144, 5182610, 0, 0, 0⟩, ⟨2, 337, 4, 5182611, 5718285, 0, 0, 0⟩, ⟨2, 346, 4, 5718286, 6000000, 0, 0, 0⟩]
private def mask_g2_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478375, 74356675, 28086310, 13617535625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_33 : checkProfileCanon false 33 2 1 ivs_g2_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_33) (mask := mask_g2_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_34_2 : statsWU 266 91 42 = (476225, 73782625, 27956579, 13464264275) := groupStats_266_91_42
private def ivs_g2_1_34 : List AQInterval := [⟨2, 317, 4, 4459012, 4698036, 167153647701, 166516647306, 0⟩, ⟨2, 317, 4, 4698037, 4806199, 58379318998, 57784118336, 0⟩, ⟨2, 327, 4, 4806200, 5311573, 0, 0, 0⟩, ⟨2, 328, 4, 5311574, 5352716, 0, 0, 0⟩, ⟨2, 306, 3, 5352717, 5929483, 149845285889, 149384393503, 0⟩, ⟨2, 307, 3, 5929484, 6000000, 65003719514, 64566701914, 0⟩]
private def mask_g2_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476225, 73782625, 27956579, 13464264275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_34 : checkProfileCanon false 34 2 1 ivs_g2_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_34) (mask := mask_g2_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_35_2 : statsWU 265 91 42 = (474075, 73210725, 27826848, 13312138875) := groupStats_265_91_42
private def ivs_g2_1_35 : List AQInterval := [⟨2, 322, 4, 4590083, 4945048, 137614438856, 136977591703, 0⟩, ⟨2, 322, 4, 4945049, 5060957, 0, 0, 0⟩, ⟨2, 335, 4, 5060958, 5622979, 0, 0, 0⟩, ⟨2, 346, 4, 5622980, 6000000, 0, 0, 0⟩]
private def mask_g2_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474075, 73210725, 27826848, 13312138875)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_35 : checkProfileCanon false 35 2 1 ivs_g2_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_35) (mask := mask_g2_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_36_2 : statsWU 264 91 42 = (471925, 72640975, 27697117, 13161155125) := groupStats_264_91_42
private def ivs_g2_1_36 : List AQInterval := [⟨2, 327, 4, 4721154, 5177115, 108017630030, 107380950808, 0⟩, ⟨2, 326, 4, 5177116, 5244791, 0, 0, 0⟩, ⟨2, 340, 4, 5244792, 5794722, 0, 0, 0⟩, ⟨2, 347, 4, 5794723, 6000000, 0, 0, 0⟩]
private def mask_g2_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (471925, 72640975, 27697117, 13161155125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_36 : checkProfileCanon false 36 2 1 ivs_g2_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_36) (mask := mask_g2_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_37_2 : statsWU 263 91 42 = (469775, 72073375, 27567386, 13011308725) := groupStats_263_91_42
private def ivs_g2_1_37 : List AQInterval := [⟨2, 331, 4, 4852225, 5364514, 73617630030, 72985218558, 0⟩, ⟨2, 331, 4, 5364515, 5445406, 0, 0, 0⟩, ⟨2, 309, 3, 5445407, 5974263, 211029245748, 210544826745, 0⟩, ⟨2, 308, 3, 5974264, 6000000, 70952512783, 70512084953, 0⟩]
private def mask_g2_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (469775, 72073375, 27567386, 13011308725)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_37 : checkProfileCanon false 37 2 1 ivs_g2_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_37) (mask := mask_g2_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_38_2 : statsWU 262 91 42 = (467625, 71507925, 27437655, 12862595375) := groupStats_262_91_42
private def ivs_g2_1_38 : List AQInterval := [⟨2, 333, 4, 4983296, 5514532, 0, 0, 0⟩, ⟨2, 335, 4, 5514533, 5592887, 0, 0, 0⟩, ⟨2, 308, 3, 5592888, 6000000, 116056492606, 115602458792, 0⟩]
private def mask_g2_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467625, 71507925, 27437655, 12862595375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_38 : checkProfileCanon false 38 2 1 ivs_g2_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_38) (mask := mask_g2_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_39_2 : statsWU 261 91 42 = (465475, 70944625, 27307924, 12715010775) := groupStats_261_91_42
private def ivs_g2_1_39 : List AQInterval := [⟨2, 338, 4, 5114367, 5696095, 0, 0, 0⟩, ⟨2, 339, 4, 5696096, 5729958, 0, 0, 0⟩, ⟨2, 308, 3, 5729959, 6000000, 115883692606, 115429680230, 0⟩]
private def mask_g2_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465475, 70944625, 27307924, 12715010775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_39 : checkProfileCanon false 39 2 1 ivs_g2_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_39) (mask := mask_g2_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_40_2 : statsWU 260 91 42 = (463325, 70383475, 27178193, 12568550625) := groupStats_260_91_42
private def ivs_g2_1_40 : List AQInterval := [⟨2, 342, 4, 5245438, 5815435, 0, 0, 0⟩, ⟨2, 343, 4, 5815436, 5846656, 0, 0, 0⟩, ⟨2, 308, 3, 5846657, 6000000, 115669292606, 115215306829, 0⟩]
private def mask_g2_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463325, 70383475, 27178193, 12568550625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_40 : checkProfileCanon false 40 2 1 ivs_g2_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_40) (mask := mask_g2_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g2_1_41_2 : statsWU 259 91 42 = (461175, 69824475, 27048462, 12423210625) := groupStats_259_91_42
private def ivs_g2_1_41 : List AQInterval := [⟨2, 346, 4, 5376509, 5920010, 0, 0, 0⟩, ⟨2, 308, 3, 5920011, 6000000, 70680512783, 70240118698, 0⟩]
private def mask_g2_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g2_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461175, 69824475, 27048462, 12423210625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_41 : checkProfileCanon false 41 2 1 ivs_g2_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1) (ySt := yStLit) (pSt := pSt_g2_1_41) (mask := mask_g2_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_2.symm)
    (by intro i hi; unfold mask_g2_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_41_2.symm)
    (by decide +kernel)

theorem groupLo_2_1_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 41) (hok : 12 ≤ d) :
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
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g2_1_12, hpr_g2_1_12⟩
  | 13 => exact ⟨ivs_g2_1_13, hpr_g2_1_13⟩
  | 14 => exact ⟨ivs_g2_1_14, hpr_g2_1_14⟩
  | 15 => exact ⟨ivs_g2_1_15, hpr_g2_1_15⟩
  | 16 => exact ⟨ivs_g2_1_16, hpr_g2_1_16⟩
  | 17 => exact ⟨ivs_g2_1_17, hpr_g2_1_17⟩
  | 18 => exact ⟨ivs_g2_1_18, hpr_g2_1_18⟩
  | 19 => exact ⟨ivs_g2_1_19, hpr_g2_1_19⟩
  | 20 => exact ⟨ivs_g2_1_20, hpr_g2_1_20⟩
  | 21 => exact ⟨ivs_g2_1_21, hpr_g2_1_21⟩
  | 22 => exact ⟨ivs_g2_1_22, hpr_g2_1_22⟩
  | 23 => exact ⟨ivs_g2_1_23, hpr_g2_1_23⟩
  | 24 => exact ⟨ivs_g2_1_24, hpr_g2_1_24⟩
  | 25 => exact ⟨ivs_g2_1_25, hpr_g2_1_25⟩
  | 26 => exact ⟨ivs_g2_1_26, hpr_g2_1_26⟩
  | 27 => exact ⟨ivs_g2_1_27, hpr_g2_1_27⟩
  | 28 => exact ⟨ivs_g2_1_28, hpr_g2_1_28⟩
  | 29 => exact ⟨ivs_g2_1_29, hpr_g2_1_29⟩
  | 30 => exact ⟨ivs_g2_1_30, hpr_g2_1_30⟩
  | 31 => exact ⟨ivs_g2_1_31, hpr_g2_1_31⟩
  | 32 => exact ⟨ivs_g2_1_32, hpr_g2_1_32⟩
  | 33 => exact ⟨ivs_g2_1_33, hpr_g2_1_33⟩
  | 34 => exact ⟨ivs_g2_1_34, hpr_g2_1_34⟩
  | 35 => exact ⟨ivs_g2_1_35, hpr_g2_1_35⟩
  | 36 => exact ⟨ivs_g2_1_36, hpr_g2_1_36⟩
  | 37 => exact ⟨ivs_g2_1_37, hpr_g2_1_37⟩
  | 38 => exact ⟨ivs_g2_1_38, hpr_g2_1_38⟩
  | 39 => exact ⟨ivs_g2_1_39, hpr_g2_1_39⟩
  | 40 => exact ⟨ivs_g2_1_40, hpr_g2_1_40⟩
  | 41 => exact ⟨ivs_g2_1_41, hpr_g2_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
