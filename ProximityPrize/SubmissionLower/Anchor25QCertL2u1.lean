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
private def ivs_g2_1_12 : List AQInterval := [⟨0, 323, 11, 1575450, 1670643, 64397969849, 61238955915, 0⟩, ⟨1, 221, 7, 1670644, 1821622, 6972430370, 6340907760, 0⟩, ⟨1, 215, 6, 1821623, 1980137, 29334173351, 28798685417, 0⟩, ⟨1, 222, 6, 1980138, 2206119, 8253335295, 7714024013, 0⟩, ⟨1, 217, 5, 2206120, 2488815, 53935808446, 53273725025, 0⟩, ⟨1, 162, 1, 2488816, 6000000, 80618729909, 80702557389, 0⟩]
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
private def ivs_g2_1_13 : List AQInterval := [⟨1, 224, 7, 1706521, 1870991, 11107818310, 10467446431, 0⟩, ⟨1, 218, 6, 1870992, 2053248, 43850285126, 43002935441, 0⟩, ⟨1, 225, 6, 2053249, 2278575, 9626845160, 9080177340, 0⟩, ⟨1, 219, 5, 2278576, 2584642, 27300335285, 26850670020, 0⟩, ⟨1, 167, 1, 2584643, 5617948, 323782659311, 323657299023, 0⟩, ⟨1, 276, 4, 5617949, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_14 : List AQInterval := [⟨0, 332, 10, 1837592, 2035150, 0, 0, 0⟩, ⟨1, 224, 6, 2035151, 2249887, 2496600044, 1953367630, 0⟩, ⟨1, 218, 5, 2249888, 2516302, 47433572580, 46653717483, 0⟩, ⟨1, 227, 5, 2516303, 2868954, 2962082549, 2508371448, 0⟩, ⟨1, 188, 2, 2868955, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_15 : List AQInterval := [⟨1, 222, 6, 1968663, 2184145, 8106970216, 7567030061, 0⟩, ⟨1, 230, 6, 2184146, 2400901, 0, 0, 0⟩, ⟨1, 223, 5, 2400902, 2717476, 17019274398, 16327092869, 0⟩, ⟨1, 216, 4, 2717477, 3140806, 55913939753, 55410749874, 0⟩, ⟨1, 190, 2, 3140807, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_16 : List AQInterval := [⟨1, 229, 6, 2099734, 2346830, 10923914262, 10378770949, 0⟩, ⟨1, 221, 5, 2346831, 2636087, 23431945419, 22978898037, 0⟩, ⟨1, 213, 4, 2636088, 2983233, 64981392286, 64452078088, 0⟩, ⟨1, 205, 3, 2983234, 3639890, 123179873995, 122894972195, 0⟩, ⟨1, 191, 2, 3639891, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_17 : List AQInterval := [⟨1, 234, 6, 2230805, 2461291, 0, 0, 0⟩, ⟨1, 225, 5, 2461292, 2785465, 5109241934, 4659194964, 0⟩, ⟨1, 217, 4, 2785466, 3191876, 37856079660, 37420295833, 0⟩, ⟨1, 189, 2, 3191877, 4330857, 194806349739, 194604623307, 0⟩, ⟨1, 237, 3, 4330858, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_18 : List AQInterval := [⟨1, 223, 5, 2361876, 2678396, 30907672681, 30276499929, 0⟩, ⟨1, 214, 4, 2678397, 3009146, 66016271355, 65445714144, 0⟩, ⟨1, 224, 4, 3009147, 3497048, 27194280612, 26735223160, 0⟩, ⟨1, 167, 1, 3497049, 6000000, 181605834418, 181543612924, 0⟩]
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
private def ivs_g2_1_19 : List AQInterval := [⟨1, 228, 5, 2492947, 2859034, 9505455775, 9048704319, 0⟩, ⟨1, 219, 4, 2859035, 3270166, 34279647455, 33809117479, 0⟩, ⟨1, 231, 4, 3270167, 3801742, 2269335168, 1903374772, 0⟩, ⟨1, 195, 2, 3801743, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_20 : List AQInterval := [⟨1, 233, 5, 2624018, 3009260, 0, 0, 0⟩, ⟨1, 224, 4, 3009261, 3481943, 28998130822, 28538802607, 0⟩, ⟨1, 214, 3, 3481944, 4151718, 73510650357, 73177897238, 0⟩, ⟨1, 197, 2, 4151719, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_21 : List AQInterval := [⟨1, 238, 5, 2755089, 3126133, 0, 0, 0⟩, ⟨1, 227, 4, 3126134, 3627262, 9302704578, 8939916364, 0⟩, ⟨1, 217, 3, 3627263, 4340762, 57681239974, 57355792197, 0⟩, ⟨1, 198, 2, 4340763, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_22 : List AQInterval := [⟨1, 221, 4, 2886160, 3314480, 44365410939, 43868993298, 0⟩, ⟨1, 232, 4, 3314481, 3823727, 0, 0, 0⟩, ⟨1, 221, 3, 3823728, 4596692, 34804557588, 34477296157, 0⟩, ⟨1, 199, 2, 4596693, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_23 : List AQInterval := [⟨1, 226, 4, 3017231, 3526042, 33477559056, 33009848797, 0⟩, ⟨1, 214, 3, 3526043, 4132104, 67496117133, 67093023223, 0⟩, ⟨1, 201, 2, 4132105, 5384375, 118316219219, 118121933664, 0⟩, ⟨1, 249, 3, 5384376, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_24 : List AQInterval := [⟨1, 230, 4, 3148302, 3706225, 15003212877, 14636003761, 0⟩, ⟨1, 218, 3, 3706226, 4398083, 46190526836, 45786354471, 0⟩, ⟨1, 171, 1, 4398084, 6000000, 220840086210, 220730455944, 0⟩]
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
private def ivs_g2_1_25 : List AQInterval := [⟨1, 234, 4, 3279373, 3868380, 1335518793, 974126100, 0⟩, ⟨1, 221, 3, 3868381, 4619694, 18374110668, 18103334299, 0⟩, ⟨1, 203, 2, 4619695, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_26 : List AQInterval := [⟨1, 238, 4, 3410444, 3988429, 0, 0, 0⟩, ⟨1, 224, 3, 3988430, 4769467, 16931568985, 16608789518, 0⟩, ⟨1, 204, 2, 4769468, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_27 : List AQInterval := [⟨1, 214, 3, 3541515, 4094445, 69085293338, 68673482197, 0⟩, ⟨1, 226, 3, 4094446, 4896580, 3204045577, 2932313536, 0⟩, ⟨1, 205, 2, 4896581, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_28 : List AQInterval := [⟨1, 218, 3, 3672586, 4332634, 59192994823, 58648319655, 0⟩, ⟨1, 232, 3, 4332635, 5164034, 6924529863, 6542519741, 0⟩, ⟨1, 206, 2, 5164035, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_29 : List AQInterval := [⟨1, 221, 3, 3803657, 4538140, 39329529561, 39004815410, 0⟩, ⟨1, 204, 2, 4538141, 5436416, 104553841179, 103950809178, 0⟩, ⟨1, 206, 2, 5436417, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_30 : List AQInterval := [⟨1, 225, 3, 3934728, 4737890, 35086262399, 34641335273, 0⟩, ⟨1, 207, 2, 4737891, 5829900, 72602428331, 72352662823, 0⟩, ⟨1, 207, 2, 5829901, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_31 : List AQInterval := [⟨2, 336, 5, 4065799, 4425679, 17306730572, 16052309564, 0⟩, ⟨2, 318, 4, 4425680, 4855174, 120604325948, 119249847193, 0⟩, ⟨2, 330, 4, 4855175, 5460955, 5616921070, 4702385541, 0⟩, ⟨2, 345, 4, 5460956, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_32 : List AQInterval := [⟨2, 341, 5, 4196870, 4560002, 12868178426, 11670926109, 0⟩, ⟨2, 321, 4, 4560003, 5024487, 62304696118, 61209056815, 0⟩, ⟨2, 335, 4, 5024488, 5646209, 7133671768, 6188567200, 0⟩, ⟨2, 345, 4, 5646210, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_33 : List AQInterval := [⟨2, 344, 5, 4327941, 4628423, 0, 0, 0⟩, ⟨2, 324, 4, 4628424, 5116372, 93982079037, 92799957984, 0⟩, ⟨2, 337, 4, 5116373, 5721936, 0, 0, 0⟩, ⟨2, 346, 4, 5721937, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_34 : List AQInterval := [⟨2, 317, 4, 4459012, 4786672, 96688335690, 95274019651, 0⟩, ⟨2, 328, 4, 4786673, 5320645, 42696309653, 41544715072, 0⟩, ⟨2, 307, 3, 5320646, 5928325, 196915304088, 195575521190, 0⟩, ⟨2, 346, 4, 5928326, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_35 : List AQInterval := [⟨2, 322, 4, 4590083, 5020246, 83739533288, 82611702763, 0⟩, ⟨2, 335, 4, 5020247, 5591739, 32104455891, 31157178915, 0⟩, ⟨2, 346, 4, 5591740, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_36 : List AQInterval := [⟨2, 326, 4, 4721154, 5214539, 49628311098, 48707255617, 0⟩, ⟨2, 340, 4, 5214540, 5797654, 1867754813, 920104837, 0⟩, ⟨2, 347, 4, 5797655, 6000000, 0, 0, 0⟩]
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
private def ivs_g2_1_37 : List AQInterval := [⟨2, 331, 4, 4852225, 5386065, 59585734025, 58319064241, 0⟩, ⟨2, 308, 3, 5386066, 5937740, 202617339923, 201011733587, 0⟩, ⟨2, 307, 3, 5937741, 6000000, 16680249075, 16113485861, 0⟩]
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
private def ivs_g2_1_38 : List AQInterval := [⟨2, 335, 4, 4983296, 5559456, 32916007945, 31975056936, 0⟩, ⟨2, 307, 3, 5559457, 6000000, 63489300980, 62771783237, 0⟩]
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
private def ivs_g2_1_39 : List AQInterval := [⟨2, 339, 4, 5114367, 5707203, 18787331013, 17150023911, 0⟩, ⟨2, 308, 3, 5707204, 6000000, 19082748431, 18448064631, 0⟩]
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
private def ivs_g2_1_40 : List AQInterval := [⟨2, 343, 4, 5245438, 5827407, 15730955598, 14780344530, 0⟩, ⟨2, 308, 3, 5827408, 6000000, 6056006425, 5475406488, 0⟩]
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
private def ivs_g2_1_41 : List AQInterval := [⟨2, 346, 4, 5376509, 5925934, 0, 0, 0⟩, ⟨2, 308, 3, 5925935, 6000000, 18113949322, 17531855127, 0⟩]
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
