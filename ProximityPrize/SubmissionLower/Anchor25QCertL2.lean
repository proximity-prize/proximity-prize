import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank4
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g5_1_10 : List AQInterval := [⟨8, 261, 6, 1305505, 1786086, 39402347258, 38232623823, 0⟩, ⟨8, 261, 6, 1786087, 1806778, 0, 0, 0⟩, ⟨8, 259, 5, 1806779, 2255906, 59014981195, 58035014997, 0⟩, ⟨8, 259, 5, 2255907, 2275589, 2382451644, 1767281088, 0⟩, ⟨8, 258, 4, 2275590, 2932419, 85096295138, 84304802144, 0⟩, ⟨8, 258, 4, 2932420, 2959736, 0, 0, 0⟩, ⟨8, 181, 0, 2959737, 3930000, 0, 0, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_10 : checkProfileCanon false 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_10) (ySt := yStLit)
    (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_10 : List AQInterval := [⟨8, 253, 5, 1302904, 1861326, 63082845585, 62102071916, 0⟩, ⟨8, 253, 5, 1861327, 1886923, 0, 0, 0⟩, ⟨8, 265, 5, 1886924, 2380373, 0, 0, 0⟩, ⟨8, 266, 5, 2380374, 2395325, 0, 0, 0⟩, ⟨8, 246, 3, 2395326, 3174570, 167206074292, 166591932852, 0⟩, ⟨8, 246, 3, 3174571, 3243634, 0, 0, 0⟩, ⟨8, 179, 0, 3243635, 3930000, 0, 0, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_10 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_10 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_10 : checkProfileCanon false 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_10) (ySt := yStLit)
    (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_11 : List AQInterval := [⟨8, 267, 6, 1436576, 1943017, 17950974884, 16785509546, 0⟩, ⟨8, 267, 6, 1943018, 1963118, 0, 0, 0⟩, ⟨8, 264, 5, 1963119, 2451761, 30022941935, 29048730657, 0⟩, ⟨8, 264, 5, 2451762, 2470829, 0, 0, 0⟩, ⟨8, 245, 3, 2470830, 3217264, 188050669407, 187432390315, 0⟩, ⟨8, 246, 3, 3217265, 3287299, 0, 0, 0⟩, ⟨8, 177, 0, 3287300, 3930000, 0, 0, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_11 : checkProfileCanon false 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_11) (ySt := yStLit)
    (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_11 : List AQInterval := [⟨8, 258, 5, 1433975, 2059027, 37723389446, 36747649629, 0⟩, ⟨8, 258, 5, 2059028, 2080648, 0, 0, 0⟩, ⟨8, 254, 4, 2080649, 2643776, 63894618469, 63107334008, 0⟩, ⟨8, 254, 4, 2643777, 2668614, 17960765361, 17467048221, 0⟩, ⟨8, 252, 3, 2668615, 3692659, 112738929889, 112135600177, 0⟩, ⟨8, 252, 3, 3692660, 3731063, 0, 0, 0⟩, ⟨8, 174, 0, 3731064, 3930000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_11 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_11 : Nat → Nat × Nat × Nat × Nat
  | 8 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_11 : checkProfileCanon false 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_11) (ySt := yStLit)
    (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_273_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_12 : List AQInterval := [⟨8, 271, 6, 1567647, 2019484, 0, 0, 0⟩, ⟨8, 266, 5, 2019485, 2034654, 42170330974, 41499356510, 0⟩, ⟨8, 266, 5, 2034655, 2524008, 15140809761, 14169552586, 0⟩, ⟨8, 266, 5, 2524009, 2538981, 0, 0, 0⟩, ⟨8, 267, 5, 2538982, 2544965, 12435721225, 11455335913, 0⟩, ⟨8, 265, 4, 2544966, 3233030, 61122218348, 60335484209, 0⟩, ⟨8, 265, 4, 3233031, 3258459, 0, 0, 0⟩, ⟨8, 183, 0, 3258460, 3930000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_12 : checkProfileCanon false 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_12) (ySt := yStLit)
    (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_12 : List AQInterval := [⟨8, 263, 5, 1565046, 2219881, 19431537162, 18459428278, 0⟩, ⟨8, 263, 5, 2219882, 2240472, 0, 0, 0⟩, ⟨8, 259, 4, 2240473, 2872610, 49483197710, 48698773915, 0⟩, ⟨8, 259, 4, 2872611, 2897041, 0, 0, 0⟩, ⟨8, 232, 2, 2897042, 3930000, 240058577443, 239623625126, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_12 : checkProfileCanon false 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_12) (ySt := yStLit)
    (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_272_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_13 : List AQInterval := [⟨8, 268, 6, 1698718, 1879426, 0, 0, 0⟩, ⟨8, 261, 5, 1879427, 1893847, 63392330974, 62717143943, 0⟩, ⟨8, 261, 5, 1893848, 2268149, 52320996059, 51342358617, 0⟩, ⟨8, 261, 5, 2268150, 2293587, 5280431421, 4656657081, 0⟩, ⟨8, 275, 5, 2293588, 2816774, 0, 0, 0⟩, ⟨8, 276, 5, 2816775, 2832784, 0, 0, 0⟩, ⟨8, 254, 3, 2832785, 3777759, 162393797427, 161780611224, 0⟩, ⟨8, 254, 3, 3777760, 3823625, 0, 0, 0⟩, ⟨8, 174, 0, 3823626, 3930000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_13 : checkProfileCanon false 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_13) (ySt := yStLit)
    (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_13 : List AQInterval := [⟨8, 267, 5, 1696117, 2350207, 0, 0, 0⟩, ⟨8, 268, 5, 2350208, 2364238, 0, 0, 0⟩, ⟨8, 262, 4, 2364239, 3020718, 29319400243, 28538978963, 0⟩, ⟨8, 262, 4, 3020719, 3044021, 0, 0, 0⟩, ⟨8, 233, 2, 3044022, 3930000, 236690428344, 236256144605, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_13 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_13 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_13 : checkProfileCanon false 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_13) (ySt := yStLit)
    (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_271_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_14 : List AQInterval := [⟨14, 287, 6, 1829789, 1869925, 0, 0, 0⟩, ⟨8, 259, 5, 1869926, 2156655, 57775099020, 56795378939, 0⟩, ⟨8, 260, 5, 2156656, 2208406, 3826441530, 3206969082, 0⟩, ⟨8, 272, 5, 2208407, 2700778, 2810831049, 1842021375, 0⟩, ⟨8, 272, 5, 2700779, 2704101, 0, 0, 0⟩, ⟨8, 273, 5, 2704102, 2719812, 0, 0, 0⟩, ⟨8, 269, 4, 2719813, 3407924, 38540624463, 37758372770, 0⟩, ⟨8, 269, 4, 3407925, 3432732, 0, 0, 0⟩, ⟨8, 190, 0, 3432733, 3930000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g5_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | 14 => (baseRank_83_39, tailRank_83_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414477, 64283065, 22321859, 11851310023)
  | 14 => (440100, 71574600, 23696280, 13899035100)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_14 : checkProfileCanon false 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_14) (ySt := yStLit)
    (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_83_42.symm
      · exact rank_eq_83_39.symm)
    (by
      intro i hi
      simp only [mask_g5_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_270_83_42.symm
      · exact groupStats_285_83_39.symm)
    (by decide +kernel)

private def ivs_g6_1_14 : List AQInterval := [⟨8, 268, 5, 1827188, 2313115, 0, 0, 0⟩, ⟨8, 261, 4, 2313116, 2329101, 75980644921, 75427596131, 0⟩, ⟨8, 261, 4, 2329102, 2925361, 44086038600, 43302686142, 0⟩, ⟨8, 261, 4, 2925362, 2951371, 0, 0, 0⟩, ⟨8, 256, 3, 2951372, 3811336, 103243297238, 102641852409, 0⟩, ⟨8, 256, 3, 3811337, 3854140, 0, 0, 0⟩, ⟨8, 181, 0, 3854141, 3930000, 0, 0, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_14 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_14 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_14 : checkProfileCanon false 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_14) (ySt := yStLit)
    (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_270_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_15 : List AQInterval := [⟨8, 266, 5, 1960860, 2351855, 58035261664, 57055489940, 0⟩, ⟨8, 266, 5, 2351856, 2427637, 0, 0, 0⟩, ⟨8, 279, 5, 2427638, 2894048, 0, 0, 0⟩, ⟨8, 280, 5, 2894049, 2909497, 0, 0, 0⟩, ⟨8, 275, 4, 2909498, 3641454, 37234139765, 36452147409, 0⟩, ⟨8, 275, 4, 3641455, 3670792, 0, 0, 0⟩, ⟨8, 187, 0, 3670793, 3930000, 0, 0, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_15 : checkProfileCanon false 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_15) (ySt := yStLit)
    (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_15 : List AQInterval := [⟨8, 267, 5, 1958259, 2195191, 0, 0, 0⟩, ⟨8, 255, 4, 2195192, 2209492, 66586692755, 66054498772, 0⟩, ⟨8, 256, 4, 2209493, 2641435, 61150504962, 60363765208, 0⟩, ⟨8, 257, 4, 2641436, 2687207, 22344741093, 21840519333, 0⟩, ⟨8, 271, 4, 2687208, 3385615, 7688510695, 6912383146, 0⟩, ⟨8, 271, 4, 3385616, 3402249, 0, 0, 0⟩, ⟨8, 272, 4, 3402250, 3411868, 5147617631, 4326320316, 0⟩, ⟨8, 235, 2, 3411869, 3930000, 195534619658, 195067688601, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_15 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_15 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_15 : checkProfileCanon false 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_15) (ySt := yStLit)
    (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_269_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_16 : List AQInterval := [⟨8, 272, 5, 2091931, 2603390, 26757332072, 25783769017, 0⟩, ⟨8, 272, 5, 2603391, 2636615, 0, 0, 0⟩, ⟨8, 266, 4, 2636616, 3166318, 73300276984, 72511125500, 0⟩, ⟨8, 266, 4, 3166319, 3210344, 13970765361, 13477840236, 0⟩, ⟨8, 257, 3, 3210345, 3930000, 105001599882, 104399806030, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_16 : checkProfileCanon false 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_16) (ySt := yStLit)
    (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_16 : List AQInterval := [⟨13, 289, 5, 2089330, 2726766, 8579740686, 7445259333, 0⟩, ⟨13, 289, 5, 2726767, 2737141, 0, 0, 0⟩, ⟨13, 290, 5, 2737142, 2746728, 4070322818, 2897112977, 0⟩, ⟨13, 282, 4, 2746729, 3385352, 81045770244, 80130822601, 0⟩, ⟨13, 282, 4, 3385353, 3408542, 0, 0, 0⟩, ⟨13, 269, 3, 3408543, 3930000, 162630932978, 162191184018, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_16 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_16 : Nat → Nat × Nat × Nat × Nat
  | 13 => (477687, 77894629, 26959151, 15102248569)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_16 : checkProfileCanon false 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_16) (ySt := yStLit)
    (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_284_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_17 : List AQInterval := [⟨8, 277, 5, 2223002, 2765139, 9170422139, 8200350086, 0⟩, ⟨8, 277, 5, 2765140, 2791695, 0, 0, 0⟩, ⟨8, 278, 5, 2791696, 2792946, 5046020612, 4011446383, 0⟩, ⟨8, 270, 4, 2792947, 3396673, 38242326679, 37460134198, 0⟩, ⟨8, 270, 4, 3396674, 3421256, 0, 0, 0⟩, ⟨8, 257, 3, 3421257, 3930000, 68783095272, 68410264632, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_17 : checkProfileCanon false 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_17) (ySt := yStLit)
    (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_17 : List AQInterval := [⟨13, 293, 5, 2220401, 2740786, 0, 0, 0⟩, ⟨13, 292, 5, 2740787, 2749617, 0, 0, 0⟩, ⟨13, 282, 4, 2749618, 2768778, 143218438856, 142584450103, 0⟩, ⟨13, 283, 4, 2768779, 3378673, 110220757369, 109302914108, 0⟩, ⟨13, 283, 4, 3378674, 3411937, 0, 0, 0⟩, ⟨13, 270, 3, 3411938, 3930000, 171099206905, 170402047421, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_17 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_17 : Nat → Nat × Nat × Nat × Nat
  | 13 => (475709, 77332877, 26844814, 14942711001)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_17 : checkProfileCanon false 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_17) (ySt := yStLit)
    (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_283_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_18 : List AQInterval := [⟨8, 282, 5, 2354073, 2877898, 0, 0, 0⟩, ⟨8, 283, 5, 2877899, 2893294, 0, 0, 0⟩, ⟨8, 273, 4, 2893295, 3520961, 31058089433, 30277323023, 0⟩, ⟨8, 273, 4, 3520962, 3548896, 0, 0, 0⟩, ⟨8, 258, 3, 3548897, 3930000, 42085321233, 41678030704, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_18 : checkProfileCanon false 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_18) (ySt := yStLit)
    (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_18 : List AQInterval := [⟨8, 263, 4, 2351472, 2880071, 53045839238, 52260708260, 0⟩, ⟨8, 264, 4, 2880072, 2929140, 0, 0, 0⟩, ⟨8, 277, 4, 2929141, 3561154, 0, 0, 0⟩, ⟨8, 278, 4, 3561155, 3580409, 0, 0, 0⟩, ⟨8, 258, 3, 3580410, 3930000, 0, 0, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_18 : checkProfileCanon false 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_18) (ySt := yStLit)
    (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_19 : List AQInterval := [⟨8, 281, 5, 2485144, 2796733, 0, 0, 0⟩, ⟨8, 270, 4, 2796734, 2815756, 72622668757, 72079749422, 0⟩, ⟨8, 270, 4, 2815757, 3345076, 43239929896, 42456745391, 0⟩, ⟨8, 270, 4, 3345077, 3369394, 0, 0, 0⟩, ⟨8, 259, 3, 3369395, 3918201, 111758586625, 111155451512, 0⟩, ⟨8, 259, 3, 3918202, 3930000, 104013148310, 102854767458, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_19 : checkProfileCanon false 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_19) (ySt := yStLit)
    (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_19 : List AQInterval := [⟨8, 269, 4, 2482543, 3126737, 39715452292, 38932967395, 0⟩, ⟨8, 269, 4, 3126738, 3152698, 0, 0, 0⟩, ⟨8, 257, 3, 3152699, 3656823, 111966582858, 111363406457, 0⟩, ⟨8, 257, 3, 3656824, 3742741, 52175077056, 51798311352, 0⟩, ⟨8, 259, 3, 3742742, 3930000, 0, 0, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_19 : checkProfileCanon false 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_19) (ySt := yStLit)
    (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_20 : List AQInterval := [⟨13, 300, 5, 2616215, 3173991, 14182612396, 13047574959, 0⟩, ⟨13, 300, 5, 3173992, 3189672, 0, 0, 0⟩, ⟨13, 301, 5, 3189673, 3199188, 5676798675, 4497789929, 0⟩, ⟨13, 292, 4, 3199189, 3818402, 127667352389, 126747777553, 0⟩, ⟨13, 292, 4, 3818403, 3843780, 0, 0, 0⟩, ⟨13, 273, 3, 3843781, 3930000, 177760158871, 176896215927, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_20 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_20 : Nat → Nat × Nat × Nat × Nat
  | 13 => (478977, 77252725, 27311579, 14782489303)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_20 : checkProfileCanon false 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_20) (ySt := yStLit)
    (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_20 : List AQInterval := [⟨8, 273, 4, 2613614, 3309293, 21102185272, 20323395109, 0⟩, ⟨8, 273, 4, 3309294, 3333661, 0, 0, 0⟩, ⟨8, 259, 3, 3333662, 3930000, 52989033876, 52397564519, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_20 : checkProfileCanon false 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_20) (ySt := yStLit)
    (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_21 : List AQInterval := [⟨13, 305, 5, 2747286, 3270673, 4678772399, 3544678217, 0⟩, ⟨13, 305, 5, 3270674, 3277308, 0, 0, 0⟩, ⟨13, 306, 5, 3277309, 3292420, 0, 0, 0⟩, ⟨13, 294, 4, 3292421, 3930000, 79560845711, 78646045446, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 13)
private def pTbl_g5_1_21 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_88_42, tailRank_88_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_21 : Nat → Nat × Nat × Nat × Nat
  | 13 => (476956, 76686845, 27193458, 14624042903)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_21 : checkProfileCanon false 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_21) (ySt := yStLit)
    (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_88_42.symm)
    (by decide +kernel)

private def ivs_g6_1_21 : List AQInterval := [⟨8, 277, 4, 2744685, 3446880, 10570871934, 9794172237, 0⟩, ⟨8, 277, 4, 3446881, 3484985, 0, 0, 0⟩, ⟨8, 259, 3, 3484986, 3930000, 36095083128, 35723919888, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_21 : checkProfileCanon false 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_21) (ySt := yStLit)
    (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_22 : List AQInterval := [⟨8, 271, 4, 2878357, 3302341, 46245957162, 45462175961, 0⟩, ⟨8, 272, 4, 3302342, 3363013, 0, 0, 0⟩, ⟨8, 284, 4, 3363014, 3930000, 0, 0, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400029, 60432673, 21524811, 10825104703)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_22 : checkProfileCanon false 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_22) (ySt := yStLit)
    (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_22 : List AQInterval := [⟨8, 281, 4, 2875756, 3556940, 2807504306, 2032345637, 0⟩, ⟨8, 281, 4, 3556941, 3568202, 0, 0, 0⟩, ⟨8, 282, 4, 3568203, 3586978, 0, 0, 0⟩, ⟨8, 260, 3, 3586979, 3930000, 7385900081, 6943070279, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_22 : checkProfileCanon false 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_22) (ySt := yStLit)
    (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_23 : List AQInterval := [⟨8, 278, 4, 3009428, 3536581, 51138708683, 50353956270, 0⟩, ⟨8, 278, 4, 3536582, 3612041, 0, 0, 0⟩, ⟨8, 261, 3, 3612042, 3930000, 94672692216, 94072948652, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_23 : checkProfileCanon false 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_23) (ySt := yStLit)
    (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_23 : List AQInterval := [⟨14, 290, 4, 3006827, 3555426, 25788087760, 24968813337, 0⟩, ⟨8, 260, 3, 3555427, 3930000, 38063077056, 37689112584, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g6_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | 14 => (baseRank_82_39, tailRank_82_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389844, 58607283, 20729723, 10454506083)
  | 14 => (415360, 65575400, 22095200, 12341575400)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_23 : checkProfileCanon false 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_23) (ySt := yStLit)
    (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_82_42.symm
      · exact rank_eq_82_39.symm)
    (by
      intro i hi
      simp only [mask_g6_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_261_82_42.symm
      · exact groupStats_276_82_39.symm)
    (by decide +kernel)

private def ivs_g5_1_24 : List AQInterval := [⟨8, 282, 4, 3140499, 3765900, 21887812740, 21108866630, 0⟩, ⟨8, 282, 4, 3765901, 3800454, 0, 0, 0⟩, ⟨8, 261, 3, 3800455, 3930000, 78001070985, 77616768633, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_24 : checkProfileCanon false 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_24) (ySt := yStLit)
    (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_24 : List AQInterval := [⟨13, 298, 4, 3137898, 3420002, 88314368903, 87658058031, 0⟩, ⟨8, 260, 3, 3420003, 3824236, 76015393896, 75419353806, 0⟩, ⟨8, 260, 3, 3824237, 3873478, 38063077056, 37689112584, 0⟩, ⟨8, 261, 3, 3873479, 3930000, 9747060648, 9284201698, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g6_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388080, 58146879, 20633578, 10334340639)
  | 13 => (461863, 73455997, 26044455, 13857129217)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_24 : checkProfileCanon false 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_24) (ySt := yStLit)
    (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_82_42.symm
      · exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_260_82_42.symm
      · exact groupStats_276_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_25 : List AQInterval := [⟨8, 286, 4, 3271570, 3930000, 7324638691, 6548583371, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_25 : checkProfileCanon false 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_25) (ySt := yStLit)
    (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_25 : List AQInterval := [⟨13, 299, 4, 3268969, 3930000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_25 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_25 : Nat → Nat × Nat × Nat × Nat
  | 13 => (459885, 72910069, 25930118, 13706453089)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_25 : checkProfileCanon false 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_25) (ySt := yStLit)
    (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_26 : List AQInterval := [⟨8, 287, 4, 3402641, 3930000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_26 : checkProfileCanon false 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_26) (ySt := yStLit)
    (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_26 : List AQInterval := [⟨13, 300, 4, 3400040, 3930000, 0, 0, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 13)
private def pTbl_g6_1_26 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_87_42, tailRank_87_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_26 : Nat → Nat × Nat × Nat × Nat
  | 13 => (457907, 72366119, 25815781, 13556866839)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_26 : checkProfileCanon false 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_26) (ySt := yStLit)
    (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_274_87_42.symm)
    (by decide +kernel)

private def ivs_g5_1_27 : List AQInterval := [⟨8, 288, 4, 3533712, 3930000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_27 : checkProfileCanon false 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_27) (ySt := yStLit)
    (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_27 : List AQInterval := [⟨0, 170, 2, 3531111, 3930000, 16619013029, 16510675373, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_1_27 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_24, tailRank_52_24)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_27 : Nat → Nat × Nat × Nat × Nat
  | 0 => (92800, 8261375, 3105150, 867790925)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_27 : checkProfileCanon false 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_27) (ySt := yStLit)
    (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_24.symm)
    (by
      intro i hi
      simp only [mask_g6_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_153_52_24.symm)
    (by decide +kernel)

private def ivs_g5_1_28 : List AQInterval := [⟨8, 289, 4, 3664783, 3930000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_28 : checkProfileCanon false 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_28) (ySt := yStLit)
    (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_28 : List AQInterval := [⟨0, 170, 2, 3662182, 3930000, 6959672136, 6857306730, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 0)
private def pTbl_g6_1_28 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_52_24, tailRank_52_24)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_28 : Nat → Nat × Nat × Nat × Nat
  | 0 => (92075, 8150450, 3080200, 850819400)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_28 : checkProfileCanon false 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_28) (ySt := yStLit)
    (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_52_24.symm)
    (by
      intro i hi
      simp only [mask_g6_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_152_52_24.symm)
    (by decide +kernel)

private def ivs_g5_1_4 : List AQInterval := [⟨8, 235, 7, 519079, 861151, 83518466800, 82146335970, 0⟩, ⟨8, 235, 7, 861152, 911725, 0, 0, 0⟩, ⟨8, 248, 7, 911726, 1292210, 2597923008, 1241854907, 0⟩, ⟨8, 248, 7, 1292211, 1293291, 918003752, 0, 0⟩, ⟨8, 248, 6, 1293292, 1303925, 918003752, 0, 0⟩, ⟨8, 244, 5, 1303926, 1767485, 119630418809, 118638420447, 0⟩, ⟨8, 244, 5, 1767486, 1789134, 0, 0, 0⟩, ⟨8, 185, 0, 1789135, 3930000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_4 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_4 : Nat → Nat × Nat × Nat × Nat
  | 8 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_4 : checkProfileCanon false 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_4) (ySt := yStLit)
    (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_280_83_42.symm)
    (by decide +kernel)

private def ivs_g5_1_5 : List AQInterval := [⟨8, 245, 7, 650150, 1128729, 49823119355, 48457677052, 0⟩, ⟨8, 245, 7, 1128730, 1150803, 0, 0, 0⟩, ⟨8, 248, 6, 1150804, 1539035, 52568062727, 51395725898, 0⟩, ⟨8, 248, 6, 1539036, 1555991, 1200135906, 459851991, 0⟩, ⟨8, 230, 3, 1555992, 2353665, 283920809007, 283283499692, 0⟩, ⟨8, 230, 3, 2353666, 2471474, 0, 0, 0⟩, ⟨8, 174, 0, 2471475, 3930000, 0, 0, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_5 : checkProfileCanon false 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_5) (ySt := yStLit)
    (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_5 : List AQInterval := [⟨8, 245, 6, 647549, 1300427, 37594242825, 36424878299, 0⟩, ⟨8, 245, 6, 1300428, 1315568, 0, 0, 0⟩, ⟨8, 247, 5, 1315569, 1844181, 41721303015, 40744769612, 0⟩, ⟨8, 247, 5, 1844182, 1865488, 0, 0, 0⟩, ⟨8, 198, 0, 1865489, 3930000, 518616000000, 518513054724, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_5 : checkProfileCanon false 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_5) (ySt := yStLit)
    (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_6 : List AQInterval := [⟨8, 251, 7, 781221, 1290362, 18377070493, 17017870231, 0⟩, ⟨8, 251, 7, 1290363, 1306727, 0, 0, 0⟩, ⟨8, 254, 6, 1306728, 1727215, 22778931746, 21612508059, 0⟩, ⟨8, 254, 6, 1727216, 1743608, 0, 0, 0⟩, ⟨8, 235, 3, 1743609, 2681466, 269053875319, 268419517090, 0⟩, ⟨8, 235, 3, 2681467, 2777403, 0, 0, 0⟩, ⟨8, 174, 0, 2777404, 3930000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_6 : checkProfileCanon false 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_6) (ySt := yStLit)
    (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_6 : List AQInterval := [⟨8, 250, 6, 778620, 1432957, 15702281652, 14537262680, 0⟩, ⟨8, 250, 6, 1432958, 1457654, 0, 0, 0⟩, ⟨8, 252, 5, 1457655, 2006457, 31757761808, 30783206168, 0⟩, ⟨8, 252, 5, 2006458, 2025912, 0, 0, 0⟩, ⟨8, 199, 0, 2025913, 3930000, 500091982446, 500014141557, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_6 : checkProfileCanon false 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_6) (ySt := yStLit)
    (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_278_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_7 : List AQInterval := [⟨8, 258, 7, 912292, 1387760, 4265767068, 2909367899, 0⟩, ⟨8, 258, 7, 1387761, 1407595, 0, 0, 0⟩, ⟨8, 258, 6, 1407596, 1414698, 44891943738, 44066696265, 0⟩, ⟨8, 258, 6, 1414699, 1842433, 4886700195, 3723828116, 0⟩, ⟨8, 258, 6, 1842434, 1845829, 0, 0, 0⟩, ⟨8, 258, 5, 1845830, 1857078, 3300746495, 2105497708, 0⟩, ⟨8, 239, 4, 1857079, 1889181, 142264757268, 141743152863, 0⟩, ⟨8, 234, 3, 1889182, 2618653, 231782595253, 231155635373, 0⟩, ⟨8, 176, 0, 2618654, 3930000, 0, 0, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_7 : checkProfileCanon false 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_7) (ySt := yStLit)
    (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_7 : List AQInterval := [⟨8, 254, 6, 909691, 1493139, 0, 0, 0⟩, ⟨8, 253, 5, 1493140, 1507893, 40410311111, 39731800396, 0⟩, ⟨8, 253, 5, 1507894, 2055529, 12045032640, 11074389977, 0⟩, ⟨8, 253, 5, 2055530, 2067998, 0, 0, 0⟩, ⟨8, 253, 4, 2067999, 2072876, 10796983546, 9807319235, 0⟩, ⟨8, 228, 2, 2072877, 3811226, 296399990760, 295953854672, 0⟩, ⟨8, 228, 2, 3811227, 3892072, 0, 0, 0⟩, ⟨8, 174, 0, 3892073, 3930000, 0, 0, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_7 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_7 : Nat → Nat × Nat × Nat × Nat
  | 8 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_7 : checkProfileCanon false 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_7) (ySt := yStLit)
    (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_277_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_8 : List AQInterval := [⟨8, 255, 7, 1043363, 1306770, 0, 0, 0⟩, ⟨8, 254, 7, 1306771, 1308403, 0, 0, 0⟩, ⟨8, 255, 6, 1308404, 1319369, 40841979295, 40031651876, 0⟩, ⟨8, 255, 6, 1319370, 1713153, 27977776429, 26810320772, 0⟩, ⟨8, 256, 6, 1713154, 1735512, 0, 0, 0⟩, ⟨8, 257, 5, 1735513, 2224064, 58788603906, 57808682644, 0⟩, ⟨8, 257, 5, 2224065, 2244591, 0, 0, 0⟩, ⟨8, 197, 0, 2244592, 3930000, 499867488436, 499855620510, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_8 : checkProfileCanon false 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_8) (ySt := yStLit)
    (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_8 : List AQInterval := [⟨8, 251, 6, 1040762, 1411141, 0, 0, 0⟩, ⟨8, 251, 5, 1411142, 1423019, 64652281521, 63957211539, 0⟩, ⟨8, 251, 5, 1423020, 1935273, 34637151782, 33662024583, 0⟩, ⟨8, 251, 5, 1935274, 1953147, 0, 0, 0⟩, ⟨8, 252, 4, 1953148, 2579865, 82010858907, 81219978372, 0⟩, ⟨8, 252, 4, 2579866, 2606761, 0, 0, 0⟩, ⟨8, 188, 0, 2606762, 3930000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_8 : checkProfileCanon false 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_8) (ySt := yStLit)
    (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_276_82_42.symm)
    (by decide +kernel)

private def ivs_g5_1_9 : List AQInterval := [⟨8, 254, 6, 1174434, 1576266, 65797309574, 64622346739, 0⟩, ⟨8, 254, 6, 1576267, 1601994, 7520063253, 6749681577, 0⟩, ⟨8, 265, 6, 1601995, 1993227, 0, 0, 0⟩, ⟨8, 265, 5, 1993228, 2005944, 40908340941, 40241573883, 0⟩, ⟨8, 266, 5, 2005945, 2568404, 18077070157, 17105230134, 0⟩, ⟨8, 266, 5, 2568405, 2587774, 0, 0, 0⟩, ⟨8, 266, 4, 2587775, 2589661, 15685386684, 14289083346, 0⟩, ⟨8, 189, 0, 2589662, 3930000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g5_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_83_42, tailRank_83_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g5_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g5_1_9 : checkProfileCanon false 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1_9) (ySt := yStLit)
    (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g5_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_83_42.symm)
    (by
      intro i hi
      simp only [mask_g5_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_83_42.symm)
    (by decide +kernel)

private def ivs_g6_1_9 : List AQInterval := [⟨8, 244, 6, 1171833, 1247068, 0, 0, 0⟩, ⟨8, 244, 5, 1247069, 1575371, 74232700508, 73249713593, 0⟩, ⟨8, 256, 5, 1575372, 2112192, 14081835317, 13110788349, 0⟩, ⟨8, 256, 5, 2112193, 2129801, 0, 0, 0⟩, ⟨8, 256, 4, 2129802, 2812156, 41453132343, 40670302517, 0⟩, ⟨8, 256, 4, 2812157, 2836454, 0, 0, 0⟩, ⟨8, 186, 0, 2836455, 3930000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 8)
private def pTbl_g6_1_9 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_82_42, tailRank_82_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g6_1_9 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
theorem standard_L2_g6_1_9 : checkProfileCanon false 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1_9) (ySt := yStLit)
    (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g6_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_82_42.symm)
    (by
      intro i hi
      simp only [mask_g6_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_275_82_42.symm)
    (by decide +kernel)

theorem groupLo_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, standard_L2_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, standard_L2_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, standard_L2_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, standard_L2_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, standard_L2_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, standard_L2_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, standard_L2_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, standard_L2_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, standard_L2_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, standard_L2_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, standard_L2_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, standard_L2_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, standard_L2_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, standard_L2_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, standard_L2_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, standard_L2_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, standard_L2_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, standard_L2_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, standard_L2_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, standard_L2_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, standard_L2_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, standard_L2_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, standard_L2_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, standard_L2_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, standard_L2_g5_1_28⟩
  | _ + 29 => omega

theorem groupLo_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, standard_L2_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, standard_L2_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, standard_L2_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, standard_L2_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, standard_L2_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, standard_L2_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, standard_L2_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, standard_L2_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, standard_L2_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, standard_L2_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, standard_L2_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, standard_L2_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, standard_L2_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, standard_L2_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, standard_L2_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, standard_L2_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, standard_L2_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, standard_L2_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, standard_L2_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, standard_L2_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, standard_L2_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, standard_L2_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, standard_L2_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, standard_L2_g6_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
