import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_11_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB190, yT190)
  | 3 => (yB229, yT229)
  | 4 => (yB261, yT261)
  | 6 => (yB152, yT152)
  | 10 => (yB209, yT209)
  | 14 => (yB284, yT284)
  | 15 => (yB189, yT189)
  | 16 => (yB202, yT202)
  | 17 => (yB183, yT183)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_11_1_10_0 : statsWU 220 64 32 = (205821, 25834710, 8550960, 3874054338) := by decide +kernel
private theorem hst_Hi_11_1_10_3 : statsWU 206 58 32 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Hi_11_1_10_4 : statsWU 200 52 28 = (127575, 14371749, 4313673, 1952321049) := by decide +kernel
private def ivs_Hi_11_1_10 : List AQInterval := [⟨4,171,2,1284299,1907163,9938737626,9831944626,0⟩,⟨4,176,2,1907164,2347162,0,0,0⟩,⟨3,185,2,2347163,2790062,2144688230,2020347830,0⟩,⟨3,190,2,2790063,3098057,0,0,0⟩,⟨0,203,2,3098058,3564588,9095617291,8941274410,0⟩,⟨0,208,2,3564589,3982704,0,0,0⟩,⟨0,169,0,3982705,4770000,0,0,0⟩]
private def mask_Hi_11_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205821, 25834710, 8550960, 3874054338)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127575, 14371749, 4313673, 1952321049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_10 : checkProfileFor 0 true 10 11 1 ivs_Hi_11_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_10) (mask := mask_Hi_11_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Hi_11_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_10_3.symm | inr hi => subst hi; exact hst_Hi_11_1_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_11_0 : statsWU 219 64 32 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private theorem hst_Hi_11_1_11_3 : statsWU 205 58 32 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Hi_11_1_11_4 : statsWU 199 52 28 = (126846, 14225949, 4288518, 1923161049) := by decide +kernel
private def ivs_Hi_11_1_11 : List AQInterval := [⟨4,173,2,1415370,2001571,10303233514,10194711579,0⟩,⟨4,177,2,2001572,2394323,0,0,0⟩,⟨3,185,2,2394324,2783229,2144688230,2020347830,0⟩,⟨3,190,2,2783230,3090803,0,0,0⟩,⟨0,203,2,3090804,3556872,9095617291,8941274410,0⟩,⟨0,208,2,3556873,3975065,0,0,0⟩,⟨0,168,0,3975066,4770000,0,0,0⟩]
private def mask_Hi_11_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204732, 25595130, 8504672, 3821346738)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126846, 14225949, 4288518, 1923161049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_11 : checkProfileFor 0 true 11 11 1 ivs_Hi_11_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_11) (mask := mask_Hi_11_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Hi_11_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_11_3.symm | inr hi => subst hi; exact hst_Hi_11_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_12_0 : statsWU 218 64 32 = (203643, 25356639, 8458384, 3769117209) := by decide +kernel
private theorem hst_Hi_11_1_12_3 : statsWU 204 58 32 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Hi_11_1_12_4 : statsWU 198 52 28 = (126117, 14080878, 4263363, 1894291920) := by decide +kernel
private def ivs_Hi_11_1_12 : List AQInterval := [⟨4,174,2,1546441,2117381,6835235566,6728446139,0⟩,⟨4,178,2,2117382,2436194,0,0,0⟩,⟨3,186,2,2436195,2835301,2504685770,2379273470,0⟩,⟨0,200,2,2835302,3221028,19523614442,19365380564,0⟩,⟨0,204,2,3221029,3610741,9722614442,9566974562,0⟩,⟨0,209,2,3610742,4026560,0,0,0⟩,⟨0,191,1,4026561,4770000,85969307932,85870303675,0⟩]
private def mask_Hi_11_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203643, 25356639, 8458384, 3769117209)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (126117, 14080878, 4263363, 1894291920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_12 : checkProfileFor 0 true 12 11 1 ivs_Hi_11_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_12) (mask := mask_Hi_11_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Hi_11_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_12_3.symm | inr hi => subst hi; exact hst_Hi_11_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_13_0 : statsWU 217 64 32 = (202554, 25119237, 8412096, 3717363573) := by decide +kernel
private theorem hst_Hi_11_1_13_3 : statsWU 203 58 32 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Hi_11_1_13_4 : statsWU 197 52 28 = (125388, 13936536, 4238208, 1865712204) := by decide +kernel
private def ivs_Hi_11_1_13 : List AQInterval := [⟨4,175,2,1677512,2226730,3373237626,3268182295,0⟩,⟨3,183,2,2226731,2592659,6193188230,6067776327,0⟩,⟨3,188,2,2592660,2972000,0,0,0⟩,⟨0,202,2,2972001,3412072,14623114442,14466177563,0⟩,⟨0,207,2,3412073,3895450,0,0,0⟩,⟨0,212,2,3895451,4175229,0,0,0⟩,⟨0,191,1,4175230,4770000,81575809359,81478534434,0⟩]
private def mask_Hi_11_1_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202554, 25119237, 8412096, 3717363573)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125388, 13936536, 4238208, 1865712204)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_13 : checkProfileFor 0 true 13 11 1 ivs_Hi_11_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_13) (mask := mask_Hi_11_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Hi_11_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_13_3.symm | inr hi => subst hi; exact hst_Hi_11_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_14_0 : statsWU 216 64 32 = (201465, 24882924, 8365808, 3666083652) := by decide +kernel
private theorem hst_Hi_11_1_14_3 : statsWU 202 58 32 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Hi_11_1_14_4 : statsWU 196 52 28 = (124659, 13792923, 4213053, 1837420443) := by decide +kernel
private def ivs_Hi_11_1_14 : List AQInterval := [⟨4,177,2,1808583,2378767,92737626,0,0⟩,⟨3,185,2,2378768,2763059,2143188230,2018848227,0⟩,⟨3,190,2,2763060,3069551,0,0,0⟩,⟨0,203,2,3069552,3532842,9095617291,8941274410,0⟩,⟨0,208,2,3532843,3952355,0,0,0⟩,⟨0,213,2,3952356,4212058,0,0,0⟩,⟨0,216,2,4212059,4323493,0,0,0⟩,⟨0,192,1,4323494,4770000,78308809359,78212399100,0⟩]
private def mask_Hi_11_1_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201465, 24882924, 8365808, 3666083652)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124659, 13792923, 4213053, 1837420443)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_14 : checkProfileFor 0 true 14 11 1 ivs_Hi_11_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_14) (mask := mask_Hi_11_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => subst hi; exact hyWU_261.symm)
    (by intro i hi; unfold mask_Hi_11_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_14_3.symm | inr hi => subst hi; exact hst_Hi_11_1_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_15_0 : statsWU 215 64 32 = (200376, 24647700, 8319520, 3615275268) := by decide +kernel
private theorem hst_Hi_11_1_15_3 : statsWU 201 58 32 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Hi_11_1_15_4 : statsWU 195 52 28 = (123930, 13650039, 4187898, 1809415179) := by decide +kernel
private theorem hst_Hi_11_1_15_14 : statsWU 165 47 24 = (85500, 8028400, 2604800, 902797900) := by decide +kernel
private def ivs_Hi_11_1_15 : List AQInterval := [⟨4,178,2,1939654,2417936,259235566,154186587,0⟩,⟨3,186,2,2417937,2814944,2489685770,2364277440,0⟩,⟨3,190,2,2814945,3062491,0,0,0⟩,⟨0,203,2,3062492,3524696,9095617291,8941274410,0⟩,⟨0,208,2,3524697,3944969,0,0,0⟩,⟨0,213,2,3944970,4203869,0,0,0⟩,⟨0,216,2,4203870,4312975,0,0,0⟩,⟨14,156,1,4312976,4770000,14729909020,14689891420,0⟩]
private def mask_Hi_11_1_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200376, 24647700, 8319520, 3615275268)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123930, 13650039, 4187898, 1809415179)
  | 14 => (85500, 8028400, 2604800, 902797900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_15 : checkProfileFor 0 true 15 11 1 ivs_Hi_11_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_15) (mask := mask_Hi_11_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_261.symm | inr hi => subst hi; exact hyWU_284.symm)
    (by intro i hi; unfold mask_Hi_11_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_15_4.symm | inr hi => subst hi; exact hst_Hi_11_1_15_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_16_0 : statsWU 214 64 32 = (199287, 24413565, 8273232, 3564936243) := by decide +kernel
private theorem hst_Hi_11_1_16_3 : statsWU 200 58 32 = (154800, 17657175, 5825810, 2407244175) := by decide +kernel
private theorem hst_Hi_11_1_16_4 : statsWU 194 52 28 = (123201, 13507884, 4162743, 1781694954) := by decide +kernel
private theorem hst_Hi_11_1_16_14 : statsWU 164 47 24 = (84900, 7929400, 2586100, 886462900) := by decide +kernel
private def ivs_Hi_11_1_16 : List AQInterval := [⟨4,180,2,2070725,2492153,0,0,0⟩,⟨3,186,2,2492154,2808093,2474685770,2349281410,0⟩,⟨3,190,2,2808094,3054688,0,0,0⟩,⟨0,203,2,3054689,3516666,9094117291,8939774807,0⟩,⟨0,208,2,3516667,3937676,0,0,0⟩,⟨0,213,2,3937677,4195763,0,0,0⟩,⟨0,216,2,4195764,4302347,0,0,0⟩,⟨0,217,2,4302348,4324910,0,0,0⟩,⟨14,156,1,4324911,4770000,14729909020,14689891420,0⟩]
private def mask_Hi_11_1_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199287, 24413565, 8273232, 3564936243)
  | 3 => (154800, 17657175, 5825810, 2407244175)
  | 4 => (123201, 13507884, 4162743, 1781694954)
  | 14 => (84900, 7929400, 2586100, 886462900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_16 : checkProfileFor 0 true 16 11 1 ivs_Hi_11_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_16) (mask := mask_Hi_11_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_229.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_261.symm | inr hi => subst hi; exact hyWU_284.symm)
    (by intro i hi; unfold mask_Hi_11_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_16_4.symm | inr hi => subst hi; exact hst_Hi_11_1_16_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_17_6 : statsWU 238 71 37 = (271062, 36919932, 12489498, 5994084138) := by decide +kernel
private theorem hst_Hi_11_1_17_10 : statsWU 229 61 33 = (197904, 25596080, 7851184, 3983177600) := by decide +kernel
private theorem hst_Hi_11_1_17_16 : statsWU 229 62 33 = (203776, 26403584, 8215248, 4110950144) := by decide +kernel
private def ivs_Hi_11_1_17 : List AQInterval := [⟨10,206,2,2201796,2767059,22538602851,22374969376,0⟩,⟨10,211,2,2767060,3253378,8747605560,8588697576,0⟩,⟨16,216,2,3253379,3693269,0,0,0⟩,⟨6,228,2,3693270,4224267,17502986195,17294373017,0⟩,⟨6,234,2,4224268,4762435,0,0,0⟩,⟨6,240,2,4762436,4770000,0,0,0⟩]
private def mask_Hi_11_1_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271062, 36919932, 12489498, 5994084138)
  | 10 => (197904, 25596080, 7851184, 3983177600)
  | 16 => (203776, 26403584, 8215248, 4110950144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_17 : checkProfileFor 0 true 17 11 1 ivs_Hi_11_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_17) (mask := mask_Hi_11_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Hi_11_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_17_10.symm | inr hi => subst hi; exact hst_Hi_11_1_17_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_18_6 : statsWU 237 71 37 = (269730, 36602916, 12426672, 5918634330) := by decide +kernel
private theorem hst_Hi_11_1_18_10 : statsWU 228 61 33 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Hi_11_1_18_15 : statsWU 228 64 33 = (214533, 27790554, 8921264, 4313187054) := by decide +kernel
private def ivs_Hi_11_1_18 : List AQInterval := [⟨10,208,2,2332867,2948867,18074602851,17912150848,0⟩,⟨10,213,2,2948868,3417952,4283605560,4125879048,0⟩,⟨15,218,2,3417953,3896736,1183082613,1017066741,0⟩,⟨6,230,2,3896737,4403571,11508986195,11301959429,0⟩,⟨6,236,2,4403572,4770000,0,0,0⟩]
private def mask_Hi_11_1_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269730, 36602916, 12426672, 5918634330)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 15 => (214533, 27790554, 8921264, 4313187054)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_18 : checkProfileFor 0 true 18 11 1 ivs_Hi_11_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_18) (mask := mask_Hi_11_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Hi_11_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_18_10.symm | inr hi => subst hi; exact hst_Hi_11_1_18_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_19_6 : statsWU 236 71 37 = (268398, 36287232, 12363846, 5843817222) := by decide +kernel
private theorem hst_Hi_11_1_19_10 : statsWU 227 61 33 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Hi_11_1_19_15 : statsWU 227 64 33 = (213444, 27542262, 8874976, 4256576478) := by decide +kernel
private def ivs_Hi_11_1_19 : List AQInterval := [⟨10,209,2,2463938,2999160,18470600148,18306970246,0⟩,⟨10,213,2,2999161,3412005,4283605560,4125879048,0⟩,⟨15,218,2,3412006,3890031,1183082613,1017066741,0⟩,⟨6,230,2,3890032,4396293,11507486195,11300459826,0⟩,⟨6,236,2,4396294,4770000,0,0,0⟩]
private def mask_Hi_11_1_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268398, 36287232, 12363846, 5843817222)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (213444, 27542262, 8874976, 4256576478)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_19 : checkProfileFor 0 true 19 11 1 ivs_Hi_11_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_19) (mask := mask_Hi_11_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Hi_11_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_19_10.symm | inr hi => subst hi; exact hst_Hi_11_1_19_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_20_6 : statsWU 235 71 37 = (267066, 35972880, 12301020, 5769630150) := by decide +kernel
private theorem hst_Hi_11_1_20_10 : statsWU 226 61 33 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Hi_11_1_20_16 : statsWU 226 62 33 = (200704, 25703168, 8088768, 3951253248) := by decide +kernel
private def ivs_Hi_11_1_20 : List AQInterval := [⟨10,211,2,2595009,3172308,14006600148,13844151718,0⟩,⟨16,215,2,3172309,3582911,3554596866,3393611778,0⟩,⟨6,226,2,3582912,4007137,23466986195,23256794545,0⟩,⟨6,231,2,4007138,4512321,4673489630,4469635688,0⟩,⟨6,237,2,4512322,4770000,0,0,0⟩]
private def mask_Hi_11_1_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267066, 35972880, 12301020, 5769630150)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200704, 25703168, 8088768, 3951253248)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_20 : checkProfileFor 0 true 20 11 1 ivs_Hi_11_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_20) (mask := mask_Hi_11_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Hi_11_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_20_10.symm | inr hi => subst hi; exact hst_Hi_11_1_20_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_21_6 : statsWU 234 71 37 = (265734, 35659860, 12238194, 5696070450) := by decide +kernel
private theorem hst_Hi_11_1_21_10 : statsWU 225 61 33 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Hi_11_1_21_16 : statsWU 225 62 33 = (199680, 25471744, 8046608, 3898951424) := by decide +kernel
private def ivs_Hi_11_1_21 : List AQInterval := [⟨10,212,2,2726080,3287051,9142102851,8982014983,0⟩,⟨16,217,2,3287052,3728314,0,0,0⟩,⟨6,228,2,3728315,4193814,17472986195,17264380957,0⟩,⟨6,233,2,4193815,4669891,0,0,0⟩,⟨6,239,2,4669892,4770000,0,0,0⟩]
private def mask_Hi_11_1_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265734, 35659860, 12238194, 5696070450)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 16 => (199680, 25471744, 8046608, 3898951424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_21 : checkProfileFor 0 true 21 11 1 ivs_Hi_11_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_21) (mask := mask_Hi_11_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Hi_11_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_21_10.symm | inr hi => subst hi; exact hst_Hi_11_1_21_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_22_6 : statsWU 233 71 37 = (264402, 35348172, 12175368, 5623135458) := by decide +kernel
private theorem hst_Hi_11_1_22_10 : statsWU 224 61 33 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Hi_11_1_22_15 : statsWU 224 64 33 = (210177, 26803920, 8736112, 4089709008) := by decide +kernel
private def ivs_Hi_11_1_22 : List AQInterval := [⟨10,214,2,2857151,3380874,9923597451,9761158946,0⟩,⟨15,218,2,3380875,3812554,7159076806,6989173907,0⟩,⟨6,229,2,3812555,4314312,10652489630,10447053246,0⟩,⟨6,235,2,4314313,4770000,0,0,0⟩]
private def mask_Hi_11_1_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264402, 35348172, 12175368, 5623135458)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (210177, 26803920, 8736112, 4089709008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_22 : checkProfileFor 0 true 22 11 1 ivs_Hi_11_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_22) (mask := mask_Hi_11_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Hi_11_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_22_10.symm | inr hi => subst hi; exact hst_Hi_11_1_22_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_23_6 : statsWU 232 71 37 = (263070, 35037816, 12112542, 5550822510) := by decide +kernel
private theorem hst_Hi_11_1_23_10 : statsWU 223 61 33 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Hi_11_1_23_15 : statsWU 223 64 33 = (209088, 26559984, 8689824, 4035067344) := by decide +kernel
private def ivs_Hi_11_1_23 : List AQInterval := [⟨10,215,2,2988222,3493773,5063600148,4903518632,0⟩,⟨15,219,2,3493774,3922067,1717079706,1549768423,0⟩,⟨6,230,2,3922068,4367394,11456486195,11249473324,0⟩,⟨6,235,2,4367395,4770000,0,0,0⟩]
private def mask_Hi_11_1_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263070, 35037816, 12112542, 5550822510)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 15 => (209088, 26559984, 8689824, 4035067344)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_23 : checkProfileFor 0 true 23 11 1 ivs_Hi_11_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_23) (mask := mask_Hi_11_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_209.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Hi_11_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_1_23_10.symm | inr hi => subst hi; exact hst_Hi_11_1_23_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_24_6 : statsWU 231 71 37 = (261738, 34728792, 12049716, 5479128942) := by decide +kernel
private theorem hst_Hi_11_1_24_16 : statsWU 222 62 33 = (196608, 24783616, 7920128, 3744808704) := by decide +kernel
private def ivs_Hi_11_1_24 : List AQInterval := [⟨16,217,2,3119293,3663374,4408091326,4244680965,0⟩,⟨6,227,2,3663375,4108766,16577489630,16370485096,0⟩,⟨6,232,2,4108767,4542823,5462486195,5257059736,0⟩,⟨6,238,2,4542824,4770000,0,0,0⟩]
private def mask_Hi_11_1_24 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261738, 34728792, 12049716, 5479128942)
  | 16 => (196608, 24783616, 7920128, 3744808704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_24 : checkProfileFor 0 true 24 11 1 ivs_Hi_11_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_24) (mask := mask_Hi_11_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Hi_11_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_24_6.symm | inr hi => subst hi; exact hst_Hi_11_1_24_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_25_6 : statsWU 230 71 37 = (260406, 34421100, 11986890, 5408052090) := by decide +kernel
private theorem hst_Hi_11_1_25_16 : statsWU 221 62 33 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private def ivs_Hi_11_1_25 : List AQInterval := [⟨16,218,2,3250364,3759758,0,0,0⟩,⟨6,228,2,3759759,4164552,17322986195,17114420657,0⟩,⟨6,233,2,4164553,4641576,0,0,0⟩,⟨6,239,2,4641577,4770000,0,0,0⟩]
private def mask_Hi_11_1_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260406, 34421100, 11986890, 5408052090)
  | 16 => (195584, 24556288, 7877968, 3694341888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_25 : checkProfileFor 0 true 25 11 1 ivs_Hi_11_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_25) (mask := mask_Hi_11_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Hi_11_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_25_6.symm | inr hi => subst hi; exact hst_Hi_11_1_25_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_26_6 : statsWU 229 71 37 = (259074, 34114740, 11924064, 5337589290) := by decide +kernel
private theorem hst_Hi_11_1_26_16 : statsWU 220 62 33 = (194560, 24329984, 7835808, 3644328704) := by decide +kernel
private def ivs_Hi_11_1_26 : List AQInterval := [⟨16,220,2,3381435,3855041,194588566,31197658,0⟩,⟨6,229,2,3855042,4284518,10541489630,10336082624,0⟩,⟨6,235,2,4284519,4759218,251482770,46075764,0⟩,⟨6,240,2,4759219,4770000,0,0,0⟩]
private def mask_Hi_11_1_26 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259074, 34114740, 11924064, 5337589290)
  | 16 => (194560, 24329984, 7835808, 3644328704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_26 : checkProfileFor 0 true 26 11 1 ivs_Hi_11_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_26) (mask := mask_Hi_11_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_202.symm)
    (by intro i hi; unfold mask_Hi_11_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_26_6.symm | inr hi => subst hi; exact hst_Hi_11_1_26_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_27_6 : statsWU 228 71 37 = (257742, 33809712, 11861238, 5267737878) := by decide +kernel
private theorem hst_Hi_11_1_27_15 : statsWU 219 64 33 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private def ivs_Hi_11_1_27 : List AQInterval := [⟨15,221,2,3512506,4000151,2656073914,2486214685,0⟩,⟨6,231,2,4000152,4461972,4547489630,4343669036,0⟩,⟨6,236,2,4461973,4770000,0,0,0⟩]
private def mask_Hi_11_1_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_11_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257742, 33809712, 11861238, 5267737878)
  | 15 => (204732, 25595130, 8504672, 3821346738)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_27 : checkProfileFor 0 true 27 11 1 ivs_Hi_11_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_27) (mask := mask_Hi_11_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_189.symm)
    (by intro i hi; unfold mask_Hi_11_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_27_6.symm | inr hi => subst hi; exact hst_Hi_11_1_27_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_28_6 : statsWU 227 71 37 = (256410, 33506016, 11798412, 5198495190) := by decide +kernel
private theorem hst_Hi_11_1_28_17 : statsWU 218 65 33 = (209253, 26104078, 8823034, 3882465202) := by decide +kernel
private def ivs_Hi_11_1_28 : List AQInterval := [⟨17,223,2,3643577,4172949,1585065325,1412079721,0⟩,⟨6,233,2,4172950,4618962,0,0,0⟩,⟨6,238,2,4618963,4770000,0,0,0⟩]
private def mask_Hi_11_1_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_11_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256410, 33506016, 11798412, 5198495190)
  | 17 => (209253, 26104078, 8823034, 3882465202)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_28 : checkProfileFor 0 true 28 11 1 ivs_Hi_11_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_28) (mask := mask_Hi_11_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_152.symm | inr hi => subst hi; exact hyWU_183.symm)
    (by intro i hi; unfold mask_Hi_11_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_1_28_6.symm | inr hi => subst hi; exact hst_Hi_11_1_28_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_29_6 : statsWU 226 71 37 = (255078, 33203652, 11735586, 5129858562) := by decide +kernel
private def ivs_Hi_11_1_29 : List AQInterval := [⟨6,231,2,3774648,4382316,11819482770,11611014100,0⟩,⟨6,236,2,4382317,4770000,0,0,0⟩]
private def mask_Hi_11_1_29 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255078, 33203652, 11735586, 5129858562)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_29 : checkProfileFor 0 true 29 11 1 ivs_Hi_11_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_29) (mask := mask_Hi_11_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Hi_11_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_1_29_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_30_6 : statsWU 225 71 37 = (253746, 32902620, 11672760, 5061825330) := by decide +kernel
private def ivs_Hi_11_1_30 : List AQInterval := [⟨6,232,2,3905719,4427910,12398479356,12188502086,0⟩,⟨6,236,2,4427911,4770000,0,0,0⟩]
private def mask_Hi_11_1_30 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253746, 32902620, 11672760, 5061825330)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_30 : checkProfileFor 0 true 30 11 1 ivs_Hi_11_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_30) (mask := mask_Hi_11_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Hi_11_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_1_30_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_31_6 : statsWU 224 71 37 = (252414, 32602920, 11609934, 4994392830) := by decide +kernel
private def ivs_Hi_11_1_31 : List AQInterval := [⟨6,234,2,4036790,4600700,6404479356,6196088498,0⟩,⟨6,238,2,4600701,4770000,0,0,0⟩]
private def mask_Hi_11_1_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252414, 32602920, 11609934, 4994392830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_31 : checkProfileFor 0 true 31 11 1 ivs_Hi_11_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_31) (mask := mask_Hi_11_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Hi_11_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_1_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_32_6 : statsWU 223 71 37 = (251082, 32304552, 11547108, 4927558398) := by decide +kernel
private def ivs_Hi_11_1_32 : List AQInterval := [⟨6,235,2,4167861,4712399,0,0,0⟩,⟨6,240,2,4712400,4770000,0,0,0⟩]
private def mask_Hi_11_1_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251082, 32304552, 11547108, 4927558398)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_32 : checkProfileFor 0 true 32 11 1 ivs_Hi_11_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_32) (mask := mask_Hi_11_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Hi_11_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_1_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_33_6 : statsWU 222 71 37 = (249750, 32007516, 11484282, 4861319370) := by decide +kernel
private def ivs_Hi_11_1_33 : List AQInterval := [⟨6,237,2,4298932,4770000,917475954,709186728,0⟩]
private def mask_Hi_11_1_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249750, 32007516, 11484282, 4861319370)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_33 : checkProfileFor 0 true 33 11 1 ivs_Hi_11_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_33) (mask := mask_Hi_11_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Hi_11_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_1_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_1_34_6 : statsWU 221 71 37 = (248418, 31711812, 11421456, 4795673082) := by decide +kernel
private def ivs_Hi_11_1_34 : List AQInterval := [⟨6,239,2,4430003,4770000,0,0,0⟩]
private def mask_Hi_11_1_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248418, 31711812, 11421456, 4795673082)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_1_34 : checkProfileFor 0 true 34 11 1 ivs_Hi_11_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_1) (ySt := yStLit) (pSt := pSt_Hi_11_1_34) (mask := mask_Hi_11_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_152.symm)
    (by intro i hi; unfold mask_Hi_11_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_1_34_6.symm)
    (by decide +kernel)

theorem groupHi_11_1_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 11 1 ivs = true := by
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
  | 10 => exact ⟨ivs_Hi_11_1_10, hpr_Hi_11_1_10⟩
  | 11 => exact ⟨ivs_Hi_11_1_11, hpr_Hi_11_1_11⟩
  | 12 => exact ⟨ivs_Hi_11_1_12, hpr_Hi_11_1_12⟩
  | 13 => exact ⟨ivs_Hi_11_1_13, hpr_Hi_11_1_13⟩
  | 14 => exact ⟨ivs_Hi_11_1_14, hpr_Hi_11_1_14⟩
  | 15 => exact ⟨ivs_Hi_11_1_15, hpr_Hi_11_1_15⟩
  | 16 => exact ⟨ivs_Hi_11_1_16, hpr_Hi_11_1_16⟩
  | 17 => exact ⟨ivs_Hi_11_1_17, hpr_Hi_11_1_17⟩
  | 18 => exact ⟨ivs_Hi_11_1_18, hpr_Hi_11_1_18⟩
  | 19 => exact ⟨ivs_Hi_11_1_19, hpr_Hi_11_1_19⟩
  | 20 => exact ⟨ivs_Hi_11_1_20, hpr_Hi_11_1_20⟩
  | 21 => exact ⟨ivs_Hi_11_1_21, hpr_Hi_11_1_21⟩
  | 22 => exact ⟨ivs_Hi_11_1_22, hpr_Hi_11_1_22⟩
  | 23 => exact ⟨ivs_Hi_11_1_23, hpr_Hi_11_1_23⟩
  | 24 => exact ⟨ivs_Hi_11_1_24, hpr_Hi_11_1_24⟩
  | 25 => exact ⟨ivs_Hi_11_1_25, hpr_Hi_11_1_25⟩
  | 26 => exact ⟨ivs_Hi_11_1_26, hpr_Hi_11_1_26⟩
  | 27 => exact ⟨ivs_Hi_11_1_27, hpr_Hi_11_1_27⟩
  | 28 => exact ⟨ivs_Hi_11_1_28, hpr_Hi_11_1_28⟩
  | 29 => exact ⟨ivs_Hi_11_1_29, hpr_Hi_11_1_29⟩
  | 30 => exact ⟨ivs_Hi_11_1_30, hpr_Hi_11_1_30⟩
  | 31 => exact ⟨ivs_Hi_11_1_31, hpr_Hi_11_1_31⟩
  | 32 => exact ⟨ivs_Hi_11_1_32, hpr_Hi_11_1_32⟩
  | 33 => exact ⟨ivs_Hi_11_1_33, hpr_Hi_11_1_33⟩
  | 34 => exact ⟨ivs_Hi_11_1_34, hpr_Hi_11_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_10_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB185, yT185)
  | 3 => (yB223, yT223)
  | 4 => (yB256, yT256)
  | 6 => (yB145, yT145)
  | 8 => (yB280, yT280)
  | 10 => (yB203, yT203)
  | 15 => (yB184, yT184)
  | 16 => (yB196, yT196)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_10_2_8_0 : statsWU 222 65 31 = (213360, 27045200, 8992192, 4093356960) := by decide +kernel
private theorem hst_Up_10_2_8_3 : statsWU 208 59 31 = (166935, 19751495, 6394215, 2798076275) := by decide +kernel
private theorem hst_Up_10_2_8_4 : statsWU 202 53 27 = (133434, 15197238, 4597236, 2085633648) := by decide +kernel
private theorem hst_Up_10_2_8_8 : statsWU 187 48 23 = (102336, 10763948, 3190728, 1366858324) := by decide +kernel
private def ivs_Up_10_2_8 : List AQInterval := [⟨0,191,3,1023358,1444598,17513398465,17269953698,0⟩,⟨0,193,3,1444599,1673165,0,0,0⟩,⟨8,162,2,1673166,2102317,5293297609,5211547369,0⟩,⟨4,177,2,2102318,2511834,8981741766,8876845632,0⟩,⟨4,182,2,2511835,2948964,0,0,0⟩,⟨3,191,2,2948965,3411997,3157188230,3032579855,0⟩,⟨0,169,0,3411998,4770000,0,0,0⟩]
private def mask_Up_10_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213360, 27045200, 8992192, 4093356960)
  | 3 => (166935, 19751495, 6394215, 2798076275)
  | 4 => (133434, 15197238, 4597236, 2085633648)
  | 8 => (102336, 10763948, 3190728, 1366858324)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_8 : checkProfileFor 3301 true 8 10 2 ivs_Up_10_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_8) (mask := mask_Up_10_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Up_10_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_8_4.symm | inr hi => subst hi; exact hst_Up_10_2_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_9_0 : statsWU 221 65 31 = (212240, 26796560, 8943888, 4038158880) := by decide +kernel
private theorem hst_Up_10_2_9_3 : statsWU 207 59 31 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Up_10_2_9_4 : statsWU 201 53 27 = (132678, 15044526, 4570650, 2054785824) := by decide +kernel
private theorem hst_Up_10_2_9_8 : statsWU 186 48 23 = (101712, 10647260, 3170876, 1345037668) := by decide +kernel
private def ivs_Up_10_2_9 : List AQInterval := [⟨0,194,3,1154429,1614826,10793398465,10551732258,0⟩,⟨0,196,3,1614827,1786568,0,0,0⟩,⟨8,163,2,1786569,2152435,5480795862,5398302438,0⟩,⟨4,178,2,2152436,2621925,5296243845,5193148503,0⟩,⟨4,183,2,2621926,2998241,0,0,0⟩,⟨3,191,2,2998242,3402323,3157188230,3032579855,0⟩,⟨0,206,2,3402324,3925498,18902614442,18744544922,0⟩,⟨0,170,0,3925499,4770000,0,0,0⟩]
private def mask_Up_10_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212240, 26796560, 8943888, 4038158880)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132678, 15044526, 4570650, 2054785824)
  | 8 => (101712, 10647260, 3170876, 1345037668)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_9 : checkProfileFor 3301 true 9 10 2 ivs_Up_10_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_9) (mask := mask_Up_10_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Up_10_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_9_4.symm | inr hi => subst hi; exact hst_Up_10_2_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_10_0 : statsWU 220 65 31 = (211120, 26549040, 8895584, 3983456960) := by decide +kernel
private theorem hst_Up_10_2_10_3 : statsWU 206 59 31 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Up_10_2_10_4 : statsWU 200 53 27 = (131922, 14892570, 4544064, 2024242668) := by decide +kernel
private theorem hst_Up_10_2_10_8 : statsWU 185 48 23 = (101088, 10531196, 3151024, 1323449764) := by decide +kernel
private def ivs_Up_10_2_10 : List AQInterval := [⟨0,196,3,1285500,1746933,3786902641,3548748693,0⟩,⟨8,162,2,1746934,2086948,5293297609,5211547369,0⟩,⟨4,177,2,2086949,2494883,8981741766,8876845632,0⟩,⟨4,181,2,2494884,2846636,2177741766,2074646424,0⟩,⟨3,190,2,2846637,3269237,7837185770,7710362135,0⟩,⟨0,204,2,3269238,3763020,17384620150,17229218470,0⟩,⟨0,169,0,3763021,4770000,0,0,0⟩]
private def mask_Up_10_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211120, 26549040, 8895584, 3983456960)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131922, 14892570, 4544064, 2024242668)
  | 8 => (101088, 10531196, 3151024, 1323449764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_10 : checkProfileFor 3301 true 10 10 2 ivs_Up_10_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_10) (mask := mask_Up_10_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Up_10_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_10_4.symm | inr hi => subst hi; exact hst_Up_10_2_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_11_0 : statsWU 219 65 31 = (210000, 26302640, 8847280, 3929248960) := by decide +kernel
private theorem hst_Up_10_2_11_3 : statsWU 205 59 31 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Up_10_2_11_4 : statsWU 199 53 27 = (131166, 14741370, 4517478, 1994002668) := by decide +kernel
private theorem hst_Up_10_2_11_8 : statsWU 184 48 23 = (100464, 10415756, 3131172, 1302093364) := by decide +kernel
private def ivs_Up_10_2_11 : List AQInterval := [⟨0,198,3,1416571,1781022,4139394310,3897839660,0⟩,⟨8,163,2,1781023,2136900,5480795862,5398302438,0⟩,⟨4,178,2,2136901,2544935,9274239693,9168443163,0⟩,⟨4,182,2,2544936,2923769,0,0,0⟩,⟨3,191,2,2923770,3383348,3157188230,3032579855,0⟩,⟨0,206,2,3383349,3874055,18902614442,18744544922,0⟩,⟨0,168,0,3874056,4770000,0,0,0⟩]
private def mask_Up_10_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210000, 26302640, 8847280, 3929248960)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (131166, 14741370, 4517478, 1994002668)
  | 8 => (100464, 10415756, 3131172, 1302093364)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_11 : checkProfileFor 3301 true 11 10 2 ivs_Up_10_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_11) (mask := mask_Up_10_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Up_10_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_11_4.symm | inr hi => subst hi; exact hst_Up_10_2_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_12_0 : statsWU 218 65 31 = (208880, 26057360, 8798976, 3875532640) := by decide +kernel
private theorem hst_Up_10_2_12_3 : statsWU 204 59 31 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Up_10_2_12_4 : statsWU 198 53 27 = (130410, 14590926, 4490892, 1964064312) := by decide +kernel
private def ivs_Up_10_2_12 : List AQInterval := [⟨0,200,3,1547642,1843618,0,0,0⟩,⟨4,174,2,1843619,2222520,12100243845,11995347711,0⟩,⟨4,178,2,2222521,2596486,5296243845,5193148503,0⟩,⟨4,183,2,2596487,2973423,0,0,0⟩,⟨3,191,2,2973424,3374047,3157188230,3032579855,0⟩,⟨0,205,2,3374048,3800390,18136117291,17979381691,0⟩,⟨0,210,2,3800391,4316786,2264620150,2113220230,0⟩,⟨0,169,0,4316787,4770000,0,0,0⟩]
private def mask_Up_10_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208880, 26057360, 8798976, 3875532640)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130410, 14590926, 4490892, 1964064312)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_12 : checkProfileFor 3301 true 12 10 2 ivs_Up_10_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_12) (mask := mask_Up_10_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_12_3.symm | inr hi => subst hi; exact hst_Up_10_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_13_0 : statsWU 217 65 31 = (207760, 25813200, 8750672, 3822305760) := by decide +kernel
private theorem hst_Up_10_2_13_3 : statsWU 203 59 31 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Up_10_2_13_4 : statsWU 197 53 27 = (129654, 14441238, 4464306, 1934426088) := by decide +kernel
private theorem hst_Up_10_2_13_8 : statsWU 182 48 23 = (99216, 10186748, 3091468, 1260070084) := by decide +kernel
private def ivs_Up_10_2_13 : List AQInterval := [⟨0,203,3,1678713,1848715,0,0,0⟩,⟨8,164,2,1848716,2235971,2485297609,2404290553,0⟩,⟨4,179,2,2235972,2649425,5579741766,5475746028,0⟩,⟨4,183,2,2649426,2965362,0,0,0⟩,⟨3,191,2,2965363,3364567,3157188230,3032579855,0⟩,⟨0,205,2,3364568,3789548,18136117291,17979381691,0⟩,⟨0,210,2,3789549,4307353,2264620150,2113220230,0⟩,⟨0,169,0,4307354,4770000,0,0,0⟩]
private def mask_Up_10_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207760, 25813200, 8750672, 3822305760)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129654, 14441238, 4464306, 1934426088)
  | 8 => (99216, 10186748, 3091468, 1260070084)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_13 : checkProfileFor 3301 true 13 10 2 ivs_Up_10_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_13) (mask := mask_Up_10_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Up_10_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_13_4.symm | inr hi => subst hi; exact hst_Up_10_2_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_14_0 : statsWU 216 65 31 = (206640, 25570160, 8702368, 3769566080) := by decide +kernel
private theorem hst_Up_10_2_14_3 : statsWU 202 59 31 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Up_10_2_14_4 : statsWU 196 53 27 = (128898, 14292306, 4437720, 1905086484) := by decide +kernel
private theorem hst_Up_10_2_14_8 : statsWU 181 48 23 = (98592, 10073180, 3071616, 1239400708) := by decide +kernel
private def ivs_Up_10_2_14 : List AQInterval := [⟨8,165,2,1809784,2283563,2671295862,2589546019,0⟩,⟨4,179,2,2283564,2641425,5579741766,5475746028,0⟩,⟨4,183,2,2641426,2956590,0,0,0⟩,⟨3,191,2,2956591,3354502,3157188230,3032579855,0⟩,⟨0,205,2,3354503,3778819,18136117291,17979381691,0⟩,⟨0,210,2,3778820,4297898,2264620150,2113220230,0⟩,⟨0,192,1,4297899,4770000,91577807932,91477319292,0⟩]
private def mask_Up_10_2_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206640, 25570160, 8702368, 3769566080)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128898, 14292306, 4437720, 1905086484)
  | 8 => (98592, 10073180, 3071616, 1239400708)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_14 : checkProfileFor 3301 true 14 10 2 ivs_Up_10_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_14) (mask := mask_Up_10_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_256.symm | inr hi => subst hi; exact hyWU_280.symm)
    (by intro i hi; unfold mask_Up_10_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_14_4.symm | inr hi => subst hi; exact hst_Up_10_2_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_15_0 : statsWU 215 65 31 = (205520, 25328240, 8654064, 3717311360) := by decide +kernel
private theorem hst_Up_10_2_15_3 : statsWU 201 59 31 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Up_10_2_15_4 : statsWU 195 53 27 = (128142, 14144130, 4411134, 1876043988) := by decide +kernel
private def ivs_Up_10_2_15 : List AQInterval := [⟨4,178,2,1940855,2430320,13237235566,13128751743,0⟩,⟨4,181,2,2430321,2805318,2177741766,2074646424,0⟩,⟨3,189,2,2805319,3160232,7340688230,7214972622,0⟩,⟨3,193,2,3160233,3506267,0,0,0⟩,⟨0,207,2,3506268,3970402,13096117291,12940715611,0⟩,⟨0,212,2,3970403,4439683,0,0,0⟩,⟨0,192,1,4439684,4770000,86998309359,86899599279,0⟩]
private def mask_Up_10_2_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205520, 25328240, 8654064, 3717311360)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (128142, 14144130, 4411134, 1876043988)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_15 : checkProfileFor 3301 true 15 10 2 ivs_Up_10_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_15) (mask := mask_Up_10_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_15_3.symm | inr hi => subst hi; exact hst_Up_10_2_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_16_0 : statsWU 214 65 31 = (204400, 25087440, 8605760, 3665539360) := by decide +kernel
private theorem hst_Up_10_2_16_3 : statsWU 200 59 31 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Up_10_2_16_4 : statsWU 194 53 27 = (127386, 13996710, 4384548, 1847297088) := by decide +kernel
private def ivs_Up_10_2_16 : List AQInterval := [⟨4,179,2,2071926,2556007,9545737626,9439048640,0⟩,⟨4,182,2,2556008,2881921,0,0,0⟩,⟨3,190,2,2881922,3271615,2674190698,2550689953,0⟩,⟨3,195,2,3271616,3615415,0,0,0⟩,⟨0,208,2,3615416,4090303,7304620150,7151886310,0⟩,⟨0,214,2,4090304,4556799,0,0,0⟩,⟨0,193,1,4556800,4770000,83638309359,83540488559,0⟩]
private def mask_Up_10_2_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204400, 25087440, 8605760, 3665539360)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127386, 13996710, 4384548, 1847297088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_16 : checkProfileFor 3301 true 16 10 2 ivs_Up_10_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_16) (mask := mask_Up_10_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_16_3.symm | inr hi => subst hi; exact hst_Up_10_2_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_17_0 : statsWU 213 65 31 = (203280, 24847760, 8557456, 3614247840) := by decide +kernel
private theorem hst_Up_10_2_17_3 : statsWU 199 59 31 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Up_10_2_17_4 : statsWU 193 53 27 = (126630, 13850046, 4357962, 1818844272) := by decide +kernel
private def ivs_Up_10_2_17 : List AQInterval := [⟨4,180,2,2202997,2672212,5857239693,5752347529,0⟩,⟨4,184,2,2672213,2984496,0,0,0⟩,⟨3,191,2,2984497,3325198,3151188230,3026581443,0⟩,⟨0,205,2,3325199,3744012,18130117291,17973383279,0⟩,⟨0,210,2,3744013,4201260,8821114442,8665713159,0⟩,⟨0,215,2,4201261,4607197,0,0,0⟩,⟨0,220,2,4607198,4770000,0,0,0⟩]
private def mask_Up_10_2_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203280, 24847760, 8557456, 3614247840)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126630, 13850046, 4357962, 1818844272)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_17 : checkProfileFor 3301 true 17 10 2 ivs_Up_10_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_17) (mask := mask_Up_10_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_17_3.symm | inr hi => subst hi; exact hst_Up_10_2_17_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_18_0 : statsWU 212 65 31 = (202160, 24609200, 8509152, 3563434560) := by decide +kernel
private theorem hst_Up_10_2_18_3 : statsWU 198 59 31 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Up_10_2_18_4 : statsWU 192 53 27 = (125874, 13704138, 4331376, 1790684028) := by decide +kernel
private def ivs_Up_10_2_18 : List AQInterval := [⟨4,182,2,2334068,2833557,2455239693,2351247925,0⟩,⟨3,190,2,2833558,3189575,7784685770,7657876030,0⟩,⟨3,194,2,3189576,3538588,0,0,0⟩,⟨0,207,2,3538589,3939098,13090117291,12934717199,0⟩,⟨0,212,2,3939099,4376281,3781114442,3627047079,0⟩,⟨0,217,2,4376282,4704699,0,0,0⟩,⟨0,221,2,4704700,4770000,0,0,0⟩]
private def mask_Up_10_2_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202160, 24609200, 8509152, 3563434560)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125874, 13704138, 4331376, 1790684028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_18 : checkProfileFor 3301 true 18 10 2 ivs_Up_10_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_18) (mask := mask_Up_10_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_18_3.symm | inr hi => subst hi; exact hst_Up_10_2_18_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_19_0 : statsWU 211 65 31 = (201040, 24371760, 8460848, 3513097280) := by decide +kernel
private theorem hst_Up_10_2_19_3 : statsWU 197 59 31 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Up_10_2_19_4 : statsWU 191 53 27 = (125118, 13558986, 4304790, 1762814844) := by decide +kernel
private def ivs_Up_10_2_19 : List AQInterval := [⟨4,183,2,2465139,2873366,2719237626,2614355387,0⟩,⟨3,190,2,2873367,3240785,2659190698,2535693923,0⟩,⟨3,195,2,3240786,3585296,0,0,0⟩,⟨0,208,2,3585297,4058680,7303120150,7150386707,0⟩,⟨0,213,2,4058681,4466165,0,0,0⟩,⟨0,218,2,4466166,4742063,0,0,0⟩,⟨0,222,2,4742064,4770000,0,0,0⟩]
private def mask_Up_10_2_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201040, 24371760, 8460848, 3513097280)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (125118, 13558986, 4304790, 1762814844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_19 : checkProfileFor 3301 true 19 10 2 ivs_Up_10_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_19) (mask := mask_Up_10_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_19_3.symm | inr hi => subst hi; exact hst_Up_10_2_19_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_20_0 : statsWU 210 65 31 = (199920, 24135440, 8412544, 3463233760) := by decide +kernel
private theorem hst_Up_10_2_20_3 : statsWU 196 59 31 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Up_10_2_20_4 : statsWU 190 53 27 = (124362, 13414590, 4278204, 1735235208) := by decide +kernel
private def ivs_Up_10_2_20 : List AQInterval := [⟨4,185,2,2596210,3005496,0,0,0⟩,⟨3,192,2,3005497,3353205,3568185770,3442491997,0⟩,⟨0,205,2,3353206,3708253,18083617291,17926895586,0⟩,⟨0,209,2,3708254,4112270,8041117291,7887053501,0⟩,⟨0,214,2,4112271,4518571,0,0,0⟩,⟨0,219,2,4518572,4770000,0,0,0⟩]
private def mask_Up_10_2_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199920, 24135440, 8412544, 3463233760)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124362, 13414590, 4278204, 1735235208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_20 : checkProfileFor 3301 true 20 10 2 ivs_Up_10_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_20) (mask := mask_Up_10_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_20_3.symm | inr hi => subst hi; exact hst_Up_10_2_20_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_21_0 : statsWU 209 65 31 = (198800, 23900240, 8364240, 3413841760) := by decide +kernel
private theorem hst_Up_10_2_21_3 : statsWU 195 59 31 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private theorem hst_Up_10_2_21_4 : statsWU 189 53 27 = (123606, 13270950, 4251618, 1707943608) := by decide +kernel
private def ivs_Up_10_2_21 : List AQInterval := [⟨4,187,2,2727281,3070933,0,0,0⟩,⟨3,192,2,3070934,3381462,0,0,0⟩,⟨0,206,2,3381463,3762819,18776614442,18618578270,0⟩,⟨0,210,2,3762820,4161391,8770114442,8614726657,0⟩,⟨0,215,2,4161392,4568390,0,0,0⟩,⟨0,220,2,4568391,4770000,0,0,0⟩]
private def mask_Up_10_2_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198800, 23900240, 8364240, 3413841760)
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | 4 => (123606, 13270950, 4251618, 1707943608)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_21 : checkProfileFor 3301 true 21 10 2 ivs_Up_10_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_21) (mask := mask_Up_10_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_223.symm | inr hi => subst hi; exact hyWU_256.symm)
    (by intro i hi; unfold mask_Up_10_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_21_3.symm | inr hi => subst hi; exact hst_Up_10_2_21_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_22_0 : statsWU 208 65 31 = (197680, 23666160, 8315936, 3364919040) := by decide +kernel
private theorem hst_Up_10_2_22_3 : statsWU 194 59 31 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private def ivs_Up_10_2_22 : List AQInterval := [⟨3,193,2,2858352,3294266,8861678447,8731676430,0⟩,⟨3,195,2,3294267,3553688,0,0,0⟩,⟨0,208,2,3553689,3957187,13736614442,13579912190,0⟩,⟨0,212,2,3957188,4371634,0,0,0⟩,⟨0,217,2,4371635,4664978,0,0,0⟩,⟨0,221,2,4664979,4770000,0,0,0⟩]
private def mask_Up_10_2_22 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197680, 23666160, 8315936, 3364919040)
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_22 : checkProfileFor 3301 true 22 10 2 ivs_Up_10_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_22) (mask := mask_Up_10_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Up_10_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_22_0.symm | inr hi => subst hi; exact hst_Up_10_2_22_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_23_0 : statsWU 207 65 31 = (196560, 23433200, 8267632, 3316463360) := by decide +kernel
private theorem hst_Up_10_2_23_3 : statsWU 193 59 31 = (152985, 16947545, 5847840, 2234221925) := by decide +kernel
private def ivs_Up_10_2_23 : List AQInterval := [⟨3,194,2,2989423,3421518,4255180878,4127363155,0⟩,⟨0,206,2,3421519,3813349,12260620150,12106574622,0⟩,⟨0,211,2,3813350,4270084,2963617291,2810897346,0⟩,⟨0,216,2,4270085,4605389,0,0,0⟩,⟨0,220,2,4605390,4770000,0,0,0⟩]
private def mask_Up_10_2_23 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196560, 23433200, 8267632, 3316463360)
  | 3 => (152985, 16947545, 5847840, 2234221925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_23 : checkProfileFor 3301 true 23 10 2 ivs_Up_10_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_23) (mask := mask_Up_10_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Up_10_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_23_0.symm | inr hi => subst hi; exact hst_Up_10_2_23_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_24_0 : statsWU 206 65 31 = (195440, 23201360, 8219328, 3268472480) := by decide +kernel
private theorem hst_Up_10_2_24_3 : statsWU 192 59 31 = (152055, 16768055, 5811415, 2199580355) := by decide +kernel
private def ivs_Up_10_2_24 : List AQInterval := [⟨3,196,2,3120494,3580229,70180878,0,0⟩,⟨0,208,2,3580230,3935608,13615114442,13458444347,0⟩,⟨0,212,2,3935609,4318245,3656614442,3502580030,0⟩,⟨0,216,2,4318246,4594926,0,0,0⟩,⟨0,220,2,4594927,4767755,0,0,0⟩,⟨0,222,2,4767756,4770000,0,0,0⟩]
private def mask_Up_10_2_24 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195440, 23201360, 8219328, 3268472480)
  | 3 => (152055, 16768055, 5811415, 2199580355)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_24 : checkProfileFor 3301 true 24 10 2 ivs_Up_10_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_24) (mask := mask_Up_10_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Up_10_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_24_0.symm | inr hi => subst hi; exact hst_Up_10_2_24_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_25_0 : statsWU 205 65 31 = (194320, 22970640, 8171024, 3220944160) := by decide +kernel
private theorem hst_Up_10_2_25_3 : statsWU 191 59 31 = (151125, 16589495, 5774990, 2165296835) := by decide +kernel
private def ivs_Up_10_2_25 : List AQInterval := [⟨3,197,2,3251565,3607801,0,0,0⟩,⟨0,208,2,3607802,3994290,7178620150,7025919658,0⟩,⟨0,213,2,3994291,4406022,0,0,0⟩,⟨0,218,2,4406023,4678173,0,0,0⟩,⟨0,221,2,4678174,4770000,0,0,0⟩]
private def mask_Up_10_2_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194320, 22970640, 8171024, 3220944160)
  | 3 => (151125, 16589495, 5774990, 2165296835)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_25 : checkProfileFor 3301 true 25 10 2 ivs_Up_10_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_25) (mask := mask_Up_10_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Up_10_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_25_0.symm | inr hi => subst hi; exact hst_Up_10_2_25_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_26_0 : statsWU 204 65 31 = (193200, 22741040, 8122720, 3173876160) := by decide +kernel
private theorem hst_Up_10_2_26_3 : statsWU 190 59 31 = (150195, 16411865, 5738565, 2131369505) := by decide +kernel
private def ivs_Up_10_2_26 : List AQInterval := [⟨3,199,2,3382636,3634777,0,0,0⟩,⟨0,209,2,3634778,4049995,7808617291,7654615036,0⟩,⟨0,213,2,4049996,4395410,0,0,0⟩,⟨0,217,2,4395411,4622023,0,0,0⟩,⟨0,220,2,4622024,4740932,0,0,0⟩,⟨0,222,2,4740933,4770000,0,0,0⟩]
private def mask_Up_10_2_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193200, 22741040, 8122720, 3173876160)
  | 3 => (150195, 16411865, 5738565, 2131369505)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_26 : checkProfileFor 3301 true 26 10 2 ivs_Up_10_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_26) (mask := mask_Up_10_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_223.symm)
    (by intro i hi; unfold mask_Up_10_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_26_0.symm | inr hi => subst hi; exact hst_Up_10_2_26_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_27_6 : statsWU 228 72 36 = (264217, 34720578, 12327438, 5412765890) := by decide +kernel
private theorem hst_Up_10_2_27_10 : statsWU 219 62 32 = (193536, 24104704, 7793648, 3594767104) := by decide +kernel
private theorem hst_Up_10_2_27_15 : statsWU 219 65 32 = (210375, 26349796, 8871467, 3936277444) := by decide +kernel
private def ivs_Up_10_2_27 : List AQInterval := [⟨10,220,2,3513707,3948881,7871602851,7711851242,0⟩,⟨15,223,2,3948882,4351545,1834085526,1669053817,0⟩,⟨6,234,2,4351546,4770000,9621993075,9418197095,0⟩]
private def mask_Up_10_2_27 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_10_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264217, 34720578, 12327438, 5412765890)
  | 10 => (193536, 24104704, 7793648, 3594767104)
  | 15 => (210375, 26349796, 8871467, 3936277444)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_27 : checkProfileFor 3301 true 27 10 2 ivs_Up_10_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_27) (mask := mask_Up_10_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_10_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_2_27_10.symm | inr hi => subst hi; exact hst_Up_10_2_27_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_28_6 : statsWU 227 72 36 = (262848, 34408446, 12261948, 5341599794) := by decide +kernel
private theorem hst_Up_10_2_28_16 : statsWU 218 63 32 = (198000, 24607616, 8097232, 3655690192) := by decide +kernel
private def ivs_Up_10_2_28 : List AQInterval := [⟨16,221,2,3644778,4077261,5878096866,5716496825,0⟩,⟨6,231,2,4077262,4501325,22740989630,22532353823,0⟩,⟨6,236,2,4501326,4770000,3461493075,3259327574,0⟩]
private def mask_Up_10_2_28 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_10_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262848, 34408446, 12261948, 5341599794)
  | 16 => (198000, 24607616, 8097232, 3655690192)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_28 : checkProfileFor 3301 true 28 10 2 ivs_Up_10_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_28) (mask := mask_Up_10_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Up_10_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_28_6.symm | inr hi => subst hi; exact hst_Up_10_2_28_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_29_6 : statsWU 226 72 36 = (261479, 34097683, 12196458, 5271056593) := by decide +kernel
private theorem hst_Up_10_2_29_16 : statsWU 217 63 32 = (196944, 24377408, 8053056, 3605504848) := by decide +kernel
private def ivs_Up_10_2_29 : List AQInterval := [⟨16,223,2,3775849,4240681,1126096866,965754521,0⟩,⟨6,233,2,4240682,4694838,16580489630,16373484302,0⟩,⟨6,238,2,4694839,4770000,0,0,0⟩]
private def mask_Up_10_2_29 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_10_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261479, 34097683, 12196458, 5271056593)
  | 16 => (196944, 24377408, 8053056, 3605504848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_29 : checkProfileFor 3301 true 29 10 2 ivs_Up_10_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_29) (mask := mask_Up_10_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => subst hi; exact hyWU_196.symm)
    (by intro i hi; unfold mask_Up_10_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_29_6.symm | inr hi => subst hi; exact hst_Up_10_2_29_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_30_6 : statsWU 225 72 36 = (260110, 33788289, 12130968, 5201133549) := by decide +kernel
private theorem hst_Up_10_2_30_15 : statsWU 216 65 32 = (207009, 25616008, 8726168, 3776309416) := by decide +kernel
private def ivs_Up_10_2_30 : List AQInterval := [⟨15,224,2,3906920,4318493,8708576806,8538263806,0⟩,⟨6,234,2,4318494,4770000,9494493075,9290730840,0⟩]
private def mask_Up_10_2_30 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_10_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260110, 33788289, 12130968, 5201133549)
  | 15 => (207009, 25616008, 8726168, 3776309416)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_30 : checkProfileFor 3301 true 30 10 2 ivs_Up_10_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_30) (mask := mask_Up_10_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_145.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_10_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_2_30_6.symm | inr hi => subst hi; exact hst_Up_10_2_30_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_31_6 : statsWU 224 72 36 = (258741, 33480264, 12065478, 5131827924) := by decide +kernel
private def ivs_Up_10_2_31 : List AQInterval := [⟨6,232,2,4037991,4534001,23313986195,23103835039,0⟩,⟨6,236,2,4534002,4770000,3333993075,3131861319,0⟩]
private def mask_Up_10_2_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258741, 33480264, 12065478, 5131827924)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_31 : checkProfileFor 3301 true 31 10 2 ivs_Up_10_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_31) (mask := mask_Up_10_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Up_10_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_2_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_32_6 : statsWU 223 72 36 = (257372, 33173608, 11999988, 5063136980) := by decide +kernel
private def ivs_Up_10_2_32 : List AQInterval := [⟨6,233,2,4169062,4664841,16281989630,16075063305,0⟩,⟨6,238,2,4664842,4770000,0,0,0⟩]
private def mask_Up_10_2_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257372, 33173608, 11999988, 5063136980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_32 : checkProfileFor 3301 true 32 10 2 ivs_Up_10_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_32) (mask := mask_Up_10_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Up_10_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_2_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_33_6 : statsWU 222 72 36 = (256003, 32868321, 11934498, 4995057979) := by decide +kernel
private def ivs_Up_10_2_33 : List AQInterval := [⟨6,235,2,4300133,4770000,17838982770,17628920939,0⟩]
private def mask_Up_10_2_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256003, 32868321, 11934498, 4995057979)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_33 : checkProfileFor 3301 true 33 10 2 ivs_Up_10_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_33) (mask := mask_Up_10_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Up_10_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_2_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_2_34_6 : statsWU 221 72 36 = (254634, 32564403, 11869008, 4927588183) := by decide +kernel
private def ivs_Up_10_2_34 : List AQInterval := [⟨6,237,2,4431204,4770000,11678482770,11470051418,0⟩]
private def mask_Up_10_2_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254634, 32564403, 11869008, 4927588183)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_2_34 : checkProfileFor 3301 true 34 10 2 ivs_Up_10_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_2) (ySt := yStLit) (pSt := pSt_Up_10_2_34) (mask := mask_Up_10_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_145.symm)
    (by intro i hi; unfold mask_Up_10_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_2_34_6.symm)
    (by decide +kernel)

theorem groupUp_10_2_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 10 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Up_10_2_8, hpr_Up_10_2_8⟩
  | 9 => exact ⟨ivs_Up_10_2_9, hpr_Up_10_2_9⟩
  | 10 => exact ⟨ivs_Up_10_2_10, hpr_Up_10_2_10⟩
  | 11 => exact ⟨ivs_Up_10_2_11, hpr_Up_10_2_11⟩
  | 12 => exact ⟨ivs_Up_10_2_12, hpr_Up_10_2_12⟩
  | 13 => exact ⟨ivs_Up_10_2_13, hpr_Up_10_2_13⟩
  | 14 => exact ⟨ivs_Up_10_2_14, hpr_Up_10_2_14⟩
  | 15 => exact ⟨ivs_Up_10_2_15, hpr_Up_10_2_15⟩
  | 16 => exact ⟨ivs_Up_10_2_16, hpr_Up_10_2_16⟩
  | 17 => exact ⟨ivs_Up_10_2_17, hpr_Up_10_2_17⟩
  | 18 => exact ⟨ivs_Up_10_2_18, hpr_Up_10_2_18⟩
  | 19 => exact ⟨ivs_Up_10_2_19, hpr_Up_10_2_19⟩
  | 20 => exact ⟨ivs_Up_10_2_20, hpr_Up_10_2_20⟩
  | 21 => exact ⟨ivs_Up_10_2_21, hpr_Up_10_2_21⟩
  | 22 => exact ⟨ivs_Up_10_2_22, hpr_Up_10_2_22⟩
  | 23 => exact ⟨ivs_Up_10_2_23, hpr_Up_10_2_23⟩
  | 24 => exact ⟨ivs_Up_10_2_24, hpr_Up_10_2_24⟩
  | 25 => exact ⟨ivs_Up_10_2_25, hpr_Up_10_2_25⟩
  | 26 => exact ⟨ivs_Up_10_2_26, hpr_Up_10_2_26⟩
  | 27 => exact ⟨ivs_Up_10_2_27, hpr_Up_10_2_27⟩
  | 28 => exact ⟨ivs_Up_10_2_28, hpr_Up_10_2_28⟩
  | 29 => exact ⟨ivs_Up_10_2_29, hpr_Up_10_2_29⟩
  | 30 => exact ⟨ivs_Up_10_2_30, hpr_Up_10_2_30⟩
  | 31 => exact ⟨ivs_Up_10_2_31, hpr_Up_10_2_31⟩
  | 32 => exact ⟨ivs_Up_10_2_32, hpr_Up_10_2_32⟩
  | 33 => exact ⟨ivs_Up_10_2_33, hpr_Up_10_2_33⟩
  | 34 => exact ⟨ivs_Up_10_2_34, hpr_Up_10_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
