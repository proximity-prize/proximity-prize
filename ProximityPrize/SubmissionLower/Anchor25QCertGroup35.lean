import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_11_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB191, yT191)
  | 3 => (yB230, yT230)
  | 4 => (yB262, yT262)
  | 6 => (yB153, yT153)
  | 10 => (yB210, yT210)
  | 14 => (yB285, yT285)
  | 15 => (yB190, yT190)
  | 16 => (yB203, yT203)
  | 17 => (yB184, yT184)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_11_2_9_0 : statsWU 221 64 31 = (206720, 26051344, 8585088, 3923630192) := by decide +kernel
private theorem hst_Hi_11_2_9_3 : statsWU 207 58 31 = (161100, 18942375, 6068395, 2669450175) := by decide +kernel
private theorem hst_Hi_11_2_9_4 : statsWU 201 52 27 = (128304, 14518278, 4338828, 1981773378) := by decide +kernel
private def ivs_Hi_11_2_9 : List AQInterval := [⟨4,170,2,1153228,1789003,13405235566,13296707279,0⟩,⟨4,174,2,1789004,2195478,3199239693,3095051013,0⟩,⟨3,183,2,2195479,2620502,6194688230,6069275930,0⟩,⟨3,188,2,2620503,2999995,0,0,0⟩,⟨0,202,2,2999996,3444963,14078614442,13921821674,0⟩,⟨0,207,2,3444964,3917486,0,0,0⟩,⟨0,170,0,3917487,4770000,0,0,0⟩]
private def mask_Hi_11_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206720, 26051344, 8585088, 3923630192)
  | 3 => (161100, 18942375, 6068395, 2669450175)
  | 4 => (128304, 14518278, 4338828, 1981773378)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_9 : checkProfileFor 0 true 9 11 2 ivs_Hi_11_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_9) (mask := mask_Hi_11_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Hi_11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_9_3.symm | inr hi => subst hi; exact hst_Hi_11_2_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_10_0 : statsWU 220 64 31 = (205632, 25810896, 8538864, 3870491184) := by decide +kernel
private theorem hst_Hi_11_2_10_3 : statsWU 206 58 31 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Hi_11_2_10_4 : statsWU 200 52 27 = (127575, 14371749, 4313673, 1952321049) := by decide +kernel
private def ivs_Hi_11_2_10 : List AQInterval := [⟨4,171,2,1284299,1907163,9938737626,9831944626,0⟩,⟨4,176,2,1907164,2347162,0,0,0⟩,⟨3,185,2,2347163,2790062,2144688230,2020347830,0⟩,⟨0,200,2,2790063,3240019,18974614442,18816525866,0⟩,⟨0,205,2,3240020,3747296,3664117291,3511211947,0⟩,⟨0,189,1,3747297,4770000,92153807932,92053166844,0⟩]
private def mask_Hi_11_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205632, 25810896, 8538864, 3870491184)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127575, 14371749, 4313673, 1952321049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_10 : checkProfileFor 0 true 10 11 2 ivs_Hi_11_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_10) (mask := mask_Hi_11_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Hi_11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_10_3.symm | inr hi => subst hi; exact hst_Hi_11_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_11_0 : statsWU 219 64 31 = (204544, 25571536, 8492640, 3817831984) := by decide +kernel
private theorem hst_Hi_11_2_11_3 : statsWU 205 58 31 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Hi_11_2_11_4 : statsWU 199 52 27 = (126846, 14225949, 4288518, 1923161049) := by decide +kernel
private def ivs_Hi_11_2_11 : List AQInterval := [⟨4,173,2,1415370,2001571,10303233514,10194711579,0⟩,⟨4,177,2,2001572,2394323,0,0,0⟩,⟨3,185,2,2394324,2783229,2144688230,2020347830,0⟩,⟨3,190,2,2783230,3090803,0,0,0⟩,⟨0,203,2,3090804,3555974,8560117291,8405916139,0⟩,⟨0,208,2,3555975,3965440,0,0,0⟩,⟨0,168,0,3965441,4770000,0,0,0⟩]
private def mask_Hi_11_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204544, 25571536, 8492640, 3817831984)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126846, 14225949, 4288518, 1923161049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_11 : checkProfileFor 0 true 11 11 2 ivs_Hi_11_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_11) (mask := mask_Hi_11_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Hi_11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_11_3.symm | inr hi => subst hi; exact hst_Hi_11_2_11_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_12_0 : statsWU 218 64 31 = (203456, 25333264, 8446416, 3765650416) := by decide +kernel
private theorem hst_Hi_11_2_12_3 : statsWU 204 58 31 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Hi_11_2_12_4 : statsWU 198 52 27 = (126117, 14080878, 4263363, 1894291920) := by decide +kernel
private def ivs_Hi_11_2_12 : List AQInterval := [⟨4,174,2,1546441,2117381,6835235566,6728446139,0⟩,⟨4,178,2,2117382,2436194,0,0,0⟩,⟨3,186,2,2436195,2835301,2504685770,2379273470,0⟩,⟨0,200,2,2835302,3222211,18974614442,18816525866,0⟩,⟨0,204,2,3222212,3609617,9182614442,9027117482,0⟩,⟨0,209,2,3609618,4018382,0,0,0⟩,⟨0,191,1,4018383,4770000,85625807932,85526894588,0⟩]
private def mask_Hi_11_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203456, 25333264, 8446416, 3765650416)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (126117, 14080878, 4263363, 1894291920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_12 : checkProfileFor 0 true 12 11 2 ivs_Hi_11_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_12) (mask := mask_Hi_11_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Hi_11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_12_3.symm | inr hi => subst hi; exact hst_Hi_11_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_13_0 : statsWU 217 64 31 = (202368, 25096080, 8400192, 3713944304) := by decide +kernel
private theorem hst_Hi_11_2_13_3 : statsWU 203 58 31 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Hi_11_2_13_4 : statsWU 197 52 27 = (125388, 13936536, 4238208, 1865712204) := by decide +kernel
private def ivs_Hi_11_2_13 : List AQInterval := [⟨4,175,2,1677512,2226730,3373237626,3268182295,0⟩,⟨3,183,2,2226731,2592659,6193188230,6067776327,0⟩,⟨3,188,2,2592660,2972000,0,0,0⟩,⟨0,202,2,2972001,3411992,14078614442,13921821674,0⟩,⟨0,207,2,3411993,3887175,0,0,0⟩,⟨0,212,2,3887176,4164226,0,0,0⟩,⟨0,191,1,4164227,4770000,81238309359,81141123759,0⟩]
private def mask_Hi_11_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202368, 25096080, 8400192, 3713944304)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125388, 13936536, 4238208, 1865712204)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_13 : checkProfileFor 0 true 13 11 2 ivs_Hi_11_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_13) (mask := mask_Hi_11_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Hi_11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_13_3.symm | inr hi => subst hi; exact hst_Hi_11_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_14_0 : statsWU 216 64 31 = (201280, 24859984, 8353968, 3662711472) := by decide +kernel
private theorem hst_Hi_11_2_14_3 : statsWU 202 58 31 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Hi_11_2_14_4 : statsWU 196 52 27 = (124659, 13792923, 4213053, 1837420443) := by decide +kernel
private def ivs_Hi_11_2_14 : List AQInterval := [⟨4,177,2,1808583,2378767,92737626,0,0⟩,⟨3,185,2,2378768,2763059,2143188230,2018848227,0⟩,⟨3,190,2,2763060,3069551,0,0,0⟩,⟨0,203,2,3069552,3531986,8560117291,8405916139,0⟩,⟨0,208,2,3531987,3943115,0,0,0⟩,⟨0,213,2,3943116,4200113,0,0,0⟩,⟨0,216,2,4200114,4304938,0,0,0⟩,⟨0,192,1,4304939,4770000,77974309359,77877987631,0⟩]
private def mask_Hi_11_2_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_11_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201280, 24859984, 8353968, 3662711472)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124659, 13792923, 4213053, 1837420443)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_14 : checkProfileFor 0 true 14 11 2 ivs_Hi_11_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_14) (mask := mask_Hi_11_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Hi_11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_14_3.symm | inr hi => subst hi; exact hst_Hi_11_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_15_0 : statsWU 215 64 31 = (200192, 24624976, 8307744, 3611949744) := by decide +kernel
private theorem hst_Hi_11_2_15_3 : statsWU 201 58 31 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Hi_11_2_15_4 : statsWU 195 52 27 = (123930, 13650039, 4187898, 1809415179) := by decide +kernel
private theorem hst_Hi_11_2_15_14 : statsWU 165 47 23 = (85500, 8028400, 2604800, 902797900) := by decide +kernel
private def ivs_Hi_11_2_15 : List AQInterval := [⟨4,178,2,1939654,2417936,259235566,154186587,0⟩,⟨3,186,2,2417937,2814944,2489685770,2364277440,0⟩,⟨0,200,2,2814945,3195787,18959614442,18801529836,0⟩,⟨0,204,2,3195788,3585685,9181114442,9025617879,0⟩,⟨0,209,2,3585686,3996328,0,0,0⟩,⟨0,214,2,3996329,4231234,0,0,0⟩,⟨0,217,2,4231235,4314815,0,0,0⟩,⟨14,156,1,4314816,4770000,14729909020,14689891420,0⟩]
private def mask_Hi_11_2_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200192, 24624976, 8307744, 3611949744)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123930, 13650039, 4187898, 1809415179)
  | 14 => (85500, 8028400, 2604800, 902797900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_15 : checkProfileFor 0 true 15 11 2 ivs_Hi_11_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_15) (mask := mask_Hi_11_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_262.symm | inr hi => subst hi; exact hyWU_285.symm)
    (by intro i hi; unfold mask_Hi_11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_15_4.symm | inr hi => subst hi; exact hst_Hi_11_2_15_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_16_0 : statsWU 214 64 31 = (199104, 24391056, 8261520, 3561656944) := by decide +kernel
private theorem hst_Hi_11_2_16_3 : statsWU 200 58 31 = (154800, 17657175, 5825810, 2407244175) := by decide +kernel
private theorem hst_Hi_11_2_16_4 : statsWU 194 52 27 = (123201, 13507884, 4162743, 1781694954) := by decide +kernel
private theorem hst_Hi_11_2_16_14 : statsWU 164 47 23 = (84900, 7929400, 2586100, 886462900) := by decide +kernel
private def ivs_Hi_11_2_16 : List AQInterval := [⟨4,180,2,2070725,2492153,0,0,0⟩,⟨3,186,2,2492154,2808093,2474685770,2349281410,0⟩,⟨3,190,2,2808094,3054688,0,0,0⟩,⟨0,203,2,3054689,3515913,8558617291,8404416536,0⟩,⟨0,208,2,3515914,3928290,0,0,0⟩,⟨0,213,2,3928291,4183854,0,0,0⟩,⟨0,216,2,4183855,4284166,0,0,0⟩,⟨0,217,2,4284167,4302553,0,0,0⟩,⟨14,155,1,4302554,4770000,14228909886,14189368686,0⟩]
private def mask_Hi_11_2_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_11_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199104, 24391056, 8261520, 3561656944)
  | 3 => (154800, 17657175, 5825810, 2407244175)
  | 4 => (123201, 13507884, 4162743, 1781694954)
  | 14 => (84900, 7929400, 2586100, 886462900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_16 : checkProfileFor 0 true 16 11 2 ivs_Hi_11_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_16) (mask := mask_Hi_11_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_262.symm | inr hi => subst hi; exact hyWU_285.symm)
    (by intro i hi; unfold mask_Hi_11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_16_4.symm | inr hi => subst hi; exact hst_Hi_11_2_16_14.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_17_6 : statsWU 238 71 36 = (271062, 36919932, 12489498, 5994084138) := by decide +kernel
private theorem hst_Hi_11_2_17_10 : statsWU 229 61 32 = (197904, 25596080, 7851184, 3983177600) := by decide +kernel
private theorem hst_Hi_11_2_17_16 : statsWU 229 62 32 = (203776, 26403584, 8215248, 4110950144) := by decide +kernel
private def ivs_Hi_11_2_17 : List AQInterval := [⟨10,206,2,2201796,2767059,22538602851,22374969376,0⟩,⟨10,211,2,2767060,3253378,8747605560,8588697576,0⟩,⟨16,216,2,3253379,3693269,0,0,0⟩,⟨6,228,2,3693270,4224267,17502986195,17294373017,0⟩,⟨6,234,2,4224268,4762435,0,0,0⟩,⟨6,240,2,4762436,4770000,0,0,0⟩]
private def mask_Hi_11_2_17 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (271062, 36919932, 12489498, 5994084138)
  | 10 => (197904, 25596080, 7851184, 3983177600)
  | 16 => (203776, 26403584, 8215248, 4110950144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_17 : checkProfileFor 0 true 17 11 2 ivs_Hi_11_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_17) (mask := mask_Hi_11_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_17_10.symm | inr hi => subst hi; exact hst_Hi_11_2_17_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_18_6 : statsWU 237 71 36 = (269730, 36602916, 12426672, 5918634330) := by decide +kernel
private theorem hst_Hi_11_2_18_10 : statsWU 228 61 32 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Hi_11_2_18_15 : statsWU 228 64 32 = (214533, 27790554, 8921264, 4313187054) := by decide +kernel
private def ivs_Hi_11_2_18 : List AQInterval := [⟨10,208,2,2332867,2948867,18074602851,17912150848,0⟩,⟨10,213,2,2948868,3417952,4283605560,4125879048,0⟩,⟨15,218,2,3417953,3896736,1183082613,1017066741,0⟩,⟨6,230,2,3896737,4403571,11508986195,11301959429,0⟩,⟨6,236,2,4403572,4770000,0,0,0⟩]
private def mask_Hi_11_2_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269730, 36602916, 12426672, 5918634330)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 15 => (214533, 27790554, 8921264, 4313187054)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_18 : checkProfileFor 0 true 18 11 2 ivs_Hi_11_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_18) (mask := mask_Hi_11_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Hi_11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_18_10.symm | inr hi => subst hi; exact hst_Hi_11_2_18_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_19_6 : statsWU 236 71 36 = (268398, 36287232, 12363846, 5843817222) := by decide +kernel
private theorem hst_Hi_11_2_19_10 : statsWU 227 61 32 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Hi_11_2_19_15 : statsWU 227 64 32 = (213444, 27542262, 8874976, 4256576478) := by decide +kernel
private def ivs_Hi_11_2_19 : List AQInterval := [⟨10,209,2,2463938,2999160,18470600148,18306970246,0⟩,⟨10,213,2,2999161,3412005,4283605560,4125879048,0⟩,⟨15,218,2,3412006,3890031,1183082613,1017066741,0⟩,⟨6,230,2,3890032,4396293,11507486195,11300459826,0⟩,⟨6,236,2,4396294,4770000,0,0,0⟩]
private def mask_Hi_11_2_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268398, 36287232, 12363846, 5843817222)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (213444, 27542262, 8874976, 4256576478)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_19 : checkProfileFor 0 true 19 11 2 ivs_Hi_11_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_19) (mask := mask_Hi_11_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Hi_11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_19_10.symm | inr hi => subst hi; exact hst_Hi_11_2_19_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_20_6 : statsWU 235 71 36 = (267066, 35972880, 12301020, 5769630150) := by decide +kernel
private theorem hst_Hi_11_2_20_10 : statsWU 226 61 32 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Hi_11_2_20_16 : statsWU 226 62 32 = (200704, 25703168, 8088768, 3951253248) := by decide +kernel
private def ivs_Hi_11_2_20 : List AQInterval := [⟨10,211,2,2595009,3172308,14006600148,13844151718,0⟩,⟨16,215,2,3172309,3582911,3554596866,3393611778,0⟩,⟨6,226,2,3582912,4007137,23466986195,23256794545,0⟩,⟨6,231,2,4007138,4512321,4673489630,4469635688,0⟩,⟨6,237,2,4512322,4770000,0,0,0⟩]
private def mask_Hi_11_2_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267066, 35972880, 12301020, 5769630150)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200704, 25703168, 8088768, 3951253248)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_20 : checkProfileFor 0 true 20 11 2 ivs_Hi_11_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_20) (mask := mask_Hi_11_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_20_10.symm | inr hi => subst hi; exact hst_Hi_11_2_20_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_21_6 : statsWU 234 71 36 = (265734, 35659860, 12238194, 5696070450) := by decide +kernel
private theorem hst_Hi_11_2_21_10 : statsWU 225 61 32 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Hi_11_2_21_16 : statsWU 225 62 32 = (199680, 25471744, 8046608, 3898951424) := by decide +kernel
private def ivs_Hi_11_2_21 : List AQInterval := [⟨10,212,2,2726080,3287051,9142102851,8982014983,0⟩,⟨16,217,2,3287052,3728314,0,0,0⟩,⟨6,228,2,3728315,4193814,17472986195,17264380957,0⟩,⟨6,233,2,4193815,4669891,0,0,0⟩,⟨6,239,2,4669892,4770000,0,0,0⟩]
private def mask_Hi_11_2_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Hi_11_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265734, 35659860, 12238194, 5696070450)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 16 => (199680, 25471744, 8046608, 3898951424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_21 : checkProfileFor 0 true 21 11 2 ivs_Hi_11_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_21) (mask := mask_Hi_11_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_21_10.symm | inr hi => subst hi; exact hst_Hi_11_2_21_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_22_6 : statsWU 233 71 36 = (264402, 35348172, 12175368, 5623135458) := by decide +kernel
private theorem hst_Hi_11_2_22_10 : statsWU 224 61 32 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Hi_11_2_22_15 : statsWU 224 64 32 = (210177, 26803920, 8736112, 4089709008) := by decide +kernel
private def ivs_Hi_11_2_22 : List AQInterval := [⟨10,214,2,2857151,3380874,9923597451,9761158946,0⟩,⟨15,218,2,3380875,3812554,7159076806,6989173907,0⟩,⟨6,229,2,3812555,4314312,10652489630,10447053246,0⟩,⟨6,235,2,4314313,4770000,0,0,0⟩]
private def mask_Hi_11_2_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264402, 35348172, 12175368, 5623135458)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (210177, 26803920, 8736112, 4089709008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_22 : checkProfileFor 0 true 22 11 2 ivs_Hi_11_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_22) (mask := mask_Hi_11_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Hi_11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_22_10.symm | inr hi => subst hi; exact hst_Hi_11_2_22_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_23_6 : statsWU 232 71 36 = (263070, 35037816, 12112542, 5550822510) := by decide +kernel
private theorem hst_Hi_11_2_23_10 : statsWU 223 61 32 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Hi_11_2_23_15 : statsWU 223 64 32 = (209088, 26559984, 8689824, 4035067344) := by decide +kernel
private def ivs_Hi_11_2_23 : List AQInterval := [⟨10,215,2,2988222,3493773,5063600148,4903518632,0⟩,⟨15,219,2,3493774,3922067,1717079706,1549768423,0⟩,⟨6,230,2,3922068,4367394,11456486195,11249473324,0⟩,⟨6,235,2,4367395,4770000,0,0,0⟩]
private def mask_Hi_11_2_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_11_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263070, 35037816, 12112542, 5550822510)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 15 => (209088, 26559984, 8689824, 4035067344)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_23 : checkProfileFor 0 true 23 11 2 ivs_Hi_11_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_23) (mask := mask_Hi_11_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Hi_11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_11_2_23_10.symm | inr hi => subst hi; exact hst_Hi_11_2_23_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_24_6 : statsWU 231 71 36 = (261738, 34728792, 12049716, 5479128942) := by decide +kernel
private theorem hst_Hi_11_2_24_16 : statsWU 222 62 32 = (196608, 24783616, 7920128, 3744808704) := by decide +kernel
private def ivs_Hi_11_2_24 : List AQInterval := [⟨16,217,2,3119293,3663374,4408091326,4244680965,0⟩,⟨6,227,2,3663375,4108766,16577489630,16370485096,0⟩,⟨6,232,2,4108767,4542823,5462486195,5257059736,0⟩,⟨6,238,2,4542824,4770000,0,0,0⟩]
private def mask_Hi_11_2_24 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261738, 34728792, 12049716, 5479128942)
  | 16 => (196608, 24783616, 7920128, 3744808704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_24 : checkProfileFor 0 true 24 11 2 ivs_Hi_11_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_24) (mask := mask_Hi_11_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_24_6.symm | inr hi => subst hi; exact hst_Hi_11_2_24_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_25_6 : statsWU 230 71 36 = (260406, 34421100, 11986890, 5408052090) := by decide +kernel
private theorem hst_Hi_11_2_25_16 : statsWU 221 62 32 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private def ivs_Hi_11_2_25 : List AQInterval := [⟨16,218,2,3250364,3759758,0,0,0⟩,⟨6,228,2,3759759,4164552,17322986195,17114420657,0⟩,⟨6,233,2,4164553,4641576,0,0,0⟩,⟨6,239,2,4641577,4770000,0,0,0⟩]
private def mask_Hi_11_2_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260406, 34421100, 11986890, 5408052090)
  | 16 => (195584, 24556288, 7877968, 3694341888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_25 : checkProfileFor 0 true 25 11 2 ivs_Hi_11_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_25) (mask := mask_Hi_11_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_25_6.symm | inr hi => subst hi; exact hst_Hi_11_2_25_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_26_6 : statsWU 229 71 36 = (259074, 34114740, 11924064, 5337589290) := by decide +kernel
private theorem hst_Hi_11_2_26_16 : statsWU 220 62 32 = (194560, 24329984, 7835808, 3644328704) := by decide +kernel
private def ivs_Hi_11_2_26 : List AQInterval := [⟨16,220,2,3381435,3855041,194588566,31197658,0⟩,⟨6,229,2,3855042,4284518,10541489630,10336082624,0⟩,⟨6,235,2,4284519,4759218,251482770,46075764,0⟩,⟨6,240,2,4759219,4770000,0,0,0⟩]
private def mask_Hi_11_2_26 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Hi_11_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259074, 34114740, 11924064, 5337589290)
  | 16 => (194560, 24329984, 7835808, 3644328704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_26 : checkProfileFor 0 true 26 11 2 ivs_Hi_11_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_26) (mask := mask_Hi_11_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Hi_11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_26_6.symm | inr hi => subst hi; exact hst_Hi_11_2_26_16.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_27_6 : statsWU 228 71 36 = (257742, 33809712, 11861238, 5267737878) := by decide +kernel
private theorem hst_Hi_11_2_27_15 : statsWU 219 64 32 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private def ivs_Hi_11_2_27 : List AQInterval := [⟨15,221,2,3512506,4000151,2656073914,2486214685,0⟩,⟨6,231,2,4000152,4461972,4547489630,4343669036,0⟩,⟨6,236,2,4461973,4770000,0,0,0⟩]
private def mask_Hi_11_2_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_11_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257742, 33809712, 11861238, 5267737878)
  | 15 => (204732, 25595130, 8504672, 3821346738)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_27 : checkProfileFor 0 true 27 11 2 ivs_Hi_11_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_27) (mask := mask_Hi_11_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Hi_11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_27_6.symm | inr hi => subst hi; exact hst_Hi_11_2_27_15.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_28_6 : statsWU 227 71 36 = (256410, 33506016, 11798412, 5198495190) := by decide +kernel
private theorem hst_Hi_11_2_28_17 : statsWU 218 65 32 = (209253, 26104078, 8823034, 3882465202) := by decide +kernel
private def ivs_Hi_11_2_28 : List AQInterval := [⟨17,223,2,3643577,4172949,1585065325,1412079721,0⟩,⟨6,233,2,4172950,4618962,0,0,0⟩,⟨6,238,2,4618963,4770000,0,0,0⟩]
private def mask_Hi_11_2_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_11_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256410, 33506016, 11798412, 5198495190)
  | 17 => (209253, 26104078, 8823034, 3882465202)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_28 : checkProfileFor 0 true 28 11 2 ivs_Hi_11_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_28) (mask := mask_Hi_11_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Hi_11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_11_2_28_6.symm | inr hi => subst hi; exact hst_Hi_11_2_28_17.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_29_6 : statsWU 226 71 36 = (255078, 33203652, 11735586, 5129858562) := by decide +kernel
private def ivs_Hi_11_2_29 : List AQInterval := [⟨6,231,2,3774648,4382316,11819482770,11611014100,0⟩,⟨6,236,2,4382317,4770000,0,0,0⟩]
private def mask_Hi_11_2_29 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255078, 33203652, 11735586, 5129858562)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_29 : checkProfileFor 0 true 29 11 2 ivs_Hi_11_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_29) (mask := mask_Hi_11_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Hi_11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_2_29_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_30_6 : statsWU 225 71 36 = (253746, 32902620, 11672760, 5061825330) := by decide +kernel
private def ivs_Hi_11_2_30 : List AQInterval := [⟨6,232,2,3905719,4427910,12398479356,12188502086,0⟩,⟨6,236,2,4427911,4770000,0,0,0⟩]
private def mask_Hi_11_2_30 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253746, 32902620, 11672760, 5061825330)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_30 : checkProfileFor 0 true 30 11 2 ivs_Hi_11_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_30) (mask := mask_Hi_11_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Hi_11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_2_30_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_31_6 : statsWU 224 71 36 = (252414, 32602920, 11609934, 4994392830) := by decide +kernel
private def ivs_Hi_11_2_31 : List AQInterval := [⟨6,234,2,4036790,4600700,6404479356,6196088498,0⟩,⟨6,238,2,4600701,4770000,0,0,0⟩]
private def mask_Hi_11_2_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252414, 32602920, 11609934, 4994392830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_31 : checkProfileFor 0 true 31 11 2 ivs_Hi_11_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_31) (mask := mask_Hi_11_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Hi_11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_2_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_32_6 : statsWU 223 71 36 = (251082, 32304552, 11547108, 4927558398) := by decide +kernel
private def ivs_Hi_11_2_32 : List AQInterval := [⟨6,235,2,4167861,4712399,0,0,0⟩,⟨6,240,2,4712400,4770000,0,0,0⟩]
private def mask_Hi_11_2_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251082, 32304552, 11547108, 4927558398)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_32 : checkProfileFor 0 true 32 11 2 ivs_Hi_11_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_32) (mask := mask_Hi_11_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Hi_11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_2_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_33_6 : statsWU 222 71 36 = (249750, 32007516, 11484282, 4861319370) := by decide +kernel
private def ivs_Hi_11_2_33 : List AQInterval := [⟨6,237,2,4298932,4770000,917475954,709186728,0⟩]
private def mask_Hi_11_2_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249750, 32007516, 11484282, 4861319370)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_33 : checkProfileFor 0 true 33 11 2 ivs_Hi_11_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_33) (mask := mask_Hi_11_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Hi_11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_2_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_11_2_34_6 : statsWU 221 71 36 = (248418, 31711812, 11421456, 4795673082) := by decide +kernel
private def ivs_Hi_11_2_34 : List AQInterval := [⟨6,239,2,4430003,4770000,0,0,0⟩]
private def mask_Hi_11_2_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_11_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248418, 31711812, 11421456, 4795673082)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_11_2_34 : checkProfileFor 0 true 34 11 2 ivs_Hi_11_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_11_2) (ySt := yStLit) (pSt := pSt_Hi_11_2_34) (mask := mask_Hi_11_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Hi_11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_11_2_34_6.symm)
    (by decide +kernel)

theorem groupHi_11_2_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 11 2 ivs = true := by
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
  | 9 => exact ⟨ivs_Hi_11_2_9, hpr_Hi_11_2_9⟩
  | 10 => exact ⟨ivs_Hi_11_2_10, hpr_Hi_11_2_10⟩
  | 11 => exact ⟨ivs_Hi_11_2_11, hpr_Hi_11_2_11⟩
  | 12 => exact ⟨ivs_Hi_11_2_12, hpr_Hi_11_2_12⟩
  | 13 => exact ⟨ivs_Hi_11_2_13, hpr_Hi_11_2_13⟩
  | 14 => exact ⟨ivs_Hi_11_2_14, hpr_Hi_11_2_14⟩
  | 15 => exact ⟨ivs_Hi_11_2_15, hpr_Hi_11_2_15⟩
  | 16 => exact ⟨ivs_Hi_11_2_16, hpr_Hi_11_2_16⟩
  | 17 => exact ⟨ivs_Hi_11_2_17, hpr_Hi_11_2_17⟩
  | 18 => exact ⟨ivs_Hi_11_2_18, hpr_Hi_11_2_18⟩
  | 19 => exact ⟨ivs_Hi_11_2_19, hpr_Hi_11_2_19⟩
  | 20 => exact ⟨ivs_Hi_11_2_20, hpr_Hi_11_2_20⟩
  | 21 => exact ⟨ivs_Hi_11_2_21, hpr_Hi_11_2_21⟩
  | 22 => exact ⟨ivs_Hi_11_2_22, hpr_Hi_11_2_22⟩
  | 23 => exact ⟨ivs_Hi_11_2_23, hpr_Hi_11_2_23⟩
  | 24 => exact ⟨ivs_Hi_11_2_24, hpr_Hi_11_2_24⟩
  | 25 => exact ⟨ivs_Hi_11_2_25, hpr_Hi_11_2_25⟩
  | 26 => exact ⟨ivs_Hi_11_2_26, hpr_Hi_11_2_26⟩
  | 27 => exact ⟨ivs_Hi_11_2_27, hpr_Hi_11_2_27⟩
  | 28 => exact ⟨ivs_Hi_11_2_28, hpr_Hi_11_2_28⟩
  | 29 => exact ⟨ivs_Hi_11_2_29, hpr_Hi_11_2_29⟩
  | 30 => exact ⟨ivs_Hi_11_2_30, hpr_Hi_11_2_30⟩
  | 31 => exact ⟨ivs_Hi_11_2_31, hpr_Hi_11_2_31⟩
  | 32 => exact ⟨ivs_Hi_11_2_32, hpr_Hi_11_2_32⟩
  | 33 => exact ⟨ivs_Hi_11_2_33, hpr_Hi_11_2_33⟩
  | 34 => exact ⟨ivs_Hi_11_2_34, hpr_Hi_11_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_8_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB176, yT176)
  | 1 => (yB187, yT187)
  | 3 => (yB213, yT213)
  | 4 => (yB247, yT247)
  | 6 => (yB137, yT137)
  | 8 => (yB274, yT274)
  | 12 => (yB201, yT201)
  | 13 => (yB151, yT151)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_8_4_4_0 : statsWU 226 67 29 = (226395, 29256825, 9761325, 4509966825) := by decide +kernel
private theorem hst_Up_8_4_4_3 : statsWU 212 61 29 = (180675, 21824880, 7146110, 3152739150) := by decide +kernel
private theorem hst_Up_8_4_4_4 : statsWU 206 55 25 = (144677, 16836131, 5152225, 2357512521) := by decide +kernel
private def ivs_Up_8_4_4 : List AQInterval := [⟨0,186,4,506276,815025,15654689663,15328842385,0⟩,⟨4,168,3,815026,1114880,11470111095,11312679951,0⟩,⟨4,172,3,1114881,1379332,1480117331,1327805899,0⟩,⟨4,177,3,1379333,1603009,0,0,0⟩,⟨3,185,3,1603010,1845863,8965026818,8774800695,0⟩,⟨0,199,3,1845864,2138115,12602428082,12372041042,0⟩,⟨0,204,3,2138116,2421276,6801919535,6569674535,0⟩,⟨0,169,0,2421277,4770000,0,0,0⟩]
private def mask_Up_8_4_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226395, 29256825, 9761325, 4509966825)
  | 3 => (180675, 21824880, 7146110, 3152739150)
  | 4 => (144677, 16836131, 5152225, 2357512521)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_4 : checkProfileFor 3301 true 4 8 4 ivs_Up_8_4_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_4) (mask := mask_Up_8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Up_8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_4_3.symm | inr hi => subst hi; exact hst_Up_8_4_4_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_5_0 : statsWU 225 67 29 = (225225, 28992405, 9709660, 4450207905) := by decide +kernel
private theorem hst_Up_8_4_5_3 : statsWU 211 61 29 = (179685, 21615000, 7106055, 3108244590) := by decide +kernel
private theorem hst_Up_8_4_5_4 : statsWU 205 55 25 = (143871, 16670095, 5122910, 2323309105) := by decide +kernel
private def ivs_Up_8_4_5 : List AQInterval := [⟨0,189,4,637347,960419,6693695188,6372413013,0⟩,⟨4,170,3,960420,1244508,6469114209,6314242921,0⟩,⟨4,175,3,1244509,1503980,1976607990,1820456774,0⟩,⟨3,183,3,1503981,1744526,8155034197,7967951917,0⟩,⟨3,187,3,1744527,1975782,2611030501,2423948221,0⟩,⟨0,201,3,1975783,2271189,5004932377,4778261257,0⟩,⟨0,206,3,2271190,2543895,0,0,0⟩,⟨0,169,0,2543896,4770000,0,0,0⟩]
private def mask_Up_8_4_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225225, 28992405, 9709660, 4450207905)
  | 3 => (179685, 21615000, 7106055, 3108244590)
  | 4 => (143871, 16670095, 5122910, 2323309105)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_5 : checkProfileFor 3301 true 5 8 4 ivs_Up_8_4_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_5) (mask := mask_Up_8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Up_8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_5_3.symm | inr hi => subst hi; exact hst_Up_8_4_5_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_6_0 : statsWU 224 67 29 = (224055, 28729155, 9657995, 4390976655) := by decide +kernel
private theorem hst_Up_8_4_6_3 : statsWU 210 61 29 = (178695, 21406110, 7066000, 3064168800) := by decide +kernel
private theorem hst_Up_8_4_6_4 : statsWU 204 55 25 = (143065, 16504865, 5093595, 2289436955) := by decide +kernel
private def ivs_Up_8_4_6 : List AQInterval := [⟨0,192,4,768418,1057689,0,0,0⟩,⟨4,172,3,1057690,1326761,6806607990,6649178434,0⟩,⟨4,176,3,1326762,1550935,0,0,0⟩,⟨3,184,3,1550936,1784354,8545030501,8356377689,0⟩,⟨3,188,3,1784355,2009811,3020526818,2831874006,0⟩,⟨0,202,3,2009812,2312691,5582428082,5353899002,0⟩,⟨0,207,3,2312692,2581842,0,0,0⟩,⟨0,168,0,2581843,4770000,0,0,0⟩]
private def mask_Up_8_4_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224055, 28729155, 9657995, 4390976655)
  | 3 => (178695, 21406110, 7066000, 3064168800)
  | 4 => (143065, 16504865, 5093595, 2289436955)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_6 : checkProfileFor 3301 true 6 8 4 ivs_Up_8_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_6) (mask := mask_Up_8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Up_8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_6_3.symm | inr hi => subst hi; exact hst_Up_8_4_6_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_7_0 : statsWU 223 67 29 = (222885, 28467075, 9606330, 4332270735) := by decide +kernel
private theorem hst_Up_8_4_7_3 : statsWU 209 61 29 = (177705, 21198210, 7025945, 3020509800) := by decide +kernel
private theorem hst_Up_8_4_7_4 : statsWU 203 55 25 = (142259, 16340441, 5064280, 2255894459) := by decide +kernel
private def ivs_Up_8_4_7 : List AQInterval := [⟨4,172,3,899489,1320181,6797607990,6640180816,0⟩,⟨4,176,3,1320182,1544156,0,0,0⟩,⟨3,184,3,1544157,1775175,8536030501,8347380071,0⟩,⟨3,188,3,1775176,2001573,3011526818,2822876388,0⟩,⟨0,202,3,2001574,2304095,5580928082,5352399399,0⟩,⟨0,207,3,2304096,2573374,0,0,0⟩,⟨0,211,3,2573375,2730840,0,0,0⟩,⟨0,168,0,2730841,4770000,0,0,0⟩]
private def mask_Up_8_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222885, 28467075, 9606330, 4332270735)
  | 3 => (177705, 21198210, 7025945, 3020509800)
  | 4 => (142259, 16340441, 5064280, 2255894459)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_7 : checkProfileFor 3301 true 7 8 4 ivs_Up_8_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_7) (mask := mask_Up_8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Up_8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_7_3.symm | inr hi => subst hi; exact hst_Up_8_4_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_8_0 : statsWU 222 67 29 = (221715, 28206165, 9554665, 4274087805) := by decide +kernel
private theorem hst_Up_8_4_8_3 : statsWU 208 61 29 = (176715, 20991300, 6985890, 2977265610) := by decide +kernel
private theorem hst_Up_8_4_8_4 : statsWU 202 55 25 = (141453, 16176823, 5034965, 2222680005) := by decide +kernel
private def ivs_Up_8_4_8 : List AQInterval := [⟨4,174,3,1030560,1390877,7123101811,6963135425,0⟩,⟨4,177,3,1390878,1575427,0,0,0⟩,⟨3,184,3,1575428,1765852,8519530501,8330884438,0⟩,⟨3,188,3,1765853,1993454,2995026818,2806380755,0⟩,⟨0,202,3,1993455,2294728,5576428082,5347900590,0⟩,⟨0,207,3,2294729,2564990,0,0,0⟩,⟨0,211,3,2564991,2721358,0,0,0⟩,⟨0,198,2,2721359,3381943,54127120150,53961993955,0⟩,⟨0,170,0,3381944,4770000,0,0,0⟩]
private def mask_Up_8_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221715, 28206165, 9554665, 4274087805)
  | 3 => (176715, 20991300, 6985890, 2977265610)
  | 4 => (141453, 16176823, 5034965, 2222680005)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_8 : checkProfileFor 3301 true 8 8 4 ivs_Up_8_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_8) (mask := mask_Up_8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Up_8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_8_3.symm | inr hi => subst hi; exact hst_Up_8_4_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_9_0 : statsWU 221 67 29 = (220545, 27946425, 9503000, 4216425525) := by decide +kernel
private theorem hst_Up_8_4_9_3 : statsWU 207 61 29 = (175725, 20785380, 6945835, 2934434250) := by decide +kernel
private theorem hst_Up_8_4_9_4 : statsWU 201 55 25 = (140647, 16014011, 5005650, 2189791981) := by decide +kernel
private theorem hst_Up_8_4_9_8 : statsWU 186 50 21 = (106920, 11242055, 3432748, 1422009215) := by decide +kernel
private def ivs_Up_8_4_9 : List AQInterval := [⟨4,176,3,1161631,1515044,2113104895,1955688837,0⟩,⟨3,184,3,1515045,1756691,8494030501,8305391187,0⟩,⟨3,188,3,1756692,1984315,2969526818,2780887504,0⟩,⟨0,201,3,1984316,2233715,4998932377,4772262845,0⟩,⟨0,206,3,2233716,2509776,0,0,0⟩,⟨0,210,3,2509777,2676763,0,0,0⟩,⟨8,172,2,2676764,2983250,5293297609,5211547369,0⟩,⟨0,201,2,2983251,3633385,49838617291,49673491096,0⟩,⟨0,170,0,3633386,4770000,0,0,0⟩]
private def mask_Up_8_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220545, 27946425, 9503000, 4216425525)
  | 3 => (175725, 20785380, 6945835, 2934434250)
  | 4 => (140647, 16014011, 5005650, 2189791981)
  | 8 => (106920, 11242055, 3432748, 1422009215)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_9 : checkProfileFor 3301 true 9 8 4 ivs_Up_8_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_9) (mask := mask_Up_8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Up_8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_9_4.symm | inr hi => subst hi; exact hst_Up_8_4_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_10_0 : statsWU 220 67 29 = (219375, 27687855, 9451335, 4159281555) := by decide +kernel
private theorem hst_Up_8_4_10_3 : statsWU 206 61 29 = (174735, 20580450, 6905780, 2892013740) := by decide +kernel
private theorem hst_Up_8_4_10_4 : statsWU 200 55 25 = (139841, 15852005, 4976335, 2157228775) := by decide +kernel
private theorem hst_Up_8_4_10_8 : statsWU 185 50 21 = (106260, 11119295, 3411089, 1399175855) := by decide +kernel
private def ivs_Up_8_4_10 : List AQInterval := [⟨4,179,3,1292702,1627265,0,0,0⟩,⟨3,185,3,1627266,1835677,1822037905,1638103835,0⟩,⟨3,189,3,1835678,2035798,0,0,0⟩,⟨0,202,3,2035799,2275877,5550928082,5322407339,0⟩,⟨0,206,3,2275878,2500494,0,0,0⟩,⟨0,210,3,2500495,2667481,0,0,0⟩,⟨8,172,2,2667482,2973102,5293297609,5211547369,0⟩,⟨3,191,2,2973103,3470671,29077188230,28945719695,0⟩,⟨0,169,0,3470672,4770000,0,0,0⟩]
private def mask_Up_8_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219375, 27687855, 9451335, 4159281555)
  | 3 => (174735, 20580450, 6905780, 2892013740)
  | 4 => (139841, 15852005, 4976335, 2157228775)
  | 8 => (106260, 11119295, 3411089, 1399175855)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_10 : checkProfileFor 3301 true 10 8 4 ivs_Up_8_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_10) (mask := mask_Up_8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Up_8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_10_4.symm | inr hi => subst hi; exact hst_Up_8_4_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_11_0 : statsWU 219 67 29 = (218205, 27430455, 9399670, 4102653555) := by decide +kernel
private theorem hst_Up_8_4_11_3 : statsWU 205 61 29 = (173745, 20376510, 6865725, 2850002100) := by decide +kernel
private theorem hst_Up_8_4_11_4 : statsWU 199 55 25 = (139035, 15690805, 4947020, 2124988775) := by decide +kernel
private theorem hst_Up_8_4_11_8 : statsWU 184 50 21 = (105600, 10997195, 3389430, 1376587355) := by decide +kernel
private def ivs_Up_8_4_11 : List AQInterval := [⟨4,181,3,1423773,1664325,0,0,0⟩,⟨3,186,3,1664326,1876952,2158034197,1972539123,0⟩,⟨0,200,3,1876953,2119054,13058423801,12826216516,0⟩,⟨0,204,3,2119055,2359951,6659419535,6427212250,0⟩,⟨0,208,3,2359952,2581999,0,0,0⟩,⟨0,212,3,2582000,2722865,0,0,0⟩,⟨8,173,2,2722866,3083953,1981299361,1901121241,0⟩,⟨4,187,2,3083954,3466716,8795745929,8692551734,0⟩,⟨0,168,0,3466717,4770000,0,0,0⟩]
private def mask_Up_8_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218205, 27430455, 9399670, 4102653555)
  | 3 => (173745, 20376510, 6865725, 2850002100)
  | 4 => (139035, 15690805, 4947020, 2124988775)
  | 8 => (105600, 10997195, 3389430, 1376587355)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_11 : checkProfileFor 3301 true 11 8 4 ivs_Up_8_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_11) (mask := mask_Up_8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Up_8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_11_4.symm | inr hi => subst hi; exact hst_Up_8_4_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_12_0 : statsWU 218 67 29 = (217035, 27174225, 9348005, 4046539185) := by decide +kernel
private theorem hst_Up_8_4_12_3 : statsWU 204 61 29 = (172755, 20173560, 6825670, 2808397350) := by decide +kernel
private theorem hst_Up_8_4_12_4 : statsWU 198 55 25 = (138229, 15530411, 4917705, 2093070369) := by decide +kernel
private theorem hst_Up_8_4_12_8 : statsWU 183 50 21 = (104940, 10875755, 3367771, 1354242395) := by decide +kernel
private theorem hst_Up_8_4_12_12 : statsWU 198 63 27 = (173530, 19819716, 7011102, 2684912622) := by decide +kernel
private def ivs_Up_8_4_12 : List AQInterval := [⟨3,188,3,1554844,1885424,9691015857,9496246069,0⟩,⟨0,200,3,1885425,2108818,12993923801,12761733587,0⟩,⟨0,203,3,2108819,2305453,6038423801,5808074476,0⟩,⟨0,207,3,2305454,2528537,0,0,0⟩,⟨0,211,3,2528538,2681103,0,0,0⟩,⟨8,172,2,2681104,2951854,5293297609,5211547369,0⟩,⟨4,186,2,2951855,3320504,12923743845,12818629758,0⟩,⟨12,190,2,3320505,3785335,18683690778,18555984612,0⟩,⟨0,169,0,3785336,4770000,0,0,0⟩]
private def mask_Up_8_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Up_8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217035, 27174225, 9348005, 4046539185)
  | 3 => (172755, 20173560, 6825670, 2808397350)
  | 4 => (138229, 15530411, 4917705, 2093070369)
  | 8 => (104940, 10875755, 3367771, 1354242395)
  | 12 => (173530, 19819716, 7011102, 2684912622)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_12 : checkProfileFor 3301 true 12 8 4 ivs_Up_8_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_12) (mask := mask_Up_8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_12_8.symm | inr hi => subst hi; exact hst_Up_8_4_12_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_13_0 : statsWU 217 67 29 = (215865, 26919165, 9296340, 3990936105) := by decide +kernel
private theorem hst_Up_8_4_13_3 : statsWU 203 61 29 = (171765, 19971600, 6785615, 2767197510) := by decide +kernel
private theorem hst_Up_8_4_13_4 : statsWU 197 55 25 = (137423, 15370823, 4888390, 2061471945) := by decide +kernel
private theorem hst_Up_8_4_13_8 : statsWU 182 50 21 = (104280, 10754975, 3346112, 1332139655) := by decide +kernel
private def ivs_Up_8_4_13 : List AQInterval := [⟨3,190,3,1685915,2020821,3412019495,3220355835,0⟩,⟨0,202,3,2020822,2245860,5439928082,5211436717,0⟩,⟨0,206,3,2245861,2472332,0,0,0⟩,⟨0,210,3,2472333,2637244,0,0,0⟩,⟨8,172,2,2637245,2940735,5293297609,5211547369,0⟩,⟨8,175,2,2940736,3216367,0,0,0⟩,⟨4,189,2,3216368,3570163,9805241766,9700127679,0⟩,⟨0,207,2,3570164,4084375,34043617291,33882671506,0⟩,⟨0,169,0,4084376,4770000,0,0,0⟩]
private def mask_Up_8_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215865, 26919165, 9296340, 3990936105)
  | 3 => (171765, 19971600, 6785615, 2767197510)
  | 4 => (137423, 15370823, 4888390, 2061471945)
  | 8 => (104280, 10754975, 3346112, 1332139655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_13 : checkProfileFor 3301 true 13 8 4 ivs_Up_8_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_13) (mask := mask_Up_8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Up_8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_13_4.symm | inr hi => subst hi; exact hst_Up_8_4_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_14_0 : statsWU 216 67 29 = (214695, 26665275, 9244675, 3935841975) := by decide +kernel
private theorem hst_Up_8_4_14_1 : statsWU 186 65 29 = (171495, 18630980, 7156090, 2381300390) := by decide +kernel
private theorem hst_Up_8_4_14_3 : statsWU 202 61 29 = (170775, 19770630, 6745560, 2726400600) := by decide +kernel
private theorem hst_Up_8_4_14_4 : statsWU 196 55 25 = (136617, 15212041, 4859075, 2030191891) := by decide +kernel
private theorem hst_Up_8_4_14_8 : statsWU 181 50 21 = (103620, 10634855, 3324453, 1310277815) := by decide +kernel
private def ivs_Up_8_4_14 : List AQInterval := [⟨3,192,3,1816986,2106994,0,0,0⟩,⟨0,203,3,2106995,2285089,5892923801,5662612985,0⟩,⟨0,207,3,2285090,2508165,0,0,0⟩,⟨0,210,3,2508166,2626678,0,0,0⟩,⟨8,172,2,2626679,2929802,5293297609,5211547369,0⟩,⟨8,175,2,2929803,3205511,0,0,0⟩,⟨4,189,2,3205512,3559345,9805241766,9700127679,0⟩,⟨1,186,2,3559346,4033152,14342691631,14216473024,0⟩,⟨0,168,0,4033153,4770000,0,0,0⟩]
private def mask_Up_8_4_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214695, 26665275, 9244675, 3935841975)
  | 1 => (171495, 18630980, 7156090, 2381300390)
  | 3 => (170775, 19770630, 6745560, 2726400600)
  | 4 => (136617, 15212041, 4859075, 2030191891)
  | 8 => (103620, 10634855, 3324453, 1310277815)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_14 : checkProfileFor 3301 true 14 8 4 ivs_Up_8_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_14) (mask := mask_Up_8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Up_8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_14_4.symm | inr hi => subst hi; exact hst_Up_8_4_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_15_0 : statsWU 215 67 29 = (213525, 26412555, 9193010, 3881254455) := by decide +kernel
private theorem hst_Up_8_4_15_1 : statsWU 185 65 29 = (170385, 18424520, 7108415, 2342898830) := by decide +kernel
private theorem hst_Up_8_4_15_4 : statsWU 195 55 25 = (135811, 15054065, 4829760, 1999228595) := by decide +kernel
private theorem hst_Up_8_4_15_8 : statsWU 180 50 21 = (102960, 10515395, 3302794, 1288655555) := by decide +kernel
private def ivs_Up_8_4_15 : List AQInterval := [⟨0,205,3,1948057,2273136,15059402641,14818265238,0⟩,⟨0,206,3,2273137,2451169,0,0,0⟩,⟨0,209,3,2451170,2580805,0,0,0⟩,⟨8,171,2,2580806,2858060,4951299361,4870335181,0⟩,⟨8,174,2,2858061,3098843,2323297609,2242333429,0⟩,⟨4,188,2,3098844,3488916,9296743845,9192589704,0⟩,⟨1,185,2,3488917,3958412,13309194272,13184297675,0⟩,⟨1,190,2,3958413,4467629,0,0,0⟩,⟨0,169,0,4467630,4770000,0,0,0⟩]
private def mask_Up_8_4_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Up_8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213525, 26412555, 9193010, 3881254455)
  | 1 => (170385, 18424520, 7108415, 2342898830)
  | 4 => (135811, 15054065, 4829760, 1999228595)
  | 8 => (102960, 10515395, 3302794, 1288655555)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_15 : checkProfileFor 3301 true 15 8 4 ivs_Up_8_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_15) (mask := mask_Up_8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Up_8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_15_4.symm | inr hi => subst hi; exact hst_Up_8_4_15_8.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_16_0 : statsWU 214 67 29 = (212355, 26161005, 9141345, 3827171205) := by decide +kernel
private theorem hst_Up_8_4_16_1 : statsWU 184 65 29 = (169275, 18219170, 7060740, 2304909080) := by decide +kernel
private theorem hst_Up_8_4_16_4 : statsWU 194 55 25 = (135005, 14896895, 4800445, 1968580445) := by decide +kernel
private theorem hst_Up_8_4_16_8 : statsWU 179 50 21 = (102300, 10396595, 3281135, 1267271555) := by decide +kernel
private theorem hst_Up_8_4_16_12 : statsWU 194 63 27 = (169386, 19005420, 6839238, 2524898278) := by decide +kernel
private def ivs_Up_8_4_16 : List AQInterval := [⟨0,207,3,2079128,2422626,7569906837,7332417467,0⟩,⟨0,209,3,2422627,2569409,0,0,0⟩,⟨8,171,2,2569410,2846107,4951299361,4870335181,0⟩,⟨8,174,2,2846108,3088096,2323297609,2242333429,0⟩,⟨4,187,2,3088097,3407604,8795745929,8692551734,0⟩,⟨12,191,2,3407605,3869787,13177193327,13051956501,0⟩,⟨1,189,2,3869788,4356157,3361194272,3238930579,0⟩,⟨0,168,0,4356158,4770000,0,0,0⟩]
private def mask_Up_8_4_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Up_8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212355, 26161005, 9141345, 3827171205)
  | 1 => (169275, 18219170, 7060740, 2304909080)
  | 4 => (135005, 14896895, 4800445, 1968580445)
  | 8 => (102300, 10396595, 3281135, 1267271555)
  | 12 => (169386, 19005420, 6839238, 2524898278)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_16 : checkProfileFor 3301 true 16 8 4 ivs_Up_8_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_16) (mask := mask_Up_8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_16_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_16_8.symm | inr hi => subst hi; exact hst_Up_8_4_16_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_17_0 : statsWU 213 67 29 = (211185, 25910625, 9089680, 3773589885) := by decide +kernel
private theorem hst_Up_8_4_17_1 : statsWU 183 65 29 = (168165, 18014930, 7013065, 2267328920) := by decide +kernel
private theorem hst_Up_8_4_17_4 : statsWU 193 55 25 = (134199, 14740531, 4771130, 1938245829) := by decide +kernel
private theorem hst_Up_8_4_17_8 : statsWU 178 50 21 = (101640, 10278455, 3259476, 1246124495) := by decide +kernel
private theorem hst_Up_8_4_17_12 : statsWU 193 63 27 = (168350, 18804436, 6796272, 2485907382) := by decide +kernel
private def ivs_Up_8_4_17 : List AQInterval := [⟨0,209,3,2210199,2555706,77411052,0,0⟩,⟨8,171,2,2555707,2833519,4951299361,4870335181,0⟩,⟨8,174,2,2833520,3077536,2323297609,2242333429,0⟩,⟨4,187,2,3077537,3395167,8795745929,8692551734,0⟩,⟨12,191,2,3395168,3777000,19453188239,19324270429,0⟩,⟨1,188,2,3777001,4282441,2348696927,2227755244,0⟩,⟨0,215,2,4282442,4770000,12983617291,12828245386,0⟩]
private def mask_Up_8_4_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Up_8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211185, 25910625, 9089680, 3773589885)
  | 1 => (168165, 18014930, 7013065, 2267328920)
  | 4 => (134199, 14740531, 4771130, 1938245829)
  | 8 => (101640, 10278455, 3259476, 1246124495)
  | 12 => (168350, 18804436, 6796272, 2485907382)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_17 : checkProfileFor 3301 true 17 8 4 ivs_Up_8_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_17) (mask := mask_Up_8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_17_8.symm | inr hi => subst hi; exact hst_Up_8_4_17_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_18_0 : statsWU 212 67 29 = (210015, 25661415, 9038015, 3720508155) := by decide +kernel
private theorem hst_Up_8_4_18_1 : statsWU 182 65 29 = (167055, 17811800, 6965390, 2230156130) := by decide +kernel
private theorem hst_Up_8_4_18_4 : statsWU 192 55 25 = (133393, 14584973, 4741815, 1908223135) := by decide +kernel
private theorem hst_Up_8_4_18_8 : statsWU 177 50 21 = (100980, 10160975, 3237817, 1225213055) := by decide +kernel
private theorem hst_Up_8_4_18_12 : statsWU 192 63 27 = (167314, 18604488, 6753306, 2447317418) := by decide +kernel
private def ivs_Up_8_4_18 : List AQInterval := [⟨0,211,3,2341270,2599977,0,0,0⟩,⟨8,171,2,2599978,2821175,4949799361,4868835578,0⟩,⟨8,174,2,2821176,3065663,2321797609,2240833826,0⟩,⟨4,187,2,3065664,3382919,8795745929,8692551734,0⟩,⟨12,191,2,3382920,3765198,19411188239,19282281545,0⟩,⟨1,188,2,3765199,4272203,2306696927,2185766360,0⟩,⟨0,215,2,4272204,4770000,12983617291,12828245386,0⟩]
private def mask_Up_8_4_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Up_8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210015, 25661415, 9038015, 3720508155)
  | 1 => (167055, 17811800, 6965390, 2230156130)
  | 4 => (133393, 14584973, 4741815, 1908223135)
  | 8 => (100980, 10160975, 3237817, 1225213055)
  | 12 => (167314, 18604488, 6753306, 2447317418)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_18 : checkProfileFor 3301 true 18 8 4 ivs_Up_8_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_18) (mask := mask_Up_8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_18_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_18_8.symm | inr hi => subst hi; exact hst_Up_8_4_18_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_19_0 : statsWU 211 67 29 = (208845, 25413375, 8986350, 3667923675) := by decide +kernel
private theorem hst_Up_8_4_19_1 : statsWU 181 65 29 = (165945, 17609780, 6917715, 2193388490) := by decide +kernel
private theorem hst_Up_8_4_19_4 : statsWU 191 55 25 = (132587, 14430221, 4712500, 1878510751) := by decide +kernel
private theorem hst_Up_8_4_19_8 : statsWU 176 50 21 = (100320, 10044155, 3216158, 1204535915) := by decide +kernel
private theorem hst_Up_8_4_19_12 : statsWU 191 63 27 = (166278, 18405576, 6710340, 2409126314) := by decide +kernel
private def ivs_Up_8_4_19 : List AQInterval := [⟨0,214,3,2472341,2599613,0,0,0⟩,⟨8,171,2,2599614,2809083,4945299361,4864336769,0⟩,⟨8,174,2,2809084,3053682,2317297609,2236335017,0⟩,⟨4,187,2,3053683,3369083,8795745929,8692551734,0⟩,⟨12,191,2,3369084,3752232,19357188239,19228295837,0⟩,⟨1,188,2,3752233,4187601,9044691631,8919875228,0⟩,⟨0,214,2,4187602,4731202,12007120150,11853141715,0⟩,⟨0,220,2,4731203,4770000,0,0,0⟩]
private def mask_Up_8_4_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Up_8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208845, 25413375, 8986350, 3667923675)
  | 1 => (165945, 17609780, 6917715, 2193388490)
  | 4 => (132587, 14430221, 4712500, 1878510751)
  | 8 => (100320, 10044155, 3216158, 1204535915)
  | 12 => (166278, 18405576, 6710340, 2409126314)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_19 : checkProfileFor 3301 true 19 8 4 ivs_Up_8_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_19) (mask := mask_Up_8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_19_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_19_8.symm | inr hi => subst hi; exact hst_Up_8_4_19_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_20_0 : statsWU 210 67 29 = (207675, 25166505, 8934685, 3615834105) := by decide +kernel
private theorem hst_Up_8_4_20_1 : statsWU 180 65 29 = (164835, 17408870, 6870040, 2157023780) := by decide +kernel
private theorem hst_Up_8_4_20_4 : statsWU 190 55 25 = (131781, 14276275, 4683185, 1849107065) := by decide +kernel
private theorem hst_Up_8_4_20_8 : statsWU 175 50 21 = (99660, 9927995, 3194499, 1184091755) := by decide +kernel
private theorem hst_Up_8_4_20_12 : statsWU 190 63 27 = (165242, 18207700, 6667374, 2371331998) := by decide +kernel
private def ivs_Up_8_4_20 : List AQInterval := [⟨8,173,2,2603412,2912471,5590295862,5507773457,0⟩,⟨8,175,2,2912472,3137744,0,0,0⟩,⟨4,188,2,3137745,3427416,9295243845,9191090101,0⟩,⟨12,191,2,3427417,3821002,13099193327,12973977145,0⟩,⟨1,189,2,3821003,4317084,3115194272,2992995687,0⟩,⟨0,215,2,4317085,4770000,5779123018,5627931523,0⟩]
private def mask_Up_8_4_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Up_8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207675, 25166505, 8934685, 3615834105)
  | 1 => (164835, 17408870, 6870040, 2157023780)
  | 4 => (131781, 14276275, 4683185, 1849107065)
  | 8 => (99660, 9927995, 3194499, 1184091755)
  | 12 => (165242, 18207700, 6667374, 2371331998)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_20 : checkProfileFor 3301 true 20 8 4 ivs_Up_8_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_20) (mask := mask_Up_8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_20_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_20_8.symm | inr hi => subst hi; exact hst_Up_8_4_20_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_21_1 : statsWU 179 65 29 = (163725, 17209070, 6822365, 2121059780) := by decide +kernel
private theorem hst_Up_8_4_21_6 : statsWU 234 74 34 = (284130, 38325980, 13582030, 6132251510) := by decide +kernel
private theorem hst_Up_8_4_21_12 : statsWU 189 63 27 = (164206, 18010860, 6624408, 2333932398) := by decide +kernel
private theorem hst_Up_8_4_21_13 : statsWU 209 72 30 = (231942, 28256934, 10654080, 4054676744) := by decide +kernel
private def ivs_Up_8_4_21 : List AQInterval := [⟨6,235,3,2734483,3130682,6638221596,6327438086,0⟩,⟨6,239,3,3130683,3335734,0,0,0⟩,⟨6,242,3,3335735,3438889,0,0,0⟩,⟨12,191,2,3438890,3808690,13057193327,12931988261,0⟩,⟨1,189,2,3808691,4307516,3016194272,2894021889,0⟩,⟨13,215,2,4307517,4770000,12397084406,12228812383,0⟩]
private def mask_Up_8_4_21 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Up_8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163725, 17209070, 6822365, 2121059780)
  | 6 => (284130, 38325980, 13582030, 6132251510)
  | 12 => (164206, 18010860, 6624408, 2333932398)
  | 13 => (231942, 28256934, 10654080, 4054676744)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_21 : checkProfileFor 3301 true 21 8 4 ivs_Up_8_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_21) (mask := mask_Up_8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Up_8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_21_12.symm | inr hi => subst hi; exact hst_Up_8_4_21_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_22_1 : statsWU 178 65 29 = (162615, 17010380, 6774690, 2085494270) := by decide +kernel
private theorem hst_Up_8_4_22_6 : statsWU 233 74 34 = (282695, 37990190, 13511680, 6053676650) := by decide +kernel
private theorem hst_Up_8_4_22_12 : statsWU 188 63 27 = (163170, 17815056, 6581442, 2296925442) := by decide +kernel
private theorem hst_Up_8_4_22_13 : statsWU 208 72 30 = (230609, 27978337, 10591057, 3996449971) := by decide +kernel
private def ivs_Up_8_4_22 : List AQInterval := [⟨6,237,3,2865554,3193419,7778211390,7463074378,0⟩,⟨6,240,3,3193420,3361273,0,0,0⟩,⟨6,243,3,3361274,3449565,0,0,0⟩,⟨12,191,2,3449566,3795344,13003193327,12878002553,0⟩,⟨1,188,2,3795345,4231096,2003696927,1882846554,0⟩,⟨13,214,2,4231097,4759672,19493581224,19322167740,0⟩,⟨13,220,2,4759673,4770000,1625581224,1458896804,0⟩]
private def mask_Up_8_4_22 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Up_8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162615, 17010380, 6774690, 2085494270)
  | 6 => (282695, 37990190, 13511680, 6053676650)
  | 12 => (163170, 17815056, 6581442, 2296925442)
  | 13 => (230609, 27978337, 10591057, 3996449971)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_22 : checkProfileFor 3301 true 22 8 4 ivs_Up_8_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_22) (mask := mask_Up_8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Up_8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_22_12.symm | inr hi => subst hi; exact hst_Up_8_4_22_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_23_1 : statsWU 177 65 29 = (161505, 16812800, 6727015, 2050325030) := by decide +kernel
private theorem hst_Up_8_4_23_6 : statsWU 232 74 34 = (281260, 37655835, 13441330, 5975771935) := by decide +kernel
private theorem hst_Up_8_4_23_12 : statsWU 187 63 27 = (162134, 17620288, 6538476, 2260309058) := by decide +kernel
private theorem hst_Up_8_4_23_13 : statsWU 207 72 30 = (229276, 27701073, 10528034, 3938779059) := by decide +kernel
private def ivs_Up_8_4_23 : List AQInterval := [⟨6,240,3,2996625,3348526,0,0,0⟩,⟨6,243,3,3348527,3432232,0,0,0⟩,⟨12,191,2,3432233,3781319,12935693327,12810520418,0⟩,⟨1,188,2,3781320,4220149,1886696927,1765877520,0⟩,⟨13,214,2,4220150,4749572,19426081224,19254685605,0⟩,⟨13,220,2,4749573,4770000,1594081224,1427405141,0⟩]
private def mask_Up_8_4_23 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Up_8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161505, 16812800, 6727015, 2050325030)
  | 6 => (281260, 37655835, 13441330, 5975771935)
  | 12 => (162134, 17620288, 6538476, 2260309058)
  | 13 => (229276, 27701073, 10528034, 3938779059)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_23 : checkProfileFor 3301 true 23 8 4 ivs_Up_8_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_23) (mask := mask_Up_8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Up_8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_23_12.symm | inr hi => subst hi; exact hst_Up_8_4_23_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_24_4 : statsWU 186 55 25 = (128557, 13668551, 4565925, 1734547061) := by decide +kernel
private theorem hst_Up_8_4_24_6 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) := by decide +kernel
private theorem hst_Up_8_4_24_12 : statsWU 186 63 27 = (161098, 17426556, 6495510, 2224081174) := by decide +kernel
private theorem hst_Up_8_4_24_13 : statsWU 206 72 30 = (227943, 27425142, 10465011, 3881661342) := by decide +kernel
private def ivs_Up_8_4_24 : List AQInterval := [⟨6,242,3,3127696,3394313,0,0,0⟩,⟨4,191,2,3394314,3633106,6125741766,6021601520,0⟩,⟨12,194,2,3633107,4058279,9029690778,8904539704,0⟩,⟨13,212,2,4058280,4524424,25243081224,25070146039,0⟩,⟨13,218,2,4524425,4770000,7496581224,7328342946,0⟩]
private def mask_Up_8_4_24 (i : Nat) : Bool := (i == 4) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Up_8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (128557, 13668551, 4565925, 1734547061)
  | 6 => (279825, 37322915, 13370980, 5898534495)
  | 12 => (161098, 17426556, 6495510, 2224081174)
  | 13 => (227943, 27425142, 10465011, 3881661342)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_24 : checkProfileFor 3301 true 24 8 4 ivs_Up_8_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_24) (mask := mask_Up_8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Up_8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_24_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_24_12.symm | inr hi => subst hi; exact hst_Up_8_4_24_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_25_4 : statsWU 185 55 25 = (127751, 13518635, 4536610, 1706662685) := by decide +kernel
private theorem hst_Up_8_4_25_6 : statsWU 230 74 34 = (278390, 36991430, 13300630, 5821961460) := by decide +kernel
private theorem hst_Up_8_4_25_12 : statsWU 185 63 27 = (160062, 17233860, 6452544, 2188239718) := by decide +kernel
private theorem hst_Up_8_4_25_13 : statsWU 205 72 30 = (226610, 27150544, 10401988, 3825094154) := by decide +kernel
private def ivs_Up_8_4_25 : List AQInterval := [⟨6,245,3,3258767,3395469,0,0,0⟩,⟨4,191,2,3395470,3620913,6094241766,5990109857,0⟩,⟨12,194,2,3620914,4046884,8930690778,8805565906,0⟩,⟨13,212,2,4046885,4513644,25126081224,24953177005,0⟩,⟨13,218,2,4513645,4770000,7429081224,7260860811,0⟩]
private def mask_Up_8_4_25 (i : Nat) : Bool := (i == 4) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Up_8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (127751, 13518635, 4536610, 1706662685)
  | 6 => (278390, 36991430, 13300630, 5821961460)
  | 12 => (160062, 17233860, 6452544, 2188239718)
  | 13 => (226610, 27150544, 10401988, 3825094154)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_25 : checkProfileFor 3301 true 25 8 4 ivs_Up_8_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_25) (mask := mask_Up_8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Up_8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_25_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_25_12.symm | inr hi => subst hi; exact hst_Up_8_4_25_13.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_26_0 : statsWU 204 67 29 = (200655, 23709855, 8624695, 3313558755) := by decide +kernel
private theorem hst_Up_8_4_26_1 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) := by decide +kernel
private theorem hst_Up_8_4_26_4 : statsWU 184 55 25 = (126945, 13369525, 4507295, 1679077335) := by decide +kernel
private theorem hst_Up_8_4_26_12 : statsWU 184 63 27 = (159026, 17042200, 6409578, 2152782618) := by decide +kernel
private def ivs_Up_8_4_26 : List AQInterval := [⟨4,192,2,3389838,3659016,6515739693,6410673246,0⟩,⟨12,194,2,3659017,4035547,8813690778,8688596872,0⟩,⟨1,191,2,4035548,4419153,0,0,0⟩,⟨0,217,2,4419154,4770000,7592617291,7438672204,0⟩]
private def mask_Up_8_4_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Up_8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200655, 23709855, 8624695, 3313558755)
  | 1 => (158175, 16226720, 6583990, 1947172730)
  | 4 => (126945, 13369525, 4507295, 1679077335)
  | 12 => (159026, 17042200, 6409578, 2152782618)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_26 : checkProfileFor 3301 true 26 8 4 ivs_Up_8_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_26) (mask := mask_Up_8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_26_4.symm | inr hi => subst hi; exact hst_Up_8_4_26_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_27_0 : statsWU 203 67 29 = (199485, 23471175, 8573030, 3264868035) := by decide +kernel
private theorem hst_Up_8_4_27_1 : statsWU 173 65 29 = (157065, 16033580, 6536315, 1913566370) := by decide +kernel
private theorem hst_Up_8_4_27_12 : statsWU 183 63 27 = (157990, 16851576, 6366612, 2117707802) := by decide +kernel
private def ivs_Up_8_4_27 : List AQInterval := [⟨12,193,2,3520909,3874609,13855188239,13727752033,0⟩,⟨1,189,2,3874610,4243014,1991694272,1869793040,0⟩,⟨0,215,2,4243015,4715101,12736117291,12580810891,0⟩,⟨0,220,2,4715102,4770000,0,0,0⟩]
private def mask_Up_8_4_27 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199485, 23471175, 8573030, 3264868035)
  | 1 => (157065, 16033580, 6536315, 1913566370)
  | 12 => (157990, 16851576, 6366612, 2117707802)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_27 : checkProfileFor 3301 true 27 8 4 ivs_Up_8_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_27) (mask := mask_Up_8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_27_1.symm | inr hi => subst hi; exact hst_Up_8_4_27_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_28_0 : statsWU 202 67 29 = (198315, 23233665, 8521365, 3216653505) := by decide +kernel
private theorem hst_Up_8_4_28_1 : statsWU 172 65 29 = (155955, 15841550, 6488640, 1880345180) := by decide +kernel
private theorem hst_Up_8_4_28_12 : statsWU 182 63 27 = (156954, 16661988, 6323646, 2083013198) := by decide +kernel
private def ivs_Up_8_4_28 : List AQInterval := [⟨12,195,2,3651980,4078451,9193188239,9066985909,0⟩,⟨1,192,2,4078452,4457645,0,0,0⟩,⟨0,217,2,4457646,4770000,7471117291,7317204361,0⟩]
private def mask_Up_8_4_28 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198315, 23233665, 8521365, 3216653505)
  | 1 => (155955, 15841550, 6488640, 1880345180)
  | 12 => (156954, 16661988, 6323646, 2083013198)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_28 : checkProfileFor 3301 true 28 8 4 ivs_Up_8_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_28) (mask := mask_Up_8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_8_4_28_1.symm | inr hi => subst hi; exact hst_Up_8_4_28_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_29_0 : statsWU 201 67 29 = (197145, 22997325, 8469700, 3168912825) := by decide +kernel
private theorem hst_Up_8_4_29_12 : statsWU 181 63 27 = (155918, 16473436, 6280680, 2048696734) := by decide +kernel
private def ivs_Up_8_4_29 : List AQInterval := [⟨12,197,2,3783051,4269133,4531188239,4406219785,0⟩,⟨0,215,2,4269134,4695183,12554617291,12399358928,0⟩,⟨0,220,2,4695184,4770000,0,0,0⟩]
private def mask_Up_8_4_29 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Up_8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197145, 22997325, 8469700, 3168912825)
  | 12 => (155918, 16473436, 6280680, 2048696734)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_29 : checkProfileFor 3301 true 29 8 4 ivs_Up_8_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_29) (mask := mask_Up_8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_29_0.symm | inr hi => subst hi; exact hst_Up_8_4_29_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_30_0 : statsWU 200 67 29 = (195975, 22762155, 8418035, 3121643655) := by decide +kernel
private theorem hst_Up_8_4_30_12 : statsWU 180 63 27 = (154882, 16285920, 6237714, 2014756338) := by decide +kernel
private def ivs_Up_8_4_30 : List AQInterval := [⟨12,198,2,3914122,4315586,4967685711,4841598114,0⟩,⟨0,216,2,4315587,4770000,6412120150,6259622525,0⟩]
private def mask_Up_8_4_30 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Up_8_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195975, 22762155, 8418035, 3121643655)
  | 12 => (154882, 16285920, 6237714, 2014756338)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_30 : checkProfileFor 3301 true 30 8 4 ivs_Up_8_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_30) (mask := mask_Up_8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_30_0.symm | inr hi => subst hi; exact hst_Up_8_4_30_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_31_0 : statsWU 199 67 29 = (194805, 22528155, 8366370, 3074843655) := by decide +kernel
private theorem hst_Up_8_4_31_12 : statsWU 179 63 27 = (153846, 16099440, 6194748, 1981189938) := by decide +kernel
private def ivs_Up_8_4_31 : List AQInterval := [⟨12,200,2,4045193,4495061,305685711,180831990,0⟩,⟨0,218,2,4495062,4770000,1147120150,996015995,0⟩]
private def mask_Up_8_4_31 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Up_8_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194805, 22528155, 8366370, 3074843655)
  | 12 => (153846, 16099440, 6194748, 1981189938)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_31 : checkProfileFor 3301 true 31 8 4 ivs_Up_8_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_31) (mask := mask_Up_8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Up_8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_8_4_31_0.symm | inr hi => subst hi; exact hst_Up_8_4_31_12.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_32_0 : statsWU 198 67 29 = (193635, 22295325, 8314705, 3028510485) := by decide +kernel
private def ivs_Up_8_4_32 : List AQInterval := [⟨0,214,2,4176264,4599391,11324620150,11170822350,0⟩,⟨0,219,2,4599392,4770000,1907617291,1755176834,0⟩]
private def mask_Up_8_4_32 (i : Nat) : Bool := (i == 0)
private def pSt_Up_8_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193635, 22295325, 8314705, 3028510485)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_32 : checkProfileFor 3301 true 32 8 4 ivs_Up_8_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_32) (mask := mask_Up_8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Up_8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_4_32_0.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_33_0 : statsWU 197 67 29 = (192465, 22063665, 8263040, 2982641805) := by decide +kernel
private def ivs_Up_8_4_33 : List AQInterval := [⟨0,216,2,4307335,4770000,6059620150,5907215820,0⟩]
private def mask_Up_8_4_33 (i : Nat) : Bool := (i == 0)
private def pSt_Up_8_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192465, 22063665, 8263040, 2982641805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_33 : checkProfileFor 3301 true 33 8 4 ivs_Up_8_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_33) (mask := mask_Up_8_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Up_8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_4_33_0.symm)
    (by decide +kernel)

private theorem hst_Up_8_4_34_0 : statsWU 196 67 29 = (191295, 21833175, 8211375, 2937235275) := by decide +kernel
private def ivs_Up_8_4_34 : List AQInterval := [⟨0,217,2,4438406,4770000,6698617291,6544908816,0⟩]
private def mask_Up_8_4_34 (i : Nat) : Bool := (i == 0)
private def pSt_Up_8_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191295, 21833175, 8211375, 2937235275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_8_4_34 : checkProfileFor 3301 true 34 8 4 ivs_Up_8_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_8_4) (ySt := yStLit) (pSt := pSt_Up_8_4_34) (mask := mask_Up_8_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Up_8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_8_4_34_0.symm)
    (by decide +kernel)

theorem groupUp_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Up_8_4_4, hpr_Up_8_4_4⟩
  | 5 => exact ⟨ivs_Up_8_4_5, hpr_Up_8_4_5⟩
  | 6 => exact ⟨ivs_Up_8_4_6, hpr_Up_8_4_6⟩
  | 7 => exact ⟨ivs_Up_8_4_7, hpr_Up_8_4_7⟩
  | 8 => exact ⟨ivs_Up_8_4_8, hpr_Up_8_4_8⟩
  | 9 => exact ⟨ivs_Up_8_4_9, hpr_Up_8_4_9⟩
  | 10 => exact ⟨ivs_Up_8_4_10, hpr_Up_8_4_10⟩
  | 11 => exact ⟨ivs_Up_8_4_11, hpr_Up_8_4_11⟩
  | 12 => exact ⟨ivs_Up_8_4_12, hpr_Up_8_4_12⟩
  | 13 => exact ⟨ivs_Up_8_4_13, hpr_Up_8_4_13⟩
  | 14 => exact ⟨ivs_Up_8_4_14, hpr_Up_8_4_14⟩
  | 15 => exact ⟨ivs_Up_8_4_15, hpr_Up_8_4_15⟩
  | 16 => exact ⟨ivs_Up_8_4_16, hpr_Up_8_4_16⟩
  | 17 => exact ⟨ivs_Up_8_4_17, hpr_Up_8_4_17⟩
  | 18 => exact ⟨ivs_Up_8_4_18, hpr_Up_8_4_18⟩
  | 19 => exact ⟨ivs_Up_8_4_19, hpr_Up_8_4_19⟩
  | 20 => exact ⟨ivs_Up_8_4_20, hpr_Up_8_4_20⟩
  | 21 => exact ⟨ivs_Up_8_4_21, hpr_Up_8_4_21⟩
  | 22 => exact ⟨ivs_Up_8_4_22, hpr_Up_8_4_22⟩
  | 23 => exact ⟨ivs_Up_8_4_23, hpr_Up_8_4_23⟩
  | 24 => exact ⟨ivs_Up_8_4_24, hpr_Up_8_4_24⟩
  | 25 => exact ⟨ivs_Up_8_4_25, hpr_Up_8_4_25⟩
  | 26 => exact ⟨ivs_Up_8_4_26, hpr_Up_8_4_26⟩
  | 27 => exact ⟨ivs_Up_8_4_27, hpr_Up_8_4_27⟩
  | 28 => exact ⟨ivs_Up_8_4_28, hpr_Up_8_4_28⟩
  | 29 => exact ⟨ivs_Up_8_4_29, hpr_Up_8_4_29⟩
  | 30 => exact ⟨ivs_Up_8_4_30, hpr_Up_8_4_30⟩
  | 31 => exact ⟨ivs_Up_8_4_31, hpr_Up_8_4_31⟩
  | 32 => exact ⟨ivs_Up_8_4_32, hpr_Up_8_4_32⟩
  | 33 => exact ⟨ivs_Up_8_4_33, hpr_Up_8_4_33⟩
  | 34 => exact ⟨ivs_Up_8_4_34, hpr_Up_8_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
