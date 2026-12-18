import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_9_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB179, yT179)
  | 3 => (yB217, yT217)
  | 4 => (yB250, yT250)
  | 8 => (yB276, yT276)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_9_2_7_0 : statsWU 223 66 31 = (220032, 28052832, 9406928, 4266669408) := by decide +kernel
private theorem hst_Hi_9_2_7_3 : statsWU 209 60 31 = (172980, 20594230, 6737540, 2932693310) := by decide +kernel
private theorem hst_Hi_9_2_7_4 : statsWU 203 54 27 = (138768, 15907164, 4871034, 2194772524) := by decide +kernel
private def ivs_Hi_9_2_7 : List AQInterval := [⟨4,173,3,897688,1231482,0,0,0⟩,⟨3,179,3,1231483,1441128,2270526818,2082072506,0⟩,⟨3,183,3,1441129,1611162,0,0,0⟩,⟨0,196,3,1611163,1841167,17937915285,17701035707,0⟩,⟨0,199,3,1841168,2078582,2664928082,2437171167,0⟩,⟨0,204,3,2078583,2318527,0,0,0⟩,⟨0,208,3,2318528,2464904,0,0,0⟩,⟨4,181,2,2464905,2838467,14840741766,14734294950,0⟩,⟨0,200,2,2838468,3447487,48926614442,48760598570,0⟩,⟨0,171,0,3447488,4770000,0,0,0⟩]
private def mask_Hi_9_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220032, 28052832, 9406928, 4266669408)
  | 3 => (172980, 20594230, 6737540, 2932693310)
  | 4 => (138768, 15907164, 4871034, 2194772524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_7 : checkProfileFor 0 true 7 9 2 ivs_Hi_9_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_7) (mask := mask_Hi_9_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Hi_9_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_7_3.symm | inr hi => subst hi; exact hst_Hi_9_2_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_8_0 : statsWU 222 66 31 = (218880, 27795936, 9356512, 4209381600) := by decide +kernel
private theorem hst_Hi_9_2_8_3 : statsWU 208 60 31 = (172019, 20393381, 6699255, 2890715869) := by decide +kernel
private theorem hst_Hi_9_2_8_4 : statsWU 202 54 27 = (137984, 15748012, 4842936, 2162464668) := by decide +kernel
private theorem hst_Hi_9_2_8_8 : statsWU 187 49 23 = (105948, 11168820, 3367716, 1419144624) := by decide +kernel
private def ivs_Hi_9_2_8 : List AQInterval := [⟨3,180,3,1028759,1412312,8774512236,8578547478,0⟩,⟨3,182,3,1412313,1569171,0,0,0⟩,⟨0,195,3,1569172,1787338,17400919535,17165869333,0⟩,⟨0,199,3,1787339,2024640,11025915285,10790865083,0⟩,⟨0,203,3,2024641,2269381,0,0,0⟩,⟨0,207,3,2269382,2424304,0,0,0⟩,⟨8,170,2,2424305,2781964,4051297609,3969876085,0⟩,⟨4,184,2,2781965,3145303,7375243845,7271598261,0⟩,⟨0,169,0,3145304,4770000,0,0,0⟩]
private def mask_Hi_9_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 27795936, 9356512, 4209381600)
  | 3 => (172019, 20393381, 6699255, 2890715869)
  | 4 => (137984, 15748012, 4842936, 2162464668)
  | 8 => (105948, 11168820, 3367716, 1419144624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_8 : checkProfileFor 0 true 8 9 2 ivs_Hi_9_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_8) (mask := mask_Hi_9_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_8_4.symm | inr hi => subst hi; exact hst_Hi_9_2_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_9_0 : statsWU 221 66 31 = (217728, 27540192, 9306096, 4152606432) := by decide +kernel
private theorem hst_Hi_9_2_9_3 : statsWU 207 60 31 = (171058, 20193493, 6660970, 2849139165) := by decide +kernel
private theorem hst_Hi_9_2_9_4 : statsWU 201 54 27 = (137200, 15589644, 4814838, 2130474332) := by decide +kernel
private theorem hst_Hi_9_2_9_8 : statsWU 186 49 23 = (105300, 11047644, 3346688, 1396484712) := by decide +kernel
private def ivs_Hi_9_2_9 : List AQInterval := [⟨3,182,3,1159830,1541510,2795515857,2602571078,0⟩,⟨0,195,3,1541511,1779648,17351419535,17116382434,0⟩,⟨0,198,3,1779649,1974502,10488919535,10255698709,0⟩,⟨0,202,3,1974503,2218234,0,0,0⟩,⟨0,206,3,2218235,2381611,0,0,0⟩,⟨8,169,2,2381612,2714561,3763299361,3682649605,0⟩,⟨4,184,2,2714562,3137209,7375243845,7271598261,0⟩,⟨0,203,2,3137210,3703145,37648117291,37486217515,0⟩,⟨0,170,0,3703146,4770000,0,0,0⟩]
private def mask_Hi_9_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217728, 27540192, 9306096, 4152606432)
  | 3 => (171058, 20193493, 6660970, 2849139165)
  | 4 => (137200, 15589644, 4814838, 2130474332)
  | 8 => (105300, 11047644, 3346688, 1396484712)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_9 : checkProfileFor 0 true 9 9 2 ivs_Hi_9_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_9) (mask := mask_Hi_9_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_9_4.symm | inr hi => subst hi; exact hst_Hi_9_2_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_10_0 : statsWU 220 66 31 = (216576, 27285600, 9255680, 4096341600) := by decide +kernel
private theorem hst_Hi_9_2_10_3 : statsWU 206 60 31 = (170097, 19994566, 6622685, 2807961276) := by decide +kernel
private theorem hst_Hi_9_2_10_4 : statsWU 200 54 27 = (136416, 15432060, 4786740, 2098799948) := by decide +kernel
private theorem hst_Hi_9_2_10_8 : statsWU 185 49 23 = (104652, 10927116, 3325660, 1374066504) := by decide +kernel
private def ivs_Hi_9_2_10 : List AQInterval := [⟨3,185,3,1290901,1647497,0,0,0⟩,⟨0,196,3,1647498,1868109,9521428082,9291856480,0⟩,⟨0,200,3,1868110,2105339,3099923801,2870352199,0⟩,⟨0,204,3,2105340,2297233,0,0,0⟩,⟨0,208,3,2297234,2438596,0,0,0⟩,⟨8,170,2,2438597,2766755,4051297609,3969876085,0⟩,⟨4,184,2,2766756,3129231,7375243845,7271598261,0⟩,⟨3,193,2,3129232,3575123,12364188230,12237143069,0⟩,⟨0,169,0,3575124,4770000,0,0,0⟩]
private def mask_Hi_9_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216576, 27285600, 9255680, 4096341600)
  | 3 => (170097, 19994566, 6622685, 2807961276)
  | 4 => (136416, 15432060, 4786740, 2098799948)
  | 8 => (104652, 10927116, 3325660, 1374066504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_10 : checkProfileFor 0 true 10 9 2 ivs_Hi_9_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_10) (mask := mask_Hi_9_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_10_4.symm | inr hi => subst hi; exact hst_Hi_9_2_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_11_0 : statsWU 219 66 31 = (215424, 27032160, 9205264, 4040584800) := by decide +kernel
private theorem hst_Hi_9_2_11_3 : statsWU 205 60 31 = (169136, 19796600, 6584400, 2767180280) := by decide +kernel
private theorem hst_Hi_9_2_11_4 : statsWU 199 54 27 = (135632, 15275260, 4758642, 2067439948) := by decide +kernel
private theorem hst_Hi_9_2_11_8 : statsWU 184 49 23 = (104004, 10807236, 3304632, 1351888704) := by decide +kernel
private def ivs_Hi_9_2_11 : List AQInterval := [⟨3,187,3,1421972,1657471,0,0,0⟩,⟨0,196,3,1657472,1860211,9485428082,9255866008,0⟩,⟨0,200,3,1860212,2098579,3063923801,2834361727,0⟩,⟨0,204,3,2098580,2289696,0,0,0⟩,⟨0,207,3,2289697,2399289,0,0,0⟩,⟨8,169,2,2399290,2699382,3763299361,3682649605,0⟩,⟨4,184,2,2699383,3121369,7375243845,7271598261,0⟩,⟨3,193,2,3121370,3564125,12364188230,12237143069,0⟩,⟨0,208,2,3564126,4110464,28190614442,28030086698,0⟩,⟨0,170,0,4110465,4770000,0,0,0⟩]
private def mask_Hi_9_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215424, 27032160, 9205264, 4040584800)
  | 3 => (169136, 19796600, 6584400, 2767180280)
  | 4 => (135632, 15275260, 4758642, 2067439948)
  | 8 => (104004, 10807236, 3304632, 1351888704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_11 : checkProfileFor 0 true 11 9 2 ivs_Hi_9_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_11) (mask := mask_Hi_9_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_11_4.symm | inr hi => subst hi; exact hst_Hi_9_2_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_12_0 : statsWU 218 66 31 = (214272, 26779872, 9154848, 3985333728) := by decide +kernel
private theorem hst_Hi_9_2_12_3 : statsWU 204 60 31 = (168175, 19599595, 6546115, 2726794255) := by decide +kernel
private theorem hst_Hi_9_2_12_4 : statsWU 198 54 27 = (134848, 15119244, 4730544, 2036392764) := by decide +kernel
private theorem hst_Hi_9_2_12_8 : statsWU 183 49 23 = (103356, 10688004, 3283604, 1329950016) := by decide +kernel
private def ivs_Hi_9_2_12 : List AQInterval := [⟨0,199,3,1553043,1917739,18780902641,18538780281,0⟩,⟨0,201,3,1917740,2136509,3462919535,3231558257,0⟩,⟨0,205,3,2136510,2321432,0,0,0⟩,⟨8,169,2,2321433,2630772,7262795862,7179830802,0⟩,⟨4,183,2,2630773,2987094,11312741766,11207228694,0⟩,⟨4,187,2,2987095,3354525,4256741766,4153096182,0⟩,⟨3,195,2,3354526,3747387,8039688230,7913787620,0⟩,⟨0,210,2,3747388,4279362,23006614442,22847458730,0⟩,⟨0,170,0,4279363,4770000,0,0,0⟩]
private def mask_Hi_9_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214272, 26779872, 9154848, 3985333728)
  | 3 => (168175, 19599595, 6546115, 2726794255)
  | 4 => (134848, 15119244, 4730544, 2036392764)
  | 8 => (103356, 10688004, 3283604, 1329950016)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_12 : checkProfileFor 0 true 12 9 2 ivs_Hi_9_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_12) (mask := mask_Hi_9_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_12_4.symm | inr hi => subst hi; exact hst_Hi_9_2_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_13_0 : statsWU 217 66 31 = (213120, 26528736, 9104432, 3930586080) := by decide +kernel
private theorem hst_Hi_9_2_13_3 : statsWU 203 60 31 = (167214, 19403551, 6507830, 2686801279) := by decide +kernel
private theorem hst_Hi_9_2_13_4 : statsWU 197 54 27 = (134064, 14964012, 4702446, 2005656828) := by decide +kernel
private theorem hst_Hi_9_2_13_8 : statsWU 182 49 23 = (102708, 10569420, 3262576, 1308249144) := by decide +kernel
private def ivs_Hi_9_2_13 : List AQInterval := [⟨0,201,3,1684114,2065179,11447406837,11208891222,0⟩,⟨0,203,3,2065180,2232924,0,0,0⟩,⟨0,206,3,2232925,2348145,0,0,0⟩,⟨8,169,2,2348146,2684692,3763299361,3682649605,0⟩,⟨4,183,2,2684693,2978667,11312741766,11207228694,0⟩,⟨4,187,2,2978668,3346898,4256741766,4153096182,0⟩,⟨3,195,2,3346899,3739327,8039688230,7913787620,0⟩,⟨0,210,2,3739328,4243499,23006614442,22847458730,0⟩,⟨0,169,0,4243500,4770000,0,0,0⟩]
private def mask_Hi_9_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213120, 26528736, 9104432, 3930586080)
  | 3 => (167214, 19403551, 6507830, 2686801279)
  | 4 => (134064, 14964012, 4702446, 2005656828)
  | 8 => (102708, 10569420, 3262576, 1308249144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_13 : checkProfileFor 0 true 13 9 2 ivs_Hi_9_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_13) (mask := mask_Hi_9_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_13_4.symm | inr hi => subst hi; exact hst_Hi_9_2_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_14_0 : statsWU 216 66 31 = (211968, 26278752, 9054016, 3876339552) := by decide +kernel
private theorem hst_Hi_9_2_14_3 : statsWU 202 60 31 = (166253, 19208468, 6469545, 2647199430) := by decide +kernel
private theorem hst_Hi_9_2_14_4 : statsWU 196 54 27 = (133280, 14809564, 4674348, 1975230572) := by decide +kernel
private theorem hst_Hi_9_2_14_8 : statsWU 181 49 23 = (102060, 10451484, 3241548, 1286784792) := by decide +kernel
private def ivs_Hi_9_2_14 : List AQInterval := [⟨0,203,3,1815185,2200625,4115411052,3880509328,0⟩,⟨0,206,3,2200626,2338643,0,0,0⟩,⟨8,169,2,2338644,2677534,3763299361,3682649605,0⟩,⟨4,183,2,2677535,2970371,11312741766,11207228694,0⟩,⟨4,187,2,2970372,3339385,4256741766,4153096182,0⟩,⟨3,195,2,3339386,3731371,8039688230,7913787620,0⟩,⟨0,209,2,3731372,4154959,22096117291,21938333611,0⟩,⟨0,168,0,4154960,4770000,0,0,0⟩]
private def mask_Hi_9_2_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211968, 26278752, 9054016, 3876339552)
  | 3 => (166253, 19208468, 6469545, 2647199430)
  | 4 => (133280, 14809564, 4674348, 1975230572)
  | 8 => (102060, 10451484, 3241548, 1286784792)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_14 : checkProfileFor 0 true 14 9 2 ivs_Hi_9_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_14) (mask := mask_Hi_9_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_14_4.symm | inr hi => subst hi; exact hst_Hi_9_2_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_15_0 : statsWU 215 66 31 = (210816, 26029920, 9003600, 3822591840) := by decide +kernel
private theorem hst_Hi_9_2_15_3 : statsWU 201 60 31 = (165292, 19014346, 6431260, 2607986786) := by decide +kernel
private theorem hst_Hi_9_2_15_4 : statsWU 195 54 27 = (132496, 14655900, 4646250, 1945112428) := by decide +kernel
private theorem hst_Hi_9_2_15_8 : statsWU 180 49 23 = (101412, 10334196, 3220520, 1265555664) := by decide +kernel
private def ivs_Hi_9_2_15 : List AQInterval := [⟨0,206,3,1946256,2274265,5123398465,4883232918,0⟩,⟨8,168,2,2274266,2550677,6967297609,6885104317,0⟩,⟨4,182,2,2550678,2897022,10903243845,10798664517,0⟩,⟨4,186,2,2897023,3272831,3847243845,3744532005,0⟩,⟨3,194,2,3272832,3660270,7417190698,7292434639,0⟩,⟨3,199,2,3660271,4077645,0,0,0⟩,⟨0,213,2,4077646,4545447,11728117291,11573077675,0⟩,⟨0,169,0,4545448,4770000,0,0,0⟩]
private def mask_Hi_9_2_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210816, 26029920, 9003600, 3822591840)
  | 3 => (165292, 19014346, 6431260, 2607986786)
  | 4 => (132496, 14655900, 4646250, 1945112428)
  | 8 => (101412, 10334196, 3220520, 1265555664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_15 : checkProfileFor 0 true 15 9 2 ivs_Hi_9_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_15) (mask := mask_Hi_9_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_15_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_15_4.symm | inr hi => subst hi; exact hst_Hi_9_2_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_16_0 : statsWU 214 66 31 = (209664, 25782240, 8953184, 3769340640) := by decide +kernel
private theorem hst_Hi_9_2_16_3 : statsWU 200 60 31 = (164331, 18821185, 6392975, 2569161425) := by decide +kernel
private theorem hst_Hi_9_2_16_4 : statsWU 194 54 27 = (131712, 14503020, 4618152, 1915300828) := by decide +kernel
private theorem hst_Hi_9_2_16_8 : statsWU 179 49 23 = (100764, 10217556, 3199492, 1244560464) := by decide +kernel
private def ivs_Hi_9_2_16 : List AQInterval := [⟨0,208,3,2077327,2364426,0,0,0⟩,⟨8,169,2,2364427,2661909,3763299361,3682649605,0⟩,⟨4,183,2,2661910,2954174,11312741766,11207228694,0⟩,⟨4,186,2,2954175,3265430,3847243845,3744532005,0⟩,⟨3,194,2,3265431,3651384,7417190698,7292434639,0⟩,⟨3,199,2,3651385,4069851,0,0,0⟩,⟨0,213,2,4069852,4537248,11728117291,11573077675,0⟩,⟨0,168,0,4537249,4770000,0,0,0⟩]
private def mask_Hi_9_2_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209664, 25782240, 8953184, 3769340640)
  | 3 => (164331, 18821185, 6392975, 2569161425)
  | 4 => (131712, 14503020, 4618152, 1915300828)
  | 8 => (100764, 10217556, 3199492, 1244560464)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_16 : checkProfileFor 0 true 16 9 2 ivs_Hi_9_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_16) (mask := mask_Hi_9_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_16_4.symm | inr hi => subst hi; exact hst_Hi_9_2_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_17_0 : statsWU 213 66 31 = (208512, 25535712, 8902768, 3716583648) := by decide +kernel
private theorem hst_Hi_9_2_17_3 : statsWU 199 60 31 = (163370, 18628985, 6354690, 2530721425) := by decide +kernel
private theorem hst_Hi_9_2_17_4 : statsWU 193 54 27 = (130928, 14350924, 4590054, 1885794204) := by decide +kernel
private theorem hst_Hi_9_2_17_8 : statsWU 178 49 23 = (100116, 10101564, 3178464, 1223797896) := by decide +kernel
private def ivs_Hi_9_2_17 : List AQInterval := [⟨0,211,3,2208398,2364943,0,0,0⟩,⟨8,169,2,2364944,2654089,3763299361,3682649605,0⟩,⟨4,183,2,2654090,2946222,11311241766,11205729091,0⟩,⟨4,186,2,2946223,3257931,3847243845,3744532005,0⟩,⟨3,194,2,3257932,3642614,7417190698,7292434639,0⟩,⟨3,199,2,3642615,4062160,0,0,0⟩,⟨0,213,2,4062161,4529098,11728117291,11573077675,0⟩,⟨0,218,2,4529099,4770000,0,0,0⟩]
private def mask_Hi_9_2_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208512, 25535712, 8902768, 3716583648)
  | 3 => (163370, 18628985, 6354690, 2530721425)
  | 4 => (130928, 14350924, 4590054, 1885794204)
  | 8 => (100116, 10101564, 3178464, 1223797896)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_17 : checkProfileFor 0 true 17 9 2 ivs_Hi_9_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_17) (mask := mask_Hi_9_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_17_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_17_4.symm | inr hi => subst hi; exact hst_Hi_9_2_17_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_18_0 : statsWU 212 66 31 = (207360, 25290336, 8852352, 3664318560) := by decide +kernel
private theorem hst_Hi_9_2_18_3 : statsWU 198 60 31 = (162409, 18437746, 6316405, 2492664864) := by decide +kernel
private theorem hst_Hi_9_2_18_4 : statsWU 192 54 27 = (130144, 14199612, 4561956, 1856590988) := by decide +kernel
private theorem hst_Hi_9_2_18_8 : statsWU 177 49 23 = (99468, 9986220, 3157436, 1203266664) := by decide +kernel
private def ivs_Hi_9_2_18 : List AQInterval := [⟨8,170,2,2339469,2707496,4045297609,3963877673,0⟩,⟨4,184,2,2707497,3065626,7375243845,7271598261,0⟩,⟨4,188,2,3065627,3424671,319243845,217465749,0⟩,⟨3,196,2,3424672,3823816,3092690698,2969079190,0⟩,⟨0,210,2,3823817,4257372,16016620150,15861580534,0⟩,⟨0,215,2,4257373,4712316,6544117291,6390449707,0⟩,⟨0,221,2,4712317,4770000,0,0,0⟩]
private def mask_Hi_9_2_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207360, 25290336, 8852352, 3664318560)
  | 3 => (162409, 18437746, 6316405, 2492664864)
  | 4 => (130144, 14199612, 4561956, 1856590988)
  | 8 => (99468, 9986220, 3157436, 1203266664)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_18 : checkProfileFor 0 true 18 9 2 ivs_Hi_9_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_18) (mask := mask_Hi_9_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_18_4.symm | inr hi => subst hi; exact hst_Hi_9_2_18_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_19_0 : statsWU 211 66 31 = (206208, 25046112, 8801936, 3612543072) := by decide +kernel
private theorem hst_Hi_9_2_19_3 : statsWU 197 60 31 = (161448, 18247468, 6278120, 2454989820) := by decide +kernel
private theorem hst_Hi_9_2_19_4 : statsWU 191 54 27 = (129360, 14049084, 4533858, 1827689612) := by decide +kernel
private theorem hst_Hi_9_2_19_8 : statsWU 176 49 23 = (98820, 9871524, 3136408, 1182965472) := by decide +kernel
private def ivs_Hi_9_2_19 : List AQInterval := [⟨8,172,2,2470540,2800047,4598794121,4515842956,0⟩,⟨4,185,2,2800048,3120333,7778741766,7674164026,0⟩,⟨4,188,2,3120334,3416823,319243845,217465749,0⟩,⟨3,196,2,3416824,3815482,3091190698,2967579587,0⟩,⟨0,210,2,3815483,4248429,16015120150,15860080931,0⟩,⟨0,215,2,4248430,4704908,6544117291,6390449707,0⟩,⟨0,221,2,4704909,4770000,0,0,0⟩]
private def mask_Hi_9_2_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_9_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206208, 25046112, 8801936, 3612543072)
  | 3 => (161448, 18247468, 6278120, 2454989820)
  | 4 => (129360, 14049084, 4533858, 1827689612)
  | 8 => (98820, 9871524, 3136408, 1182965472)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_19 : checkProfileFor 0 true 19 9 2 ivs_Hi_9_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_19) (mask := mask_Hi_9_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_250.symm | inr hi => subst hi; exact hyWU_276.symm)
    (by intro i hi; unfold mask_Hi_9_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_19_4.symm | inr hi => subst hi; exact hst_Hi_9_2_19_8.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_20_0 : statsWU 210 66 31 = (205056, 24803040, 8751520, 3561254880) := by decide +kernel
private theorem hst_Hi_9_2_20_3 : statsWU 196 60 31 = (160487, 18058151, 6239835, 2417694371) := by decide +kernel
private theorem hst_Hi_9_2_20_4 : statsWU 190 54 27 = (128576, 13899340, 4505760, 1799088508) := by decide +kernel
private def ivs_Hi_9_2_20 : List AQInterval := [⟨4,184,2,2601611,2979323,11678739693,11572306772,0⟩,⟨4,187,2,2979324,3293671,4250741766,4147097770,0⟩,⟨3,195,2,3293672,3681906,8009688230,7883795560,0⟩,⟨3,199,2,3681907,4039098,0,0,0⟩,⟨0,213,2,4039099,4505263,11722117291,11567079263,0⟩,⟨0,218,2,4505264,4770000,0,0,0⟩]
private def mask_Hi_9_2_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205056, 24803040, 8751520, 3561254880)
  | 3 => (160487, 18058151, 6239835, 2417694371)
  | 4 => (128576, 13899340, 4505760, 1799088508)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_20 : checkProfileFor 0 true 20 9 2 ivs_Hi_9_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_20) (mask := mask_Hi_9_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Hi_9_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_20_3.symm | inr hi => subst hi; exact hst_Hi_9_2_20_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_21_0 : statsWU 209 66 31 = (203904, 24561120, 8701104, 3510451680) := by decide +kernel
private theorem hst_Hi_9_2_21_3 : statsWU 195 60 31 = (159526, 17869795, 6201550, 2380776595) := by decide +kernel
private theorem hst_Hi_9_2_21_4 : statsWU 189 54 27 = (127792, 13750380, 4477662, 1770786108) := by decide +kernel
private def ivs_Hi_9_2_21 : List AQInterval := [⟨4,185,2,2732682,3105119,7754741766,7650170378,0⟩,⟨4,188,2,3105120,3400912,317743845,215966146,0⟩,⟨3,196,2,3400913,3732951,8590185770,8463162841,0⟩,⟨3,200,2,3732952,4093843,0,0,0⟩,⟨0,213,2,4093844,4497562,11713117291,11558081645,0⟩,⟨0,218,2,4497563,4770000,0,0,0⟩]
private def mask_Hi_9_2_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203904, 24561120, 8701104, 3510451680)
  | 3 => (159526, 17869795, 6201550, 2380776595)
  | 4 => (127792, 13750380, 4477662, 1770786108)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_21 : checkProfileFor 0 true 21 9 2 ivs_Hi_9_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_21) (mask := mask_Hi_9_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Hi_9_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_21_3.symm | inr hi => subst hi; exact hst_Hi_9_2_21_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_22_0 : statsWU 208 66 31 = (202752, 24320352, 8650688, 3460131168) := by decide +kernel
private theorem hst_Hi_9_2_22_3 : statsWU 194 60 31 = (158565, 17682400, 6163265, 2344234570) := by decide +kernel
private theorem hst_Hi_9_2_22_4 : statsWU 188 54 27 = (127008, 13602204, 4449564, 1742780844) := by decide +kernel
private def ivs_Hi_9_2_22 : List AQInterval := [⟨4,187,2,2863753,3201930,8504737626,8398324158,0⟩,⟨3,194,2,3201931,3529296,12818685770,12690543698,0⟩,⟨3,197,2,3529297,3853132,3662688230,3537946066,0⟩,⟨0,211,2,3853133,4289156,16859617291,16703219538,0⟩,⟨0,216,2,4289157,4738093,7424614442,7269582766,0⟩,⟨0,221,2,4738094,4770000,0,0,0⟩]
private def mask_Hi_9_2_22 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202752, 24320352, 8650688, 3460131168)
  | 3 => (158565, 17682400, 6163265, 2344234570)
  | 4 => (127008, 13602204, 4449564, 1742780844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_22 : checkProfileFor 0 true 22 9 2 ivs_Hi_9_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_22) (mask := mask_Hi_9_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Hi_9_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_22_3.symm | inr hi => subst hi; exact hst_Hi_9_2_22_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_23_0 : statsWU 207 66 31 = (201600, 24080736, 8600272, 3410291040) := by decide +kernel
private theorem hst_Hi_9_2_23_3 : statsWU 193 60 31 = (157604, 17495966, 6124980, 2308066374) := by decide +kernel
private theorem hst_Hi_9_2_23_4 : statsWU 187 54 27 = (126224, 13454812, 4421466, 1715071148) := by decide +kernel
private def ivs_Hi_9_2_23 : List AQInterval := [⟨4,188,2,2994824,3324050,4591239693,4486682597,0⟩,⟨3,195,2,3324051,3656844,7913688230,7787820968,0⟩,⟨3,199,2,3656845,4014528,0,0,0⟩,⟨0,213,2,4014529,4481172,11675617291,11520591570,0⟩,⟨0,218,2,4481173,4770000,0,0,0⟩]
private def mask_Hi_9_2_23 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201600, 24080736, 8600272, 3410291040)
  | 3 => (157604, 17495966, 6124980, 2308066374)
  | 4 => (126224, 13454812, 4421466, 1715071148)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_23 : checkProfileFor 0 true 23 9 2 ivs_Hi_9_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_23) (mask := mask_Hi_9_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Hi_9_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_23_3.symm | inr hi => subst hi; exact hst_Hi_9_2_23_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_24_0 : statsWU 206 66 31 = (200448, 23842272, 8549856, 3360928992) := by decide +kernel
private theorem hst_Hi_9_2_24_3 : statsWU 192 60 31 = (156643, 17310493, 6086695, 2272270085) := by decide +kernel
private theorem hst_Hi_9_2_24_4 : statsWU 186 54 27 = (125440, 13308204, 4393368, 1687655452) := by decide +kernel
private def ivs_Hi_9_2_24 : List AQInterval := [⟨4,190,2,3125895,3483208,1063239693,959616341,0⟩,⟨3,197,2,3483209,3837616,3589188230,3464465519,0⟩,⟨0,211,2,3837617,4271438,16786117291,16629738991,0⟩,⟨0,216,2,4271439,4723545,7370614442,7215597058,0⟩,⟨0,221,2,4723546,4770000,0,0,0⟩]
private def mask_Hi_9_2_24 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_9_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200448, 23842272, 8549856, 3360928992)
  | 3 => (156643, 17310493, 6086695, 2272270085)
  | 4 => (125440, 13308204, 4393368, 1687655452)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_24 : checkProfileFor 0 true 24 9 2 ivs_Hi_9_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_24) (mask := mask_Hi_9_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_217.symm | inr hi => subst hi; exact hyWU_250.symm)
    (by intro i hi; unfold mask_Hi_9_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_9_2_24_3.symm | inr hi => subst hi; exact hst_Hi_9_2_24_4.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_25_0 : statsWU 205 66 31 = (199296, 23604960, 8499440, 3312042720) := by decide +kernel
private theorem hst_Hi_9_2_25_3 : statsWU 191 60 31 = (155682, 17125981, 6048410, 2236843781) := by decide +kernel
private def ivs_Hi_9_2_25 : List AQInterval := [⟨3,196,2,3256966,3699961,8344185770,8217227949,0⟩,⟨3,199,2,3699962,3998200,0,0,0⟩,⟨0,212,2,3998201,4400005,10748620150,10594974798,0⟩,⟨0,217,2,4400006,4770000,1307617291,1155335634,0⟩]
private def mask_Hi_9_2_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199296, 23604960, 8499440, 3312042720)
  | 3 => (155682, 17125981, 6048410, 2236843781)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_25 : checkProfileFor 0 true 25 9 2 ivs_Hi_9_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_25) (mask := mask_Hi_9_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Hi_9_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_25_0.symm | inr hi => subst hi; exact hst_Hi_9_2_25_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_26_0 : statsWU 204 66 31 = (198144, 23368800, 8449024, 3263629920) := by decide +kernel
private theorem hst_Hi_9_2_26_3 : statsWU 190 60 31 = (154721, 16942430, 6010125, 2201785540) := by decide +kernel
private def ivs_Hi_9_2_26 : List AQInterval := [⟨3,197,2,3388037,3746009,8776183319,8648138115,0⟩,⟨3,200,2,3746010,4051905,0,0,0⟩,⟨0,213,2,4051906,4457297,11548117291,11393125315,0⟩,⟨0,218,2,4457298,4770000,2144614442,1990980206,0⟩]
private def mask_Hi_9_2_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198144, 23368800, 8449024, 3263629920)
  | 3 => (154721, 16942430, 6010125, 2201785540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_26 : checkProfileFor 0 true 26 9 2 ivs_Hi_9_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_26) (mask := mask_Hi_9_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Hi_9_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_26_0.symm | inr hi => subst hi; exact hst_Hi_9_2_26_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_27_0 : statsWU 203 66 31 = (196992, 23133792, 8398608, 3215688288) := by decide +kernel
private theorem hst_Hi_9_2_27_3 : statsWU 189 60 31 = (153760, 16759840, 5971840, 2167093440) := by decide +kernel
private def ivs_Hi_9_2_27 : List AQInterval := [⟨3,199,2,3519108,3921974,4451683319,4324782666,0⟩,⟨0,212,2,3921975,4308592,17393614442,17235944304,0⟩,⟨0,216,2,4308593,4769201,380620150,229718862,0⟩,⟨0,222,2,4769202,4770000,0,0,0⟩]
private def mask_Hi_9_2_27 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196992, 23133792, 8398608, 3215688288)
  | 3 => (153760, 16759840, 5971840, 2167093440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_27 : checkProfileFor 0 true 27 9 2 ivs_Hi_9_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_27) (mask := mask_Hi_9_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Hi_9_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_27_0.symm | inr hi => subst hi; exact hst_Hi_9_2_27_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_28_0 : statsWU 202 66 31 = (195840, 22899936, 8348192, 3168215520) := by decide +kernel
private theorem hst_Hi_9_2_28_3 : statsWU 188 60 31 = (152799, 16578211, 5933555, 2132765559) := by decide +kernel
private def ivs_Hi_9_2_28 : List AQInterval := [⟨3,201,2,3650179,4089616,127183319,1427217,0⟩,⟨0,213,2,4089617,4441604,11398117291,11243165015,0⟩,⟨0,217,2,4441605,4770000,1180117291,1027869379,0⟩]
private def mask_Hi_9_2_28 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195840, 22899936, 8348192, 3168215520)
  | 3 => (152799, 16578211, 5933555, 2132765559)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_28 : checkProfileFor 0 true 28 9 2 ivs_Hi_9_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_28) (mask := mask_Hi_9_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Hi_9_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_28_0.symm | inr hi => subst hi; exact hst_Hi_9_2_28_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_29_0 : statsWU 201 66 31 = (194688, 22667232, 8297776, 3121209312) := by decide +kernel
private theorem hst_Hi_9_2_29_3 : statsWU 187 60 31 = (151838, 16397543, 5895270, 2098799975) := by decide +kernel
private def ivs_Hi_9_2_29 : List AQInterval := [⟨3,202,2,3781250,4128114,0,0,0⟩,⟨0,214,2,4128115,4564309,5401120150,5248890103,0⟩,⟨0,219,2,4564310,4770000,0,0,0⟩]
private def mask_Hi_9_2_29 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Hi_9_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194688, 22667232, 8297776, 3121209312)
  | 3 => (151838, 16397543, 5895270, 2098799975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_29 : checkProfileFor 0 true 29 9 2 ivs_Hi_9_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_29) (mask := mask_Hi_9_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_217.symm)
    (by intro i hi; unfold mask_Hi_9_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_9_2_29_0.symm | inr hi => subst hi; exact hst_Hi_9_2_29_3.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_30_0 : statsWU 200 66 31 = (193536, 22435680, 8247360, 3074667360) := by decide +kernel
private def ivs_Hi_9_2_30 : List AQInterval := [⟨0,212,2,3912321,4282884,16982614442,16825053082,0⟩,⟨0,216,2,4282885,4679565,6908614442,6753719334,0⟩,⟨0,220,2,4679566,4770000,0,0,0⟩]
private def mask_Hi_9_2_30 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193536, 22435680, 8247360, 3074667360)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_30 : checkProfileFor 0 true 30 9 2 ivs_Hi_9_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_30) (mask := mask_Hi_9_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_9_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_2_30_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_31_0 : statsWU 199 66 31 = (192384, 22205280, 8196944, 3028587360) := by decide +kernel
private def ivs_Hi_9_2_31 : List AQInterval := [⟨0,214,2,4043392,4478251,11798614442,11642425114,0⟩,⟨0,218,2,4478252,4770000,1724614442,1571091366,0⟩]
private def mask_Hi_9_2_31 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192384, 22205280, 8196944, 3028587360)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_31 : checkProfileFor 0 true 31 9 2 ivs_Hi_9_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_31) (mask := mask_Hi_9_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_9_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_2_31_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_32_0 : statsWU 198 66 31 = (191232, 21976032, 8146528, 2982967008) := by decide +kernel
private def ivs_Hi_9_2_32 : List AQInterval := [⟨0,216,2,4174463,4665105,6614614442,6459797146,0⟩,⟨0,220,2,4665106,4770000,0,0,0⟩]
private def mask_Hi_9_2_32 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191232, 21976032, 8146528, 2982967008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_32 : checkProfileFor 0 true 32 9 2 ivs_Hi_9_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_32) (mask := mask_Hi_9_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_9_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_2_32_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_33_0 : statsWU 197 66 31 = (190080, 21747936, 8096112, 2937804000) := by decide +kernel
private def ivs_Hi_9_2_33 : List AQInterval := [⟨0,217,2,4305534,4770000,677617291,525502374,0⟩]
private def mask_Hi_9_2_33 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (190080, 21747936, 8096112, 2937804000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_33 : checkProfileFor 0 true 33 9 2 ivs_Hi_9_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_33) (mask := mask_Hi_9_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_9_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_2_33_0.symm)
    (by decide +kernel)

private theorem hst_Hi_9_2_34_0 : statsWU 196 66 31 = (188928, 21520992, 8045696, 2893096032) := by decide +kernel
private def ivs_Hi_9_2_34 : List AQInterval := [⟨0,218,2,4436605,4770000,1250614442,1097216818,0⟩]
private def mask_Hi_9_2_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_9_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (188928, 21520992, 8045696, 2893096032)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_9_2_34 : checkProfileFor 0 true 34 9 2 ivs_Hi_9_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_9_2) (ySt := yStLit) (pSt := pSt_Hi_9_2_34) (mask := mask_Hi_9_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Hi_9_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_9_2_34_0.symm)
    (by decide +kernel)

theorem groupHi_9_2_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 9 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Hi_9_2_7, hpr_Hi_9_2_7⟩
  | 8 => exact ⟨ivs_Hi_9_2_8, hpr_Hi_9_2_8⟩
  | 9 => exact ⟨ivs_Hi_9_2_9, hpr_Hi_9_2_9⟩
  | 10 => exact ⟨ivs_Hi_9_2_10, hpr_Hi_9_2_10⟩
  | 11 => exact ⟨ivs_Hi_9_2_11, hpr_Hi_9_2_11⟩
  | 12 => exact ⟨ivs_Hi_9_2_12, hpr_Hi_9_2_12⟩
  | 13 => exact ⟨ivs_Hi_9_2_13, hpr_Hi_9_2_13⟩
  | 14 => exact ⟨ivs_Hi_9_2_14, hpr_Hi_9_2_14⟩
  | 15 => exact ⟨ivs_Hi_9_2_15, hpr_Hi_9_2_15⟩
  | 16 => exact ⟨ivs_Hi_9_2_16, hpr_Hi_9_2_16⟩
  | 17 => exact ⟨ivs_Hi_9_2_17, hpr_Hi_9_2_17⟩
  | 18 => exact ⟨ivs_Hi_9_2_18, hpr_Hi_9_2_18⟩
  | 19 => exact ⟨ivs_Hi_9_2_19, hpr_Hi_9_2_19⟩
  | 20 => exact ⟨ivs_Hi_9_2_20, hpr_Hi_9_2_20⟩
  | 21 => exact ⟨ivs_Hi_9_2_21, hpr_Hi_9_2_21⟩
  | 22 => exact ⟨ivs_Hi_9_2_22, hpr_Hi_9_2_22⟩
  | 23 => exact ⟨ivs_Hi_9_2_23, hpr_Hi_9_2_23⟩
  | 24 => exact ⟨ivs_Hi_9_2_24, hpr_Hi_9_2_24⟩
  | 25 => exact ⟨ivs_Hi_9_2_25, hpr_Hi_9_2_25⟩
  | 26 => exact ⟨ivs_Hi_9_2_26, hpr_Hi_9_2_26⟩
  | 27 => exact ⟨ivs_Hi_9_2_27, hpr_Hi_9_2_27⟩
  | 28 => exact ⟨ivs_Hi_9_2_28, hpr_Hi_9_2_28⟩
  | 29 => exact ⟨ivs_Hi_9_2_29, hpr_Hi_9_2_29⟩
  | 30 => exact ⟨ivs_Hi_9_2_30, hpr_Hi_9_2_30⟩
  | 31 => exact ⟨ivs_Hi_9_2_31, hpr_Hi_9_2_31⟩
  | 32 => exact ⟨ivs_Hi_9_2_32, hpr_Hi_9_2_32⟩
  | 33 => exact ⟨ivs_Hi_9_2_33, hpr_Hi_9_2_33⟩
  | 34 => exact ⟨ivs_Hi_9_2_34, hpr_Hi_9_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB186, yT186)
  | 1 => (yB198, yT198)
  | 3 => (yB224, yT224)
  | 4 => (yB257, yT257)
  | 6 => (yB146, yT146)
  | 8 => (yB281, yT281)
  | 10 => (yB204, yT204)
  | 15 => (yB185, yT185)
  | 16 => (yB197, yT197)
  | 17 => (yB179, yT179)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_10_3_7_0 : statsWU 223 65 30 = (213714, 27197106, 8991860, 4134211584) := by decide +kernel
private theorem hst_Up_10_3_7_4 : statsWU 203 53 26 = (134190, 15350706, 4623822, 2116787652) := by decide +kernel
private theorem hst_Up_10_3_7_8 : statsWU 188 48 22 = (102465, 10828791, 3187317, 1382228217) := by decide +kernel
private def ivs_Up_10_3_7 : List AQInterval := [⟨0,189,3,892287,1296993,21188394310,20942327358,0⟩,⟨0,191,3,1296994,1570083,0,0,0⟩,⟨0,195,3,1570084,1736050,0,0,0⟩,⟨8,162,2,1736051,2106751,3808297609,3726940399,0⟩,⟨4,177,2,2106752,2520507,8981741766,8876845632,0⟩,⟨4,182,2,2520508,2957589,0,0,0⟩,⟨0,201,2,2957590,3514481,26065117291,25906283149,0⟩,⟨0,170,0,3514482,4770000,0,0,0⟩]
private def mask_Up_10_3_7 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 8)))
private def pSt_Up_10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213714, 27197106, 8991860, 4134211584)
  | 4 => (134190, 15350706, 4623822, 2116787652)
  | 8 => (102465, 10828791, 3187317, 1382228217)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_7 : checkProfileFor 3301 true 7 10 3 ivs_Up_10_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_7) (mask := mask_Up_10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_7_4.symm | inr hi => subst hi; exact hst_Up_10_3_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_8_0 : statsWU 222 65 30 = (212598, 26948238, 8943810, 4078714020) := by decide +kernel
private theorem hst_Up_10_3_8_3 : statsWU 208 59 30 = (166935, 19751495, 6394215, 2798076275) := by decide +kernel
private theorem hst_Up_10_3_8_4 : statsWU 202 53 26 = (133434, 15197238, 4597236, 2085633648) := by decide +kernel
private theorem hst_Up_10_3_8_8 : statsWU 187 48 22 = (101844, 10712043, 3167606, 1360279593) := by decide +kernel
private def ivs_Up_10_3_8 : List AQInterval := [⟨0,192,3,1023358,1472065,14492394310,14248099566,0⟩,⟨0,194,3,1472066,1691164,0,0,0⟩,⟨8,162,2,1691165,2099578,3808297609,3726940399,0⟩,⟨4,177,2,2099579,2511834,8981741766,8876845632,0⟩,⟨4,182,2,2511835,2948964,0,0,0⟩,⟨3,191,2,2948965,3411997,3157188230,3032579855,0⟩,⟨0,169,0,3411998,4770000,0,0,0⟩]
private def mask_Up_10_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212598, 26948238, 8943810, 4078714020)
  | 3 => (166935, 19751495, 6394215, 2798076275)
  | 4 => (133434, 15197238, 4597236, 2085633648)
  | 8 => (101844, 10712043, 3167606, 1360279593)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_8 : checkProfileFor 3301 true 8 10 3 ivs_Up_10_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_8) (mask := mask_Up_10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_8_4.symm | inr hi => subst hi; exact hst_Up_10_3_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_9_0 : statsWU 221 65 30 = (211482, 26700486, 8895760, 4023713076) := by decide +kernel
private theorem hst_Up_10_3_9_3 : statsWU 207 59 30 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Up_10_3_9_4 : statsWU 201 53 26 = (132678, 15044526, 4570650, 2054785824) := by decide +kernel
private theorem hst_Up_10_3_9_8 : statsWU 186 48 22 = (101223, 10595916, 3147895, 1338563844) := by decide +kernel
private def ivs_Up_10_3_9 : List AQInterval := [⟨0,194,3,1154429,1610747,7529398465,7288596130,0⟩,⟨8,161,2,1610748,1975957,6776795862,6693959430,0⟩,⟨4,176,2,1975958,2439806,8698243845,8594248107,0⟩,⟨4,181,2,2439807,2854797,2177741766,2074646424,0⟩,⟨3,190,2,2854798,3278539,7837185770,7710362135,0⟩,⟨0,205,2,3278540,3853672,16021117291,15864941461,0⟩,⟨0,170,0,3853673,4770000,0,0,0⟩]
private def mask_Up_10_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211482, 26700486, 8895760, 4023713076)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132678, 15044526, 4570650, 2054785824)
  | 8 => (101223, 10595916, 3147895, 1338563844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_9 : checkProfileFor 3301 true 9 10 3 ivs_Up_10_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_9) (mask := mask_Up_10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_9_4.symm | inr hi => subst hi; exact hst_Up_10_3_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_10_0 : statsWU 220 65 30 = (210366, 26453850, 8847710, 3969206520) := by decide +kernel
private theorem hst_Up_10_3_10_3 : statsWU 206 59 30 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Up_10_3_10_4 : statsWU 200 53 26 = (131922, 14892570, 4544064, 2024242668) := by decide +kernel
private theorem hst_Up_10_3_10_8 : statsWU 185 48 22 = (100602, 10480410, 3128184, 1317079728) := by decide +kernel
private def ivs_Up_10_3_10 : List AQInterval := [⟨0,196,3,1285500,1737745,570902641,333599861,0⟩,⟨8,162,2,1737746,2084329,3808297609,3726940399,0⟩,⟨4,177,2,2084330,2494883,8981741766,8876845632,0⟩,⟨4,181,2,2494884,2846636,2177741766,2074646424,0⟩,⟨3,190,2,2846637,3269237,7837185770,7710362135,0⟩,⟨0,204,2,3269238,3760081,15287620150,15132773476,0⟩,⟨0,169,0,3760082,4770000,0,0,0⟩]
private def mask_Up_10_3_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210366, 26453850, 8847710, 3969206520)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131922, 14892570, 4544064, 2024242668)
  | 8 => (100602, 10480410, 3128184, 1317079728)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_10 : checkProfileFor 3301 true 10 10 3 ivs_Up_10_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_10) (mask := mask_Up_10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_10_4.symm | inr hi => subst hi; exact hst_Up_10_3_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_11_0 : statsWU 219 65 30 = (209250, 26208330, 8799660, 3915192120) := by decide +kernel
private theorem hst_Up_10_3_11_3 : statsWU 205 59 30 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Up_10_3_11_4 : statsWU 199 53 26 = (131166, 14741370, 4517478, 1994002668) := by decide +kernel
private theorem hst_Up_10_3_11_8 : statsWU 184 48 22 = (99981, 10365525, 3108473, 1295826003) := by decide +kernel
private def ivs_Up_10_3_11 : List AQInterval := [⟨0,198,3,1416571,1765313,875394310,634703532,0⟩,⟨8,163,2,1765314,2133049,3982295862,3900199041,0⟩,⟨4,178,2,2133050,2544935,9274239693,9168443163,0⟩,⟨4,182,2,2544936,2923769,0,0,0⟩,⟨3,191,2,2923770,3383348,3157188230,3032579855,0⟩,⟨0,206,2,3383349,3873066,16769614442,16612109456,0⟩,⟨0,168,0,3873067,4770000,0,0,0⟩]
private def mask_Up_10_3_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209250, 26208330, 8799660, 3915192120)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (131166, 14741370, 4517478, 1994002668)
  | 8 => (99981, 10365525, 3108473, 1295826003)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_11 : checkProfileFor 3301 true 11 10 3 ivs_Up_10_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_11) (mask := mask_Up_10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_11_4.symm | inr hi => subst hi; exact hst_Up_10_3_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_12_0 : statsWU 218 65 30 = (208134, 25963926, 8751610, 3861667644) := by decide +kernel
private theorem hst_Up_10_3_12_3 : statsWU 204 59 30 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Up_10_3_12_4 : statsWU 198 53 26 = (130410, 14590926, 4490892, 1964064312) := by decide +kernel
private theorem hst_Up_10_3_12_8 : statsWU 183 48 22 = (99360, 10251261, 3088762, 1274801427) := by decide +kernel
private def ivs_Up_10_3_12 : List AQInterval := [⟨0,200,3,1547642,1769053,0,0,0⟩,⟨8,163,2,1769054,2125721,3982295862,3900199041,0⟩,⟨4,177,2,2125722,2478460,8981741766,8876845632,0⟩,⟨4,181,2,2478461,2829714,2177741766,2074646424,0⟩,⟨3,190,2,2829715,3249394,7837185770,7710362135,0⟩,⟨0,204,2,3249395,3733650,15287620150,15132773476,0⟩,⟨0,210,2,3733651,4245482,6725614442,6570767768,0⟩,⟨0,169,0,4245483,4770000,0,0,0⟩]
private def mask_Up_10_3_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208134, 25963926, 8751610, 3861667644)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130410, 14590926, 4490892, 1964064312)
  | 8 => (99360, 10251261, 3088762, 1274801427)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_12 : checkProfileFor 3301 true 12 10 3 ivs_Up_10_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_12) (mask := mask_Up_10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_12_4.symm | inr hi => subst hi; exact hst_Up_10_3_12_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_13_0 : statsWU 217 65 30 = (207018, 25720638, 8703560, 3808630860) := by decide +kernel
private theorem hst_Up_10_3_13_3 : statsWU 203 59 30 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Up_10_3_13_4 : statsWU 197 53 26 = (129654, 14441238, 4464306, 1934426088) := by decide +kernel
private theorem hst_Up_10_3_13_8 : statsWU 182 48 22 = (98739, 10137618, 3069051, 1254004758) := by decide +kernel
private def ivs_Up_10_3_13 : List AQInterval := [⟨8,164,2,1678713,2169463,4159294121,4076459277,0⟩,⟨4,178,2,2169464,2588273,5296243845,5193148503,0⟩,⟨4,183,2,2588274,2965362,0,0,0⟩,⟨3,191,2,2965363,3364567,3157188230,3032579855,0⟩,⟨0,205,2,3364568,3790129,16021117291,15864941461,0⟩,⟨0,210,2,3790130,4301709,221620150,70760944,0⟩,⟨0,169,0,4301710,4770000,0,0,0⟩]
private def mask_Up_10_3_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207018, 25720638, 8703560, 3808630860)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129654, 14441238, 4464306, 1934426088)
  | 8 => (98739, 10137618, 3069051, 1254004758)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_13 : checkProfileFor 3301 true 13 10 3 ivs_Up_10_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_13) (mask := mask_Up_10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_13_4.symm | inr hi => subst hi; exact hst_Up_10_3_13_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_14_0 : statsWU 216 65 30 = (205902, 25478466, 8655510, 3756079536) := by decide +kernel
private theorem hst_Up_10_3_14_3 : statsWU 202 59 30 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Up_10_3_14_4 : statsWU 196 53 26 = (128898, 14292306, 4437720, 1905086484) := by decide +kernel
private theorem hst_Up_10_3_14_8 : statsWU 181 48 22 = (98118, 10024596, 3049340, 1233434754) := by decide +kernel
private def ivs_Up_10_3_14 : List AQInterval := [⟨8,165,2,1809784,2275256,1186295862,1104939049,0⟩,⟨4,179,2,2275257,2641425,5579741766,5475746028,0⟩,⟨4,183,2,2641426,2956590,0,0,0⟩,⟨3,191,2,2956591,3354502,3157188230,3032579855,0⟩,⟨0,205,2,3354503,3779642,16021117291,15864941461,0⟩,⟨0,210,2,3779643,4291859,221620150,70760944,0⟩,⟨0,192,1,4291860,4770000,90221807932,90121678180,0⟩]
private def mask_Up_10_3_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205902, 25478466, 8655510, 3756079536)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128898, 14292306, 4437720, 1905086484)
  | 8 => (98118, 10024596, 3049340, 1233434754)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_14 : checkProfileFor 3301 true 14 10 3 ivs_Up_10_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_14) (mask := mask_Up_10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_257.symm | inr hi => subst hi; exact hyWU_281.symm)
    (by intro i hi; unfold mask_Up_10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_14_4.symm | inr hi => subst hi; exact hst_Up_10_3_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_15_0 : statsWU 215 65 30 = (204786, 25237410, 8607460, 3704011440) := by decide +kernel
private theorem hst_Up_10_3_15_3 : statsWU 201 59 30 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Up_10_3_15_4 : statsWU 195 53 26 = (128142, 14144130, 4411134, 1876043988) := by decide +kernel
private def ivs_Up_10_3_15 : List AQInterval := [⟨4,178,2,1940855,2430320,13237235566,13128751743,0⟩,⟨4,181,2,2430321,2805318,2177741766,2074646424,0⟩,⟨3,189,2,2805319,3160232,7340688230,7214972622,0⟩,⟨3,193,2,3160233,3506267,0,0,0⟩,⟨0,207,2,3506268,3967170,10999117291,10844270617,0⟩,⟨0,212,2,3967171,4412091,0,0,0⟩,⟨0,192,1,4412092,4770000,85666309359,85567951815,0⟩]
private def mask_Up_10_3_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204786, 25237410, 8607460, 3704011440)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (128142, 14144130, 4411134, 1876043988)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_15 : checkProfileFor 3301 true 15 10 3 ivs_Up_10_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_15) (mask := mask_Up_10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Up_10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_15_3.symm | inr hi => subst hi; exact hst_Up_10_3_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_16_0 : statsWU 214 65 30 = (203670, 24997470, 8559410, 3652424340) := by decide +kernel
private theorem hst_Up_10_3_16_3 : statsWU 200 59 30 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Up_10_3_16_4 : statsWU 194 53 26 = (127386, 13996710, 4384548, 1847297088) := by decide +kernel
private def ivs_Up_10_3_16 : List AQInterval := [⟨4,179,2,2071926,2556007,9545737626,9439048640,0⟩,⟨4,182,2,2556008,2881921,0,0,0⟩,⟨3,190,2,2881922,3271615,2674190698,2550689953,0⟩,⟨0,204,2,3271616,3688137,15287620150,15132773476,0⟩,⟨0,209,2,3688138,4148992,5977117291,5823599773,0⟩,⟨0,215,2,4148993,4577662,0,0,0⟩,⟨0,193,1,4577663,4770000,82318309359,82220837919,0⟩]
private def mask_Up_10_3_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203670, 24997470, 8559410, 3652424340)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127386, 13996710, 4384548, 1847297088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_16 : checkProfileFor 3301 true 16 10 3 ivs_Up_10_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_16) (mask := mask_Up_10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Up_10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_16_3.symm | inr hi => subst hi; exact hst_Up_10_3_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_17_0 : statsWU 213 65 30 = (202554, 24758646, 8511360, 3601316004) := by decide +kernel
private theorem hst_Up_10_3_17_3 : statsWU 199 59 30 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Up_10_3_17_4 : statsWU 193 53 26 = (126630, 13850046, 4357962, 1818844272) := by decide +kernel
private def ivs_Up_10_3_17 : List AQInterval := [⟨4,180,2,2202997,2672212,5857239693,5752347529,0⟩,⟨4,184,2,2672213,2984496,0,0,0⟩,⟨3,191,2,2984497,3325198,3151188230,3026581443,0⟩,⟨0,205,2,3325199,3745826,16015117291,15858943049,0⟩,⟨0,210,2,3745827,4197208,6724114442,6569268165,0⟩,⟨0,215,2,4197209,4568000,0,0,0⟩,⟨0,220,2,4568001,4770000,0,0,0⟩]
private def mask_Up_10_3_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202554, 24758646, 8511360, 3601316004)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126630, 13850046, 4357962, 1818844272)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_17 : checkProfileFor 3301 true 17 10 3 ivs_Up_10_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_17) (mask := mask_Up_10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Up_10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_17_3.symm | inr hi => subst hi; exact hst_Up_10_3_17_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_18_0 : statsWU 212 65 30 = (201438, 24520938, 8463310, 3550684200) := by decide +kernel
private theorem hst_Up_10_3_18_1 : statsWU 182 63 30 = (159681, 16953063, 6487959, 2119302569) := by decide +kernel
private theorem hst_Up_10_3_18_3 : statsWU 198 59 30 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Up_10_3_18_4 : statsWU 192 53 26 = (125874, 13704138, 4331376, 1790684028) := by decide +kernel
private def ivs_Up_10_3_18 : List AQInterval := [⟨4,182,2,2334068,2833557,2455239693,2351247925,0⟩,⟨3,190,2,2833558,3189575,7784685770,7657876030,0⟩,⟨3,194,2,3189576,3538588,0,0,0⟩,⟨0,207,2,3538589,3936568,10993117291,10838272205,0⟩,⟨0,212,2,3936569,4369287,1702114442,1548597321,0⟩,⟨0,218,2,4369288,4709930,0,0,0⟩,⟨1,172,1,4709931,4770000,49952847798,49879202710,0⟩]
private def mask_Up_10_3_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201438, 24520938, 8463310, 3550684200)
  | 1 => (159681, 16953063, 6487959, 2119302569)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125874, 13704138, 4331376, 1790684028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_18 : checkProfileFor 3301 true 18 10 3 ivs_Up_10_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_18) (mask := mask_Up_10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Up_10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_18_3.symm | inr hi => subst hi; exact hst_Up_10_3_18_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_19_0 : statsWU 211 65 30 = (200322, 24284346, 8415260, 3500526696) := by decide +kernel
private theorem hst_Up_10_3_19_3 : statsWU 197 59 30 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Up_10_3_19_4 : statsWU 191 53 26 = (125118, 13558986, 4304790, 1762814844) := by decide +kernel
private def ivs_Up_10_3_19 : List AQInterval := [⟨4,183,2,2465139,2873366,2719237626,2614355387,0⟩,⟨3,190,2,2873367,3240785,2659190698,2535693923,0⟩,⟨3,195,2,3240786,3585296,0,0,0⟩,⟨0,208,2,3585297,4054582,5242120150,5089932185,0⟩,⟨0,213,2,4054583,4434621,0,0,0⟩,⟨0,218,2,4434622,4699357,0,0,0⟩,⟨0,221,2,4699358,4770000,0,0,0⟩]
private def mask_Up_10_3_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200322, 24284346, 8415260, 3500526696)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (125118, 13558986, 4304790, 1762814844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_19 : checkProfileFor 3301 true 19 10 3 ivs_Up_10_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_19) (mask := mask_Up_10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Up_10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_19_3.symm | inr hi => subst hi; exact hst_Up_10_3_19_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_20_0 : statsWU 210 65 30 = (199206, 24048870, 8367210, 3450841260) := by decide +kernel
private theorem hst_Up_10_3_20_3 : statsWU 196 59 30 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Up_10_3_20_4 : statsWU 190 53 26 = (124362, 13414590, 4278204, 1735235208) := by decide +kernel
private def ivs_Up_10_3_20 : List AQInterval := [⟨4,185,2,2596210,3005496,0,0,0⟩,⟨3,192,2,3005497,3353205,3568185770,3442491997,0⟩,⟨0,205,2,3353206,3711389,15968617291,15812455356,0⟩,⟨0,209,2,3711390,4108645,5962117291,5808603743,0⟩,⟨0,214,2,4108646,4483347,0,0,0⟩,⟨0,219,2,4483348,4729847,0,0,0⟩,⟨0,222,2,4729848,4770000,0,0,0⟩]
private def mask_Up_10_3_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199206, 24048870, 8367210, 3450841260)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124362, 13414590, 4278204, 1735235208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_20 : checkProfileFor 3301 true 20 10 3 ivs_Up_10_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_20) (mask := mask_Up_10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Up_10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_20_3.symm | inr hi => subst hi; exact hst_Up_10_3_20_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_21_0 : statsWU 209 65 30 = (198090, 23814510, 8319160, 3401625660) := by decide +kernel
private theorem hst_Up_10_3_21_3 : statsWU 195 59 30 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private theorem hst_Up_10_3_21_4 : statsWU 189 53 26 = (123606, 13270950, 4251618, 1707943608) := by decide +kernel
private def ivs_Up_10_3_21 : List AQInterval := [⟨4,187,2,2727281,3070933,0,0,0⟩,⟨3,192,2,3070934,3381462,0,0,0⟩,⟨0,206,2,3381463,3764679,16643614442,16486142804,0⟩,⟨0,210,2,3764680,4222637,215620150,64762532,0⟩,⟨0,216,2,4222638,4581209,0,0,0⟩,⟨0,220,2,4581210,4752056,0,0,0⟩,⟨0,222,2,4752057,4770000,0,0,0⟩]
private def mask_Up_10_3_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198090, 23814510, 8319160, 3401625660)
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | 4 => (123606, 13270950, 4251618, 1707943608)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_21 : checkProfileFor 3301 true 21 10 3 ivs_Up_10_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_21) (mask := mask_Up_10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_224.symm | inr hi => subst hi; exact hyWU_257.symm)
    (by intro i hi; unfold mask_Up_10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_21_3.symm | inr hi => subst hi; exact hst_Up_10_3_21_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_22_0 : statsWU 208 65 30 = (196974, 23581266, 8271110, 3352877664) := by decide +kernel
private theorem hst_Up_10_3_22_3 : statsWU 194 59 30 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private def ivs_Up_10_3_22 : List AQInterval := [⟨3,193,2,2858352,3294266,8861678447,8731676430,0⟩,⟨3,195,2,3294267,3553688,0,0,0⟩,⟨0,208,2,3553689,3955618,11621614442,11465471960,0⟩,⟨0,212,2,3955619,4343799,0,0,0⟩,⟨0,217,2,4343800,4620741,0,0,0⟩,⟨0,220,2,4620742,4738840,0,0,0⟩,⟨0,222,2,4738841,4770000,0,0,0⟩]
private def mask_Up_10_3_22 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196974, 23581266, 8271110, 3352877664)
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_22 : checkProfileFor 3301 true 22 10 3 ivs_Up_10_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_22) (mask := mask_Up_10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_186.symm | inr hi => subst hi; exact hyWU_224.symm)
    (by intro i hi; unfold mask_Up_10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_22_0.symm | inr hi => subst hi; exact hst_Up_10_3_22_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_23_6 : statsWU 232 72 35 = (269496, 35956398, 12575214, 5699539554) := by decide +kernel
private theorem hst_Up_10_3_23_10 : statsWU 223 62 31 = (197632, 25011968, 7962288, 3795731200) := by decide +kernel
private theorem hst_Up_10_3_23_15 : statsWU 223 65 31 = (214480, 27294960, 9040496, 4149053440) := by decide +kernel
private def ivs_Up_10_3_23 : List AQInterval := [⟨10,214,2,2989423,3425333,21718102851,21554686535,0⟩,⟨10,218,2,3425334,3873860,6842608274,6685281938,0⟩,⟨15,223,2,3873861,4328931,7117079706,6948339223,0⟩,⟨6,234,2,4328932,4770000,9110493075,8906832472,0⟩]
private def mask_Up_10_3_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269496, 35956398, 12575214, 5699539554)
  | 10 => (197632, 25011968, 7962288, 3795731200)
  | 15 => (214480, 27294960, 9040496, 4149053440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_23 : checkProfileFor 3301 true 23 10 3 ivs_Up_10_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_23) (mask := mask_Up_10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_23_10.symm | inr hi => subst hi; exact hst_Up_10_3_23_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_24_6 : statsWU 231 72 35 = (268128, 35639022, 12509796, 5625908322) := by decide +kernel
private theorem hst_Up_10_3_24_10 : statsWU 222 62 31 = (196608, 24783616, 7920128, 3744808704) := by decide +kernel
private theorem hst_Up_10_3_24_16 : statsWU 222 63 31 = (202224, 25539008, 8273936, 3861067408) := by decide +kernel
private theorem hst_Up_10_3_24_17 : statsWU 222 66 31 = (218880, 27795936, 9356512, 4209381600) := by decide +kernel
private def ivs_Up_10_3_24 : List AQInterval := [⟨10,215,2,3120494,3552917,16580605560,16419624442,0⟩,⟨16,219,2,3552918,3933716,10676596866,10513726822,0⟩,⟨17,223,2,3933717,4328062,10030071241,9857199179,0⟩,⟨6,234,2,4328063,4770000,9105993075,8902333663,0⟩]
private def mask_Up_10_3_24 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16) || ((i == 17))))
private def pSt_Up_10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268128, 35639022, 12509796, 5625908322)
  | 10 => (196608, 24783616, 7920128, 3744808704)
  | 16 => (202224, 25539008, 8273936, 3861067408)
  | 17 => (218880, 27795936, 9356512, 4209381600)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_24 : checkProfileFor 3301 true 24 10 3 ivs_Up_10_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_24) (mask := mask_Up_10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_197.symm | inr hi => subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_24_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_24_16.symm | inr hi => subst hi; exact hst_Up_10_3_24_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_25_6 : statsWU 230 72 35 = (266760, 35323014, 12444378, 5552910474) := by decide +kernel
private theorem hst_Up_10_3_25_10 : statsWU 221 62 31 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private theorem hst_Up_10_3_25_16 : statsWU 221 63 31 = (201168, 25304576, 8229760, 3809023504) := by decide +kernel
private def ivs_Up_10_3_25 : List AQInterval := [⟨10,217,2,3251565,3733551,11972605560,11812844026,0⟩,⟨16,221,2,3733552,4105978,5924596866,5762984518,0⟩,⟨6,232,2,4105979,4595271,23289986195,23079841391,0⟩,⟨6,237,2,4595272,4770000,3929489630,3725832600,0⟩]
private def mask_Up_10_3_25 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266760, 35323014, 12444378, 5552910474)
  | 10 => (195584, 24556288, 7877968, 3694341888)
  | 16 => (201168, 25304576, 8229760, 3809023504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_25 : checkProfileFor 3301 true 25 10 3 ivs_Up_10_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_25) (mask := mask_Up_10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_197.symm)
    (by intro i hi; unfold mask_Up_10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_25_10.symm | inr hi => subst hi; exact hst_Up_10_3_25_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_26_6 : statsWU 229 72 35 = (265392, 35008374, 12378960, 5480543274) := by decide +kernel
private theorem hst_Up_10_3_26_10 : statsWU 220 62 31 = (194560, 24329984, 7835808, 3644328704) := by decide +kernel
private theorem hst_Up_10_3_26_15 : statsWU 220 65 31 = (211120, 26549040, 8895584, 3983456960) := by decide +kernel
private def ivs_Up_10_3_26 : List AQInterval := [⟨10,218,2,3382636,3779336,12479602851,12318631658,0⟩,⟨15,222,2,3779337,4240842,6424082613,6256679623,0⟩,⟨6,233,2,4240843,4723882,16172489630,15965592286,0⟩,⟨6,239,2,4723883,4770000,0,0,0⟩]
private def mask_Up_10_3_26 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265392, 35008374, 12378960, 5480543274)
  | 10 => (194560, 24329984, 7835808, 3644328704)
  | 15 => (211120, 26549040, 8895584, 3983456960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_26 : checkProfileFor 3301 true 26 10 3 ivs_Up_10_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_26) (mask := mask_Up_10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_26_10.symm | inr hi => subst hi; exact hst_Up_10_3_26_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_27_6 : statsWU 228 72 35 = (264024, 34695102, 12313542, 5408803986) := by decide +kernel
private theorem hst_Up_10_3_27_10 : statsWU 219 62 31 = (193536, 24104704, 7793648, 3594767104) := by decide +kernel
private theorem hst_Up_10_3_27_17 : statsWU 219 66 31 = (215424, 27032160, 9205264, 4040584800) := by decide +kernel
private def ivs_Up_10_3_27 : List AQInterval := [⟨10,220,2,3513707,3948881,7871602851,7711851242,0⟩,⟨17,223,2,3948882,4359503,3398577188,3229821222,0⟩,⟨6,234,2,4359504,4770000,9059493075,8855845970,0⟩]
private def mask_Up_10_3_27 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Up_10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264024, 34695102, 12313542, 5408803986)
  | 10 => (193536, 24104704, 7793648, 3594767104)
  | 17 => (215424, 27032160, 9205264, 4040584800)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_27 : checkProfileFor 3301 true 27 10 3 ivs_Up_10_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_27) (mask := mask_Up_10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_204.symm | inr hi => subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Up_10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_27_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_3_27_10.symm | inr hi => subst hi; exact hst_Up_10_3_27_17.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_28_6 : statsWU 227 72 35 = (262656, 34383198, 12248124, 5337689874) := by decide +kernel
private theorem hst_Up_10_3_28_16 : statsWU 218 63 31 = (198000, 24607616, 8097232, 3655690192) := by decide +kernel
private def ivs_Up_10_3_28 : List AQInterval := [⟨16,221,2,3644778,4077261,5878096866,5716496825,0⟩,⟨6,231,2,4077262,4501161,22164989630,21956506271,0⟩,⟨6,236,2,4501162,4770000,2903493075,2701475258,0⟩]
private def mask_Up_10_3_28 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262656, 34383198, 12248124, 5337689874)
  | 16 => (198000, 24607616, 8097232, 3655690192)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_28 : checkProfileFor 3301 true 28 10 3 ivs_Up_10_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_28) (mask := mask_Up_10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => subst hi; exact hyWU_197.symm)
    (by intro i hi; unfold mask_Up_10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_28_6.symm | inr hi => subst hi; exact hst_Up_10_3_28_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_29_6 : statsWU 226 72 35 = (261288, 34072662, 12182706, 5267198202) := by decide +kernel
private theorem hst_Up_10_3_29_15 : statsWU 217 65 31 = (207760, 25813200, 8750672, 3822305760) := by decide +kernel
private def ivs_Up_10_3_29 : List AQInterval := [⟨15,223,2,3775849,4271900,6992579706,6823872174,0⟩,⟨6,233,2,4271901,4694391,16008989630,15802135559,0⟩,⟨6,238,2,4694392,4770000,0,0,0⟩]
private def mask_Up_10_3_29 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261288, 34072662, 12182706, 5267198202)
  | 15 => (207760, 25813200, 8750672, 3822305760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_29 : checkProfileFor 3301 true 29 10 3 ivs_Up_10_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_29) (mask := mask_Up_10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_29_6.symm | inr hi => subst hi; exact hst_Up_10_3_29_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_30_6 : statsWU 225 72 35 = (259920, 33763494, 12117288, 5197326234) := by decide +kernel
private theorem hst_Up_10_3_30_15 : statsWU 216 65 31 = (206640, 25570160, 8702368, 3769566080) := by decide +kernel
private def ivs_Up_10_3_30 : List AQInterval := [⟨15,224,2,3906920,4316253,7561076806,7391067511,0⟩,⟨6,234,2,4316254,4770000,8931993075,8728379715,0⟩]
private def mask_Up_10_3_30 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259920, 33763494, 12117288, 5197326234)
  | 15 => (206640, 25570160, 8702368, 3769566080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_30 : checkProfileFor 3301 true 30 10 3 ivs_Up_10_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_30) (mask := mask_Up_10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_146.symm | inr hi => subst hi; exact hyWU_185.symm)
    (by intro i hi; unfold mask_Up_10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_3_30_6.symm | inr hi => subst hi; exact hst_Up_10_3_30_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_31_6 : statsWU 224 72 35 = (258552, 33455694, 12051870, 5128071234) := by decide +kernel
private def ivs_Up_10_3_31 : List AQInterval := [⟨6,232,2,4037991,4533700,22733486195,22523488678,0⟩,⟨6,236,2,4533701,4770000,2775993075,2574009003,0⟩]
private def mask_Up_10_3_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258552, 33455694, 12051870, 5128071234)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_31 : checkProfileFor 3301 true 31 10 3 ivs_Up_10_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_31) (mask := mask_Up_10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Up_10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_3_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_32_6 : statsWU 223 72 35 = (257184, 33149262, 11986452, 5059430466) := by decide +kernel
private def ivs_Up_10_3_32 : List AQInterval := [⟨6,233,2,4169062,4664493,15710489630,15503714562,0⟩,⟨6,238,2,4664494,4770000,0,0,0⟩]
private def mask_Up_10_3_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257184, 33149262, 11986452, 5059430466)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_32 : checkProfileFor 3301 true 32 10 3 ivs_Up_10_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_32) (mask := mask_Up_10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Up_10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_3_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_33_6 : statsWU 222 72 35 = (255816, 32844198, 11921034, 4991401194) := by decide +kernel
private def ivs_Up_10_3_33 : List AQInterval := [⟨6,235,2,4300133,4770000,17258482770,17048574578,0⟩]
private def mask_Up_10_3_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255816, 32844198, 11921034, 4991401194)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_33 : checkProfileFor 3301 true 33 10 3 ivs_Up_10_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_33) (mask := mask_Up_10_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Up_10_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_3_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_3_34_6 : statsWU 221 72 35 = (254448, 32540502, 11855616, 4923980682) := by decide +kernel
private def ivs_Up_10_3_34 : List AQInterval := [⟨6,237,2,4431204,4770000,11102482770,10894203866,0⟩]
private def mask_Up_10_3_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254448, 32540502, 11855616, 4923980682)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_3_34 : checkProfileFor 3301 true 34 10 3 ivs_Up_10_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_3) (ySt := yStLit) (pSt := pSt_Up_10_3_34) (mask := mask_Up_10_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_146.symm)
    (by intro i hi; unfold mask_Up_10_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_3_34_6.symm)
    (by decide +kernel)

theorem groupUp_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_Up_10_3_7, hpr_Up_10_3_7⟩
  | 8 => exact ⟨ivs_Up_10_3_8, hpr_Up_10_3_8⟩
  | 9 => exact ⟨ivs_Up_10_3_9, hpr_Up_10_3_9⟩
  | 10 => exact ⟨ivs_Up_10_3_10, hpr_Up_10_3_10⟩
  | 11 => exact ⟨ivs_Up_10_3_11, hpr_Up_10_3_11⟩
  | 12 => exact ⟨ivs_Up_10_3_12, hpr_Up_10_3_12⟩
  | 13 => exact ⟨ivs_Up_10_3_13, hpr_Up_10_3_13⟩
  | 14 => exact ⟨ivs_Up_10_3_14, hpr_Up_10_3_14⟩
  | 15 => exact ⟨ivs_Up_10_3_15, hpr_Up_10_3_15⟩
  | 16 => exact ⟨ivs_Up_10_3_16, hpr_Up_10_3_16⟩
  | 17 => exact ⟨ivs_Up_10_3_17, hpr_Up_10_3_17⟩
  | 18 => exact ⟨ivs_Up_10_3_18, hpr_Up_10_3_18⟩
  | 19 => exact ⟨ivs_Up_10_3_19, hpr_Up_10_3_19⟩
  | 20 => exact ⟨ivs_Up_10_3_20, hpr_Up_10_3_20⟩
  | 21 => exact ⟨ivs_Up_10_3_21, hpr_Up_10_3_21⟩
  | 22 => exact ⟨ivs_Up_10_3_22, hpr_Up_10_3_22⟩
  | 23 => exact ⟨ivs_Up_10_3_23, hpr_Up_10_3_23⟩
  | 24 => exact ⟨ivs_Up_10_3_24, hpr_Up_10_3_24⟩
  | 25 => exact ⟨ivs_Up_10_3_25, hpr_Up_10_3_25⟩
  | 26 => exact ⟨ivs_Up_10_3_26, hpr_Up_10_3_26⟩
  | 27 => exact ⟨ivs_Up_10_3_27, hpr_Up_10_3_27⟩
  | 28 => exact ⟨ivs_Up_10_3_28, hpr_Up_10_3_28⟩
  | 29 => exact ⟨ivs_Up_10_3_29, hpr_Up_10_3_29⟩
  | 30 => exact ⟨ivs_Up_10_3_30, hpr_Up_10_3_30⟩
  | 31 => exact ⟨ivs_Up_10_3_31, hpr_Up_10_3_31⟩
  | 32 => exact ⟨ivs_Up_10_3_32, hpr_Up_10_3_32⟩
  | 33 => exact ⟨ivs_Up_10_3_33, hpr_Up_10_3_33⟩
  | 34 => exact ⟨ivs_Up_10_3_34, hpr_Up_10_3_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
