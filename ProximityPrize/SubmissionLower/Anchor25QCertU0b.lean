import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Up_2_1_b (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB143, yT143)
  | 1 => (yB157, yT157)
  | 41 => (yB70, yT70)
  | 70 => (yB70, yT70)
  | 74 => (yB70, yT70)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_2_1_b_8_41 : statsWU 302 110 49 = (768800, 136411625, 54316650, 28346699925) := by decide +kernel
private theorem hst_Up_2_1_b_8_70 : statsWU 295 110 49 = (747100, 129923325, 52737275, 26406611425) := by decide +kernel
private theorem hst_Up_2_1_b_8_74 : statsWU 345 110 49 = (902100, 179600825, 64018525, 42360528925) := by decide +kernel
private def ivs_Up_2_1_b_8 : List AQInterval := [⟨70,310,15,1051867,1076843,19581757865,16304445450,0⟩,⟨70,304,14,1076844,1091862,0,0,0⟩,⟨41,311,14,1091863,1131099,0,0,0⟩,⟨41,314,14,1131100,1178229,0,0,0⟩,⟨41,317,14,1178230,1220655,3713851586,676446271,0⟩,⟨70,316,14,1220656,1269047,496411611,0,0⟩,⟨70,312,13,1269048,1323003,0,0,0⟩,⟨70,309,12,1323004,1402928,36458713853,33953462424,0⟩,⟨70,314,12,1402929,1475898,49732031443,47150850191,0⟩,⟨70,319,12,1475899,1558332,0,0,0⟩,⟨70,315,11,1558333,1646785,48078153615,45744412538,0⟩,⟨70,321,11,1646786,1752520,0,0,0⟩,⟨70,328,11,1752521,1867145,1156586956,0,0⟩,⟨74,257,0,1867146,4770000,0,0,0⟩]
private def mask_Up_2_1_b_8 (i : Nat) : Bool := (i == 41) || ((i == 70) || ((i == 74)))
private def pSt_Up_2_1_b_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 41 => (768800, 136411625, 54316650, 28346699925)
  | 70 => (747100, 129923325, 52737275, 26406611425)
  | 74 => (902100, 179600825, 64018525, 42360528925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_8 : checkProfileFor 3301 true 8 2 1 ivs_Up_2_1_b_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_8) (mask := mask_Up_2_1_b_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_70.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_70.symm | inr hi => subst hi; exact hyWU_70.symm)
    (by intro i hi; unfold mask_Up_2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_2_1_b_8_41.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_2_1_b_8_70.symm | inr hi => subst hi; exact hst_Up_2_1_b_8_74.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_9_0 : statsWU 221 73 32 = (257103, 32937366, 12058585, 4987256274) := by decide +kernel
private theorem hst_Up_2_1_b_9_1 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := by decide +kernel
private def ivs_Up_2_1_b_9 : List AQInterval := [⟨1,208,9,1182938,1269484,417083145,0,0⟩,⟨1,202,8,1269485,1333584,0,0,0⟩,⟨1,205,8,1333585,1407372,2919287838,2437286565,0⟩,⟨1,208,8,1407373,1468675,5991256166,5495868053,0⟩,⟨1,203,7,1468676,1583700,10882953346,10464551076,0⟩,⟨1,207,7,1583701,1681543,15742916201,15308481086,0⟩,⟨1,211,7,1681544,1800904,0,0,0⟩,⟨1,216,7,1800905,1919352,0,0,0⟩,⟨1,209,6,1919353,2071306,14280582871,13912702821,0⟩,⟨0,167,0,2071307,4770000,0,0,0⟩]
private def mask_Up_2_1_b_9 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_2_1_b_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (257103, 32937366, 12058585, 4987256274)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_9 : checkProfileFor 3301 true 9 2 1 ivs_Up_2_1_b_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_9) (mask := mask_Up_2_1_b_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_2_1_b_9_0.symm | inr hi => subst hi; exact hst_Up_2_1_b_9_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_10_1 : statsWU 190 71 32 = (205260, 22995280, 9344808, 3012621700) := by decide +kernel
private def ivs_Up_2_1_b_10 : List AQInterval := [⟨1,204,8,1314009,1375541,1096798503,619513590,0⟩,⟨1,207,8,1375542,1441526,3922766667,3432094914,0⟩,⟨1,210,8,1441527,1503558,0,0,0⟩,⟨1,204,7,1503559,1602775,11446943991,11024678514,0⟩,⟨1,208,7,1602776,1697551,15969407037,15531273867,0⟩,⟨1,212,7,1697552,1819345,0,0,0⟩,⟨1,206,6,1819346,1982999,9609606872,9252491477,0⟩,⟨1,212,6,1983000,2171270,0,0,0⟩,⟨1,145,0,2171271,4770000,0,0,0⟩]
private def mask_Up_2_1_b_10 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (205260, 22995280, 9344808, 3012621700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_10 : checkProfileFor 3301 true 10 2 1 ivs_Up_2_1_b_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_10) (mask := mask_Up_2_1_b_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_10_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_11_1 : statsWU 189 71 32 = (203940, 22744480, 9282812, 2964969700) := by decide +kernel
private def ivs_Up_2_1_b_11 : List AQInterval := [⟨1,210,8,1445080,1492052,0,0,0⟩,⟨1,203,7,1492053,1567053,9639453346,9221380189,0⟩,⟨1,206,7,1567054,1644869,12834425416,12404418439,0⟩,⟨1,210,7,1644870,1759996,0,0,0⟩,⟨1,214,7,1759997,1861022,0,0,0⟩,⟨1,207,6,1861023,2006182,10505098834,10144555344,0⟩,⟨1,212,6,2006183,2164930,0,0,0⟩,⟨1,218,6,2164931,2330746,0,0,0⟩,⟨1,145,0,2330747,4770000,0,0,0⟩]
private def mask_Up_2_1_b_11 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (203940, 22744480, 9282812, 2964969700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_11 : checkProfileFor 3301 true 11 2 1 ivs_Up_2_1_b_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_11) (mask := mask_Up_2_1_b_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_11_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_12_1 : statsWU 188 71 32 = (202620, 22495000, 9220816, 2917817980) := by decide +kernel
private def ivs_Up_2_1_b_12 : List AQInterval := [⟨1,207,7,1576151,1660140,12808916201,12375257618,0⟩,⟨1,210,7,1660141,1751254,0,0,0⟩,⟨1,214,7,1751255,1851110,0,0,0⟩,⟨1,207,6,1851111,1999869,9963598834,9603198661,0⟩,⟨1,212,6,1999870,2158437,0,0,0⟩,⟨1,217,6,2158438,2300031,0,0,0⟩,⟨1,209,5,2300032,2513545,21507732405,21197304607,0⟩,⟨1,145,0,2513546,4770000,0,0,0⟩]
private def mask_Up_2_1_b_12 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (202620, 22495000, 9220816, 2917817980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_12 : checkProfileFor 3301 true 12 2 1 ivs_Up_2_1_b_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_12) (mask := mask_Up_2_1_b_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_12_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_13_0 : statsWU 217 73 32 = (251559, 31720458, 11791461, 4720138038) := by decide +kernel
private theorem hst_Up_2_1_b_13_1 : statsWU 187 71 32 = (201300, 22246840, 9158820, 2871163900) := by decide +kernel
private def ivs_Up_2_1_b_13 : List AQInterval := [⟨1,212,7,1707222,1791554,0,0,0⟩,⟨1,205,6,1791555,1897967,26927067072,26549567712,0⟩,⟨1,209,6,1897968,2049125,11723082871,11355879706,0⟩,⟨1,214,6,2049126,2210188,0,0,0⟩,⟨1,207,5,2210189,2447028,18143245676,17838976936,0⟩,⟨1,213,5,2447029,2672159,8165239024,7860970284,0⟩,⟨1,220,5,2672160,2915687,0,0,0⟩,⟨0,168,0,2915688,4770000,0,0,0⟩]
private def mask_Up_2_1_b_13 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_2_1_b_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (251559, 31720458, 11791461, 4720138038)
  | 1 => (201300, 22246840, 9158820, 2871163900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_13 : checkProfileFor 3301 true 13 2 1 ivs_Up_2_1_b_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_13) (mask := mask_Up_2_1_b_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_2_1_b_13_0.symm | inr hi => subst hi; exact hst_Up_2_1_b_13_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_14_1 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) := by decide +kernel
private def ivs_Up_2_1_b_14 : List AQInterval := [⟨1,206,6,1838293,1956209,7556106872,7199534970,0⟩,⟨1,211,6,1956210,2094626,13067067072,12693235992,0⟩,⟨1,216,6,2094627,2259256,0,0,0⟩,⟨1,208,5,2259257,2473343,19011739024,18704599577,0⟩,⟨1,214,5,2473344,2696427,9083232405,8776092958,0⟩,⟨1,221,5,2696428,2940480,0,0,0⟩,⟨1,145,0,2940481,4770000,0,0,0⟩]
private def mask_Up_2_1_b_14 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (199980, 22000000, 9096824, 2825004820)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_14 : checkProfileFor 3301 true 14 2 1 ivs_Up_2_1_b_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_14) (mask := mask_Up_2_1_b_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_14_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_15_0 : statsWU 215 73 32 = (248787, 31120320, 11657899, 4590207468) := by decide +kernel
private theorem hst_Up_2_1_b_15_1 : statsWU 185 71 32 = (198660, 21754480, 9034828, 2779338100) := by decide +kernel
private def ivs_Up_2_1_b_15 : List AQInterval := [⟨1,211,6,1969364,2088203,12011067072,11637515480,0⟩,⟨1,215,6,2088204,2222280,0,0,0⟩,⟨1,207,5,2222281,2435154,17109745676,16805750469,0⟩,⟨1,213,5,2435155,2662037,7131739024,6827743817,0⟩,⟨1,220,5,2662038,2902408,0,0,0⟩,⟨1,209,4,2902409,3243138,11531404562,11291963540,0⟩,⟨0,168,0,3243139,4770000,0,0,0⟩]
private def mask_Up_2_1_b_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_2_1_b_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (248787, 31120320, 11657899, 4590207468)
  | 1 => (198660, 21754480, 9034828, 2779338100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_15 : checkProfileFor 3301 true 15 2 1 ivs_Up_2_1_b_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_15) (mask := mask_Up_2_1_b_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_2_1_b_15_0.symm | inr hi => subst hi; exact hst_Up_2_1_b_15_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_16_1 : statsWU 184 71 32 = (197340, 21510280, 8972832, 2734161100) := by decide +kernel
private def ivs_Up_2_1_b_16 : List AQInterval := [⟨1,216,6,2100435,2240051,0,0,0⟩,⟨1,207,5,2240052,2429038,16506745676,16202910063,0⟩,⟨1,213,5,2429039,2656874,6528739024,6224903411,0⟩,⟨1,220,5,2656875,2894858,0,0,0⟩,⟨1,209,4,2894859,3237829,11267404562,11028033412,0⟩,⟨1,145,0,3237830,4770000,0,0,0⟩]
private def mask_Up_2_1_b_16 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (197340, 21510280, 8972832, 2734161100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_16 : checkProfileFor 3301 true 16 2 1 ivs_Up_2_1_b_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_16) (mask := mask_Up_2_1_b_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_16_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_17_1 : statsWU 183 71 32 = (196020, 21267400, 8910836, 2689471180) := by decide +kernel
private def ivs_Up_2_1_b_17 : List AQInterval := [⟨1,207,5,2231506,2422282,15842245676,15538585934,0⟩,⟨1,212,5,2422283,2620867,4626745676,4326054303,0⟩,⟨1,218,5,2620868,2823889,0,0,0⟩,⟨1,207,4,2823890,3109199,23468393867,23221547604,0⟩,⟨1,214,4,3109200,3463513,2925899202,2686607849,0⟩,⟨1,145,0,3463514,4770000,0,0,0⟩]
private def mask_Up_2_1_b_17 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (196020, 21267400, 8910836, 2689471180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_17 : checkProfileFor 3301 true 17 2 1 ivs_Up_2_1_b_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_17) (mask := mask_Up_2_1_b_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_17_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_18_0 : statsWU 212 73 32 = (244629, 30230508, 11457556, 4399784928) := by decide +kernel
private theorem hst_Up_2_1_b_18_1 : statsWU 182 71 32 = (194700, 21025840, 8848840, 2645265700) := by decide +kernel
private def ivs_Up_2_1_b_18 : List AQInterval := [⟨1,211,5,2362577,2582603,2772752360,2475205227,0⟩,⟨1,217,5,2582604,2784012,0,0,0⟩,⟨1,207,4,2784013,3103883,22991393867,22744673850,0⟩,⟨1,214,4,3103884,3458774,2583899202,2344698365,0⟩,⟨1,223,4,3458775,3810670,0,0,0⟩,⟨0,167,0,3810671,4770000,0,0,0⟩]
private def mask_Up_2_1_b_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_2_1_b_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244629, 30230508, 11457556, 4399784928)
  | 1 => (194700, 21025840, 8848840, 2645265700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_18 : checkProfileFor 3301 true 18 2 1 ivs_Up_2_1_b_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_18) (mask := mask_Up_2_1_b_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_2_1_b_18_0.symm | inr hi => subst hi; exact hst_Up_2_1_b_18_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_19_1 : statsWU 181 71 32 = (193380, 20785600, 8786844, 2601542020) := by decide +kernel
private def ivs_Up_2_1_b_19 : List AQInterval := [⟨1,214,5,2493648,2669614,5423232405,5117061638,0⟩,⟨1,220,5,2669615,2869113,0,0,0⟩,⟨1,208,4,2869114,3181423,8798409945,8561829308,0⟩,⟨1,216,4,3181424,3523487,5127888558,4883788741,0⟩,⟨1,224,4,3523488,3838736,0,0,0⟩,⟨1,145,0,3838737,4770000,0,0,0⟩]
private def mask_Up_2_1_b_19 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (193380, 20785600, 8786844, 2601542020)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_19 : checkProfileFor 3301 true 19 2 1 ivs_Up_2_1_b_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_19) (mask := mask_Up_2_1_b_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_19_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_20_0 : statsWU 210 73 32 = (241857, 29644230, 11323994, 4275786438) := by decide +kernel
private theorem hst_Up_2_1_b_20_1 : statsWU 180 71 32 = (192060, 20546680, 8724848, 2558297500) := by decide +kernel
private def ivs_Up_2_1_b_20 : List AQInterval := [⟨1,218,5,2624719,2798352,0,0,0⟩,⟨1,207,4,2798353,3092633,21885893867,21639466439,0⟩,⟨1,213,4,3092634,3411850,339904562,103425557,0⟩,⟨1,221,4,3411851,3721970,0,0,0⟩,⟨1,206,3,3721971,4213187,24467547393,24281386550,0⟩,⟨0,168,0,4213188,4770000,0,0,0⟩]
private def mask_Up_2_1_b_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_2_1_b_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (241857, 29644230, 11323994, 4275786438)
  | 1 => (192060, 20546680, 8724848, 2558297500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_20 : checkProfileFor 3301 true 20 2 1 ivs_Up_2_1_b_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_20) (mask := mask_Up_2_1_b_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_2_1_b_20_0.symm | inr hi => subst hi; exact hst_Up_2_1_b_20_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_21_1 : statsWU 179 71 32 = (190740, 20309080, 8662852, 2515529500) := by decide +kernel
private def ivs_Up_2_1_b_21 : List AQInterval := [⟨1,206,4,2755790,3047543,19988399202,19744591974,0⟩,⟨1,213,4,3047544,3405106,0,0,0⟩,⟨1,221,4,3405107,3714475,0,0,0⟩,⟨1,206,3,3714476,4207999,24178047393,23991963171,0⟩,⟨1,145,0,4208000,4770000,0,0,0⟩]
private def mask_Up_2_1_b_21 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (190740, 20309080, 8662852, 2515529500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_21 : checkProfileFor 3301 true 21 2 1 ivs_Up_2_1_b_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_21) (mask := mask_Up_2_1_b_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_21_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_22_1 : statsWU 178 71 32 = (189420, 20072800, 8600856, 2473235380) := by decide +kernel
private def ivs_Up_2_1_b_22 : List AQInterval := [⟨1,209,4,2886861,3203692,8807404562,8568684492,0⟩,⟨1,216,4,3203693,3508821,3387888558,3144249261,0⟩,⟨1,224,4,3508822,3816103,0,0,0⟩,⟨1,208,3,3816104,4355254,14644051404,14462082881,0⟩,⟨1,145,0,4355255,4770000,0,0,0⟩]
private def mask_Up_2_1_b_22 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (189420, 20072800, 8600856, 2473235380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_22 : checkProfileFor 3301 true 22 2 1 ivs_Up_2_1_b_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_22) (mask := mask_Up_2_1_b_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_23_0 : statsWU 207 73 32 = (237699, 28775208, 11123651, 4094158068) := by decide +kernel
private theorem hst_Up_2_1_b_23_1 : statsWU 177 71 32 = (188100, 19837840, 8538860, 2431412500) := by decide +kernel
private def ivs_Up_2_1_b_23 : List AQInterval := [⟨1,212,4,3017932,3311857,11844888558,11599010975,0⟩,⟨1,219,4,3311858,3624041,0,0,0⟩,⟨1,205,3,3624042,4151530,21950551404,21766649094,0⟩,⟨1,214,3,4151531,4726802,0,0,0⟩,⟨0,167,0,4726803,4770000,0,0,0⟩]
private def mask_Up_2_1_b_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_2_1_b_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237699, 28775208, 11123651, 4094158068)
  | 1 => (188100, 19837840, 8538860, 2431412500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_23 : checkProfileFor 3301 true 23 2 1 ivs_Up_2_1_b_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_23) (mask := mask_Up_2_1_b_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_143.symm | inr hi => subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_2_1_b_23_0.symm | inr hi => subst hi; exact hst_Up_2_1_b_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_24_1 : statsWU 176 71 32 = (186780, 19604200, 8476864, 2390058220) := by decide +kernel
private def ivs_Up_2_1_b_24 : List AQInterval := [⟨1,215,4,3149003,3463491,759893867,519057787,0⟩,⟨1,222,4,3463492,3724806,0,0,0⟩,⟨1,206,3,3724807,4192675,23092047393,22906250599,0⟩,⟨1,215,3,4192676,4770000,418047393,238251651,0⟩]
private def mask_Up_2_1_b_24 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (186780, 19604200, 8476864, 2390058220)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_24 : checkProfileFor 3301 true 24 2 1 ivs_Up_2_1_b_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_24) (mask := mask_Up_2_1_b_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_25_1 : statsWU 175 71 32 = (185460, 19371880, 8414868, 2349169900) := by decide +kernel
private def ivs_Up_2_1_b_25 : List AQInterval := [⟨1,218,4,3280074,3570264,0,0,0⟩,⟨1,204,3,3570265,4028985,31489043401,31299439377,0⟩,⟨1,212,3,4028986,4576472,7652547393,7470836920,0⟩,⟨1,222,3,4576473,4770000,0,0,0⟩]
private def mask_Up_2_1_b_25 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (185460, 19371880, 8414868, 2349169900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_25 : checkProfileFor 3301 true 25 2 1 ivs_Up_2_1_b_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_25) (mask := mask_Up_2_1_b_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_26_1 : statsWU 174 71 32 = (184140, 19140880, 8352872, 2308744900) := by decide +kernel
private def ivs_Up_2_1_b_26 : List AQInterval := [⟨1,221,4,3411145,3668528,0,0,0⟩,⟨1,205,3,3668529,4134610,20747551404,20563967488,0⟩,⟨1,213,3,4134611,4654665,0,0,0⟩,⟨1,223,3,4654666,4770000,0,0,0⟩]
private def mask_Up_2_1_b_26 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184140, 19140880, 8352872, 2308744900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_26 : checkProfileFor 3301 true 26 2 1 ivs_Up_2_1_b_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_26) (mask := mask_Up_2_1_b_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_27_1 : statsWU 173 71 32 = (182820, 18911200, 8290876, 2268780580) := by decide +kernel
private def ivs_Up_2_1_b_27 : List AQInterval := [⟨1,203,3,3542216,3970968,28981047393,28793691977,0⟩,⟨1,210,3,3970969,4476355,3872555433,3695037280,0⟩,⟨1,220,3,4476356,4770000,0,0,0⟩]
private def mask_Up_2_1_b_27 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (182820, 18911200, 8290876, 2268780580)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_27 : checkProfileFor 3301 true 27 2 1 ivs_Up_2_1_b_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_27) (mask := mask_Up_2_1_b_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_28_1 : statsWU 172 71 32 = (181500, 18682840, 8228880, 2229274300) := by decide +kernel
private def ivs_Up_2_1_b_28 : List AQInterval := [⟨1,205,3,3673287,4122956,19733551404,19550235860,0⟩,⟨1,213,3,4122957,4640592,0,0,0⟩,⟨1,223,3,4640593,4770000,0,0,0⟩]
private def mask_Up_2_1_b_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (181500, 18682840, 8228880, 2229274300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_28 : checkProfileFor 3301 true 28 2 1 ivs_Up_2_1_b_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_28) (mask := mask_Up_2_1_b_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_29_1 : statsWU 171 71 32 = (180180, 18455800, 8166884, 2190223420) := by decide +kernel
private def ivs_Up_2_1_b_29 : List AQInterval := [⟨1,208,3,3804358,4318472,11813551404,11632332020,0⟩,⟨1,217,3,4318473,4770000,0,0,0⟩]
private def mask_Up_2_1_b_29 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (180180, 18455800, 8166884, 2190223420)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_29 : checkProfileFor 3301 true 29 2 1 ivs_Up_2_1_b_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_29) (mask := mask_Up_2_1_b_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_30_1 : statsWU 170 71 32 = (178860, 18230080, 8104888, 2151625300) := by decide +kernel
private def ivs_Up_2_1_b_30 : List AQInterval := [⟨1,210,3,3935429,4403194,13771043401,13586128741,0⟩,⟨1,218,3,4403195,4770000,0,0,0⟩]
private def mask_Up_2_1_b_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178860, 18230080, 8104888, 2151625300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_30 : checkProfileFor 3301 true 30 2 1 ivs_Up_2_1_b_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_30) (mask := mask_Up_2_1_b_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_31_1 : statsWU 169 71 32 = (177540, 18005680, 8042892, 2113477300) := by decide +kernel
private def ivs_Up_2_1_b_31 : List AQInterval := [⟨1,212,3,4066500,4545675,4595547393,4414646006,0⟩,⟨1,221,3,4545676,4770000,0,0,0⟩]
private def mask_Up_2_1_b_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177540, 18005680, 8042892, 2113477300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_31 : checkProfileFor 3301 true 31 2 1 ivs_Up_2_1_b_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_31) (mask := mask_Up_2_1_b_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_32_1 : statsWU 168 71 32 = (176220, 17782600, 7980896, 2075776780) := by decide +kernel
private def ivs_Up_2_1_b_32 : List AQInterval := [⟨1,214,3,4197571,4658314,0,0,0⟩,⟨1,223,3,4658315,4770000,0,0,0⟩]
private def mask_Up_2_1_b_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176220, 17782600, 7980896, 2075776780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_32 : checkProfileFor 3301 true 32 2 1 ivs_Up_2_1_b_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_32) (mask := mask_Up_2_1_b_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_33_1 : statsWU 167 71 32 = (174900, 17560840, 7918900, 2038521100) := by decide +kernel
private def ivs_Up_2_1_b_33 : List AQInterval := [⟨1,217,3,4328642,4770000,0,0,0⟩]
private def mask_Up_2_1_b_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (174900, 17560840, 7918900, 2038521100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_33 : checkProfileFor 3301 true 33 2 1 ivs_Up_2_1_b_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_33) (mask := mask_Up_2_1_b_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_2_1_b_34_1 : statsWU 166 71 32 = (173580, 17340400, 7856904, 2001707620) := by decide +kernel
private def ivs_Up_2_1_b_34 : List AQInterval := [⟨1,219,3,4459713,4770000,0,0,0⟩]
private def mask_Up_2_1_b_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_2_1_b_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173580, 17340400, 7856904, 2001707620)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_2_1_b_34 : checkProfileFor 3301 true 34 2 1 ivs_Up_2_1_b_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_2_1_b) (ySt := yStLit) (pSt := pSt_Up_2_1_b_34) (mask := mask_Up_2_1_b_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_2_1_b_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_157.symm)
    (by intro i hi; unfold mask_Up_2_1_b_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_2_1_b_34_1.symm)
    (by decide +kernel)

theorem groupUp_2_1_b_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Up_2_1_b_8, hpr_Up_2_1_b_8⟩
  | 9 => exact ⟨ivs_Up_2_1_b_9, hpr_Up_2_1_b_9⟩
  | 10 => exact ⟨ivs_Up_2_1_b_10, hpr_Up_2_1_b_10⟩
  | 11 => exact ⟨ivs_Up_2_1_b_11, hpr_Up_2_1_b_11⟩
  | 12 => exact ⟨ivs_Up_2_1_b_12, hpr_Up_2_1_b_12⟩
  | 13 => exact ⟨ivs_Up_2_1_b_13, hpr_Up_2_1_b_13⟩
  | 14 => exact ⟨ivs_Up_2_1_b_14, hpr_Up_2_1_b_14⟩
  | 15 => exact ⟨ivs_Up_2_1_b_15, hpr_Up_2_1_b_15⟩
  | 16 => exact ⟨ivs_Up_2_1_b_16, hpr_Up_2_1_b_16⟩
  | 17 => exact ⟨ivs_Up_2_1_b_17, hpr_Up_2_1_b_17⟩
  | 18 => exact ⟨ivs_Up_2_1_b_18, hpr_Up_2_1_b_18⟩
  | 19 => exact ⟨ivs_Up_2_1_b_19, hpr_Up_2_1_b_19⟩
  | 20 => exact ⟨ivs_Up_2_1_b_20, hpr_Up_2_1_b_20⟩
  | 21 => exact ⟨ivs_Up_2_1_b_21, hpr_Up_2_1_b_21⟩
  | 22 => exact ⟨ivs_Up_2_1_b_22, hpr_Up_2_1_b_22⟩
  | 23 => exact ⟨ivs_Up_2_1_b_23, hpr_Up_2_1_b_23⟩
  | 24 => exact ⟨ivs_Up_2_1_b_24, hpr_Up_2_1_b_24⟩
  | 25 => exact ⟨ivs_Up_2_1_b_25, hpr_Up_2_1_b_25⟩
  | 26 => exact ⟨ivs_Up_2_1_b_26, hpr_Up_2_1_b_26⟩
  | 27 => exact ⟨ivs_Up_2_1_b_27, hpr_Up_2_1_b_27⟩
  | 28 => exact ⟨ivs_Up_2_1_b_28, hpr_Up_2_1_b_28⟩
  | 29 => exact ⟨ivs_Up_2_1_b_29, hpr_Up_2_1_b_29⟩
  | 30 => exact ⟨ivs_Up_2_1_b_30, hpr_Up_2_1_b_30⟩
  | 31 => exact ⟨ivs_Up_2_1_b_31, hpr_Up_2_1_b_31⟩
  | 32 => exact ⟨ivs_Up_2_1_b_32, hpr_Up_2_1_b_32⟩
  | 33 => exact ⟨ivs_Up_2_1_b_33, hpr_Up_2_1_b_33⟩
  | 34 => exact ⟨ivs_Up_2_1_b_34, hpr_Up_2_1_b_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
