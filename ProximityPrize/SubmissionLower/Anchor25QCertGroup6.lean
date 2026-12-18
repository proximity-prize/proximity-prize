import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_9_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB177, yT177)
  | 5 => (yB249, yT249)
  | 7 => (yB205, yT205)
  | 9 => (yB275, yT275)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_9_1_8_2 : statsWU 209 66 33 = (204612, 24646787, 8747299, 3522665795) := by decide +kernel
private theorem hst_Lo_9_1_8_5 : statsWU 202 54 28 = (137984, 15748012, 4842936, 2162464668) := by decide +kernel
private theorem hst_Lo_9_1_8_7 : statsWU 202 62 30 = (175956, 20411578, 7066264, 2816569294) := by decide +kernel
private theorem hst_Lo_9_1_8_9 : statsWU 187 49 24 = (106275, 11203400, 3383575, 1423529900) := by decide +kernel
private def ivs_Lo_9_1_8 : List AQInterval := [⟨5,175,3,1033259,1271750,0,0,0⟩,⟨7,176,3,1271751,1395727,27179534264,26991939457,0⟩,⟨7,178,3,1395728,1511167,29195526681,29004721335,0⟩,⟨7,180,3,1511168,1658792,11979530464,11791935657,0⟩,⟨7,183,3,1658793,1825125,0,0,0⟩,⟨2,191,3,1825126,2001039,0,0,0⟩,⟨9,165,2,2001040,2295103,28143799361,28061352386,0⟩,⟨9,169,2,2295104,2610592,21947795862,21864574737,0⟩,⟨5,183,2,2610593,2950710,30167741766,30062228694,0⟩,⟨5,187,2,2950711,3309935,11351741766,11248096182,0⟩,⟨2,161,0,3309936,3970000,0,0,0⟩]
private def mask_Lo_9_1_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204612, 24646787, 8747299, 3522665795)
  | 5 => (137984, 15748012, 4842936, 2162464668)
  | 7 => (175956, 20411578, 7066264, 2816569294)
  | 9 => (106275, 11203400, 3383575, 1423529900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_8 : checkProfileFor 2550 false 8 9 1 ivs_Lo_9_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_8) (mask := mask_Lo_9_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_8_7.symm | inr hi => subst hi; exact hst_Lo_9_1_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_9_2 : statsWU 208 66 33 = (203456, 24405183, 8696622, 3472170559) := by decide +kernel
private theorem hst_Lo_9_1_9_5 : statsWU 201 54 28 = (137200, 15589644, 4814838, 2130474332) := by decide +kernel
private theorem hst_Lo_9_1_9_7 : statsWU 201 62 30 = (174933, 20204932, 7024166, 2774826802) := by decide +kernel
private theorem hst_Lo_9_1_9_9 : statsWU 186 49 24 = (105625, 11081850, 3362450, 1400800050) := by decide +kernel
private def ivs_Lo_9_1_9 : List AQInterval := [⟨5,177,3,1164330,1275908,0,0,0⟩,⟨7,179,3,1275909,1552426,29911522916,29719151802,0⟩,⟨7,181,3,1552427,1701179,12827526681,12638345859,0⟩,⟨7,183,3,1701180,1820270,0,0,0⟩,⟨2,190,3,1820271,1942520,0,0,0⟩,⟨2,193,3,1942521,2088478,719452495,502021550,0⟩,⟨9,166,2,2088479,2361020,28935797609,28852576484,0⟩,⟨9,169,2,2361021,2665062,12543799361,12462900686,0⟩,⟨5,184,2,2665063,3005829,31283739693,31177292877,0⟩,⟨5,187,2,3005830,3306739,11351741766,11248096182,0⟩,⟨2,160,0,3306740,3970000,0,0,0⟩]
private def mask_Lo_9_1_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203456, 24405183, 8696622, 3472170559)
  | 5 => (137200, 15589644, 4814838, 2130474332)
  | 7 => (174933, 20204932, 7024166, 2774826802)
  | 9 => (105625, 11081850, 3362450, 1400800050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_9 : checkProfileFor 2550 false 9 9 1 ivs_Lo_9_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_9) (mask := mask_Lo_9_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_9_7.symm | inr hi => subst hi; exact hst_Lo_9_1_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_10_2 : statsWU 207 66 33 = (202300, 24164735, 8645945, 3422157375) := by decide +kernel
private theorem hst_Lo_9_1_10_5 : statsWU 200 54 28 = (136416, 15432060, 4786740, 2098799948) := by decide +kernel
private theorem hst_Lo_9_1_10_7 : statsWU 200 62 30 = (173910, 19999309, 6982068, 2733496579) := by decide +kernel
private theorem hst_Lo_9_1_10_9 : statsWU 185 49 24 = (104975, 10960950, 3341325, 1378312650) := by decide +kernel
private def ivs_Lo_9_1_10 : List AQInterval := [⟨7,181,3,1295401,1616567,31399515444,31204030262,0⟩,⟨7,182,3,1616568,1767401,0,0,0⟩,⟨7,184,3,1767402,1858879,0,0,0⟩,⟨2,191,3,1858880,1990903,0,0,0⟩,⟨9,165,2,1990904,2288170,28143799361,28061352386,0⟩,⟨9,169,2,2288171,2604692,21947795862,21864574737,0⟩,⟨5,183,2,2604693,2943708,30167741766,30062228694,0⟩,⟨5,187,2,2943709,3303591,11351741766,11248096182,0⟩,⟨2,196,2,3303592,3735185,66251642019,66102948051,0⟩,⟨2,161,0,3735186,3970000,0,0,0⟩]
private def mask_Lo_9_1_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202300, 24164735, 8645945, 3422157375)
  | 5 => (136416, 15432060, 4786740, 2098799948)
  | 7 => (173910, 19999309, 6982068, 2733496579)
  | 9 => (104975, 10960950, 3341325, 1378312650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_10 : checkProfileFor 2550 false 10 9 1 ivs_Lo_9_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_10) (mask := mask_Lo_9_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_10_7.symm | inr hi => subst hi; exact hst_Lo_9_1_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_11_2 : statsWU 206 66 33 = (201144, 23925443, 8595268, 3372623931) := by decide +kernel
private theorem hst_Lo_9_1_11_5 : statsWU 199 54 28 = (135632, 15275260, 4758642, 2067439948) := by decide +kernel
private theorem hst_Lo_9_1_11_7 : statsWU 199 62 30 = (172887, 19794709, 6939970, 2692576579) := by decide +kernel
private theorem hst_Lo_9_1_11_9 : statsWU 184 49 24 = (104325, 10840700, 3320200, 1356066400) := by decide +kernel
private def ivs_Lo_9_1_11 : List AQInterval := [⟨7,183,3,1426472,1627752,32527508056,32328977884,0⟩,⟨7,183,3,1627753,1809966,0,0,0⟩,⟨7,185,3,1809967,1892297,0,0,0⟩,⟨2,192,3,1892298,2033836,0,0,0⟩,⟨9,166,2,2033837,2354337,28935797609,28852576484,0⟩,⟨9,169,2,2354338,2658975,12543799361,12462900686,0⟩,⟨5,183,2,2658976,2940288,30167741766,30062228694,0⟩,⟨5,187,2,2940289,3300489,11351741766,11248096182,0⟩,⟨5,191,2,3300490,3582437,0,0,0⟩,⟨2,199,2,3582438,3970000,54967639199,54818945628,0⟩]
private def mask_Lo_9_1_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201144, 23925443, 8595268, 3372623931)
  | 5 => (135632, 15275260, 4758642, 2067439948)
  | 7 => (172887, 19794709, 6939970, 2692576579)
  | 9 => (104325, 10840700, 3320200, 1356066400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_11 : checkProfileFor 2550 false 11 9 1 ivs_Lo_9_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_11) (mask := mask_Lo_9_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_11_7.symm | inr hi => subst hi; exact hst_Lo_9_1_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_12_2 : statsWU 205 66 33 = (199988, 23687307, 8544591, 3323567915) := by decide +kernel
private theorem hst_Lo_9_1_12_5 : statsWU 198 54 28 = (134848, 15119244, 4730544, 2036392764) := by decide +kernel
private theorem hst_Lo_9_1_12_7 : statsWU 198 62 30 = (171864, 19591132, 6897872, 2652064756) := by decide +kernel
private theorem hst_Lo_9_1_12_9 : statsWU 183 49 24 = (103675, 10721100, 3299075, 1334060000) := by decide +kernel
private def ivs_Lo_9_1_12 : List AQInterval := [⟨7,185,3,1557543,1803049,15295511739,15100153994,0⟩,⟨7,185,3,1803050,1885792,0,0,0⟩,⟨2,192,3,1885793,2025900,0,0,0⟩,⟨9,166,2,2025901,2351090,28935797609,28852576484,0⟩,⟨9,169,2,2351091,2656013,12543799361,12462900686,0⟩,⟨5,183,2,2656014,2936923,30167741766,30062228694,0⟩,⟨5,187,2,2936924,3297435,11351741766,11248096182,0⟩,⟨5,191,2,3297436,3579252,0,0,0⟩,⟨2,199,2,3579253,3949026,54955639199,54806946819,0⟩,⟨2,160,0,3949027,3970000,0,0,0⟩]
private def mask_Lo_9_1_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199988, 23687307, 8544591, 3323567915)
  | 5 => (134848, 15119244, 4730544, 2036392764)
  | 7 => (171864, 19591132, 6897872, 2652064756)
  | 9 => (103675, 10721100, 3299075, 1334060000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_12 : checkProfileFor 2550 false 12 9 1 ivs_Lo_9_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_12) (mask := mask_Lo_9_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_12_7.symm | inr hi => subst hi; exact hst_Lo_9_1_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_13_2 : statsWU 204 66 33 = (198832, 23450327, 8493914, 3274987015) := by decide +kernel
private theorem hst_Lo_9_1_13_5 : statsWU 197 54 28 = (134064, 14964012, 4702446, 2005656828) := by decide +kernel
private theorem hst_Lo_9_1_13_7 : statsWU 197 62 30 = (170841, 19388578, 6855774, 2611959064) := by decide +kernel
private theorem hst_Lo_9_1_13_9 : statsWU 182 49 24 = (103025, 10602150, 3277950, 1312292150) := by decide +kernel
private def ivs_Lo_9_1_13 : List AQInterval := [⟨7,188,3,1688614,1929500,0,0,0⟩,⟨9,165,2,1929501,2210779,37543795862,37459026834,0⟩,⟨9,168,2,2210780,2537219,21135797609,21053350634,0⟩,⟨5,182,2,2537220,2867905,29075743845,28971164517,0⟩,⟨5,186,2,2867906,3234623,10259743845,10157032005,0⟩,⟨5,190,2,3234624,3523328,0,0,0⟩,⟨7,193,2,3523329,3854803,29659688239,29532975367,0⟩,⟨2,202,2,3854804,3970000,24635642019,24491078439,0⟩]
private def mask_Lo_9_1_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198832, 23450327, 8493914, 3274987015)
  | 5 => (134064, 14964012, 4702446, 2005656828)
  | 7 => (170841, 19388578, 6855774, 2611959064)
  | 9 => (103025, 10602150, 3277950, 1312292150)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_13 : checkProfileFor 2550 false 13 9 1 ivs_Lo_9_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_13) (mask := mask_Lo_9_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_13_7.symm | inr hi => subst hi; exact hst_Lo_9_1_13_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_14_2 : statsWU 203 66 33 = (197676, 23214503, 8443237, 3226878919) := by decide +kernel
private theorem hst_Lo_9_1_14_5 : statsWU 196 54 28 = (133280, 14809564, 4674348, 1975230572) := by decide +kernel
private theorem hst_Lo_9_1_14_7 : statsWU 196 62 30 = (169818, 19187047, 6813676, 2572257457) := by decide +kernel
private theorem hst_Lo_9_1_14_9 : statsWU 181 49 24 = (102375, 10483850, 3256825, 1290761550) := by decide +kernel
private def ivs_Lo_9_1_14 : List AQInterval := [⟨2,195,3,1819685,2111204,627444159,406712953,0⟩,⟨9,167,2,2111205,2406550,29743795862,29659800984,0⟩,⟨9,170,2,2406551,2712205,13335797609,13254124784,0⟩,⟨5,184,2,2712206,3052622,19667743845,19564098261,0⟩,⟨5,188,2,3052623,3401037,851743845,749965749,0⟩,⟨7,192,2,3401038,3707287,44059685711,43930540023,0⟩,⟨2,200,2,3707288,3970000,38491642019,38345703231,0⟩]
private def mask_Lo_9_1_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197676, 23214503, 8443237, 3226878919)
  | 5 => (133280, 14809564, 4674348, 1975230572)
  | 7 => (169818, 19187047, 6813676, 2572257457)
  | 9 => (102375, 10483850, 3256825, 1290761550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_14 : checkProfileFor 2550 false 14 9 1 ivs_Lo_9_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_14) (mask := mask_Lo_9_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_14_7.symm | inr hi => subst hi; exact hst_Lo_9_1_14_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_15_2 : statsWU 202 66 33 = (196520, 22979835, 8392560, 3179241315) := by decide +kernel
private theorem hst_Lo_9_1_15_5 : statsWU 195 54 28 = (132496, 14655900, 4646250, 1945112428) := by decide +kernel
private theorem hst_Lo_9_1_15_7 : statsWU 195 62 30 = (168795, 18986539, 6771578, 2532957889) := by decide +kernel
private theorem hst_Lo_9_1_15_9 : statsWU 180 49 24 = (101725, 10366200, 3235700, 1269466900) := by decide +kernel
private def ivs_Lo_9_1_15 : List AQInterval := [⟨2,197,3,1950756,2110071,1747435915,1523320681,0⟩,⟨9,167,2,2110072,2403615,29731795862,29647802175,0⟩,⟨9,170,2,2403616,2709450,13335797609,13254124784,0⟩,⟨5,184,2,2709451,3049307,19667743845,19564098261,0⟩,⟨5,188,2,3049308,3398031,851743845,749965749,0⟩,⟨7,192,2,3398032,3702962,44019685711,43890543993,0⟩,⟨2,200,2,3702963,3970000,38467642019,38321705613,0⟩]
private def mask_Lo_9_1_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196520, 22979835, 8392560, 3179241315)
  | 5 => (132496, 14655900, 4646250, 1945112428)
  | 7 => (168795, 18986539, 6771578, 2532957889)
  | 9 => (101725, 10366200, 3235700, 1269466900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_15 : checkProfileFor 2550 false 15 9 1 ivs_Lo_9_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_15) (mask := mask_Lo_9_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_205.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_15_7.symm | inr hi => subst hi; exact hst_Lo_9_1_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_16_2 : statsWU 201 66 33 = (195364, 22746323, 8341883, 3132071891) := by decide +kernel
private theorem hst_Lo_9_1_16_5 : statsWU 194 54 28 = (131712, 14503020, 4618152, 1915300828) := by decide +kernel
private theorem hst_Lo_9_1_16_9 : statsWU 179 49 24 = (101075, 10249200, 3214575, 1248406900) := by decide +kernel
private def ivs_Lo_9_1_16 : List AQInterval := [⟨9,167,2,2081827,2400807,29707795862,29623804557,0⟩,⟨9,170,2,2400808,2706749,13335797609,13254124784,0⟩,⟨5,184,2,2706750,3046047,19667743845,19564098261,0⟩,⟨5,188,2,3046048,3337935,12467739693,12363160365,0⟩,⟨5,191,2,3337936,3566560,0,0,0⟩,⟨2,199,2,3566561,3918550,54747639199,54598967463,0⟩,⟨2,203,2,3918551,3970000,27147639199,27001706763,0⟩]
private def mask_Lo_9_1_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195364, 22746323, 8341883, 3132071891)
  | 5 => (131712, 14503020, 4618152, 1915300828)
  | 9 => (101075, 10249200, 3214575, 1248406900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_16 : checkProfileFor 2550 false 16 9 1 ivs_Lo_9_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_16) (mask := mask_Lo_9_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_275.symm)
    (by intro i hi; unfold mask_Lo_9_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_16_5.symm | inr hi => subst hi; exact hst_Lo_9_1_16_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_17_2 : statsWU 200 66 33 = (194208, 22513967, 8291206, 3085368335) := by decide +kernel
private theorem hst_Lo_9_1_17_5 : statsWU 193 54 28 = (130928, 14350924, 4590054, 1885794204) := by decide +kernel
private theorem hst_Lo_9_1_17_7 : statsWU 193 62 30 = (166749, 18588592, 6687382, 2455556686) := by decide +kernel
private def ivs_Lo_9_1_17 : List AQInterval := [⟨5,179,2,2212898,2509151,48943741766,48836365176,0⟩,⟨5,182,2,2509152,2854865,29075743845,28971164517,0⟩,⟨5,186,2,2854866,3161930,21871739693,21766227018,0⟩,⟨5,189,2,3161931,3448405,1943741766,1841029926,0⟩,⟨7,192,2,3448406,3771127,27499690778,27374200269,0⟩,⟨2,201,2,3771128,3970000,22051644851,21908462037,0⟩]
private def mask_Lo_9_1_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194208, 22513967, 8291206, 3085368335)
  | 5 => (130928, 14350924, 4590054, 1885794204)
  | 7 => (166749, 18588592, 6687382, 2455556686)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_17 : checkProfileFor 2550 false 17 9 1 ivs_Lo_9_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_17) (mask := mask_Lo_9_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_17_5.symm | inr hi => subst hi; exact hst_Lo_9_1_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_18_2 : statsWU 199 66 33 = (193052, 22282767, 8240529, 3039128335) := by decide +kernel
private theorem hst_Lo_9_1_18_5 : statsWU 192 54 28 = (130144, 14199612, 4561956, 1856590988) := by decide +kernel
private theorem hst_Lo_9_1_18_7 : statsWU 192 62 30 = (165726, 18391153, 6645284, 2417450959) := by decide +kernel
private def ivs_Lo_9_1_18 : List AQInterval := [⟨5,181,2,2343969,2720236,39535741766,39429298920,0⟩,⟨5,184,2,2720237,3039693,19667743845,19564098261,0⟩,⟨5,188,2,3039694,3331724,12463739693,12359160762,0⟩,⟨5,191,2,3331725,3559907,0,0,0⟩,⟨7,194,2,3559908,3896721,31599685711,31471776678,0⟩,⟨2,203,2,3896722,3970000,27003639199,26857721055,0⟩]
private def mask_Lo_9_1_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193052, 22282767, 8240529, 3039128335)
  | 5 => (130144, 14199612, 4561956, 1856590988)
  | 7 => (165726, 18391153, 6645284, 2417450959)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_18 : checkProfileFor 2550 false 18 9 1 ivs_Lo_9_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_18) (mask := mask_Lo_9_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_18_5.symm | inr hi => subst hi; exact hst_Lo_9_1_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_19_2 : statsWU 198 66 33 = (191896, 22052723, 8189852, 2993349579) := by decide +kernel
private theorem hst_Lo_9_1_19_5 : statsWU 191 54 28 = (129360, 14049084, 4533858, 1827689612) := by decide +kernel
private def ivs_Lo_9_1_19 : List AQInterval := [⟨5,182,2,2475040,2780214,40551739693,40444373028,0⟩,⟨5,185,2,2780215,3099667,20743741766,20639164026,0⟩,⟨5,188,2,3099668,3386014,851743845,749965749,0⟩,⟨5,192,2,3386015,3603892,0,0,0⟩,⟨2,199,2,3603893,3970000,35739644851,35595103503,0⟩]
private def mask_Lo_9_1_19 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_9_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191896, 22052723, 8189852, 2993349579)
  | 5 => (129360, 14049084, 4533858, 1827689612)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_19 : checkProfileFor 2550 false 19 9 1 ivs_Lo_9_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_19) (mask := mask_Lo_9_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Lo_9_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_19_2.symm | inr hi => subst hi; exact hst_Lo_9_1_19_5.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_20_2 : statsWU 197 66 33 = (190740, 21823835, 8139175, 2948029755) := by decide +kernel
private theorem hst_Lo_9_1_20_5 : statsWU 190 54 28 = (128576, 13899340, 4505760, 1799088508) := by decide +kernel
private theorem hst_Lo_9_1_20_7 : statsWU 190 62 30 = (163680, 17999344, 6561088, 2342419024) := by decide +kernel
private def ivs_Lo_9_1_20 : List AQInterval := [⟨5,184,2,2606111,2971454,31143739693,31037306772,0⟩,⟨5,187,2,2971455,3273116,11335741766,11232097770,0⟩,⟨5,190,2,3273117,3501797,0,0,0⟩,⟨7,193,2,3501798,3828272,29323688239,29197008715,0⟩,⟨2,202,2,3828273,3970000,24299642019,24155111787,0⟩]
private def mask_Lo_9_1_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190740, 21823835, 8139175, 2948029755)
  | 5 => (128576, 13899340, 4505760, 1799088508)
  | 7 => (163680, 17999344, 6561088, 2342419024)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_20 : checkProfileFor 2550 false 20 9 1 ivs_Lo_9_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_20) (mask := mask_Lo_9_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_20_5.symm | inr hi => subst hi; exact hst_Lo_9_1_20_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_21_2 : statsWU 196 66 33 = (189584, 21596103, 8088498, 2903166551) := by decide +kernel
private theorem hst_Lo_9_1_21_5 : statsWU 189 54 28 = (127792, 13750380, 4477662, 1770786108) := by decide +kernel
private def ivs_Lo_9_1_21 : List AQInterval := [⟨5,185,2,2737182,3093983,20679741766,20575170378,0⟩,⟨5,188,2,3093984,3379787,847743845,745966146,0⟩,⟨5,192,2,3379788,3597504,0,0,0⟩,⟨2,199,2,3597505,3970000,35483644851,35339128911,0⟩]
private def mask_Lo_9_1_21 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_9_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189584, 21596103, 8088498, 2903166551)
  | 5 => (127792, 13750380, 4477662, 1770786108)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_21 : checkProfileFor 2550 false 21 9 1 ivs_Lo_9_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_21) (mask := mask_Lo_9_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => subst hi; exact hyWU_249.symm)
    (by intro i hi; unfold mask_Lo_9_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_21_2.symm | inr hi => subst hi; exact hst_Lo_9_1_21_5.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_22_2 : statsWU 195 66 33 = (188428, 21369527, 8037821, 2858757655) := by decide +kernel
private theorem hst_Lo_9_1_22_5 : statsWU 188 54 28 = (127008, 13602204, 4449564, 1742780844) := by decide +kernel
private theorem hst_Lo_9_1_22_7 : statsWU 188 62 30 = (161634, 17611627, 6476892, 2268946141) := by decide +kernel
private def ivs_Lo_9_1_22 : List AQInterval := [⟨5,187,2,2868253,3267422,11271741766,11168104122,0⟩,⟨5,190,2,3267423,3495575,0,0,0⟩,⟨7,193,2,3495576,3821324,28999688239,28873040872,0⟩,⟨2,202,2,3821325,3970000,23975642019,23831143944,0⟩]
private def mask_Lo_9_1_22 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188428, 21369527, 8037821, 2858757655)
  | 5 => (127008, 13602204, 4449564, 1742780844)
  | 7 => (161634, 17611627, 6476892, 2268946141)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_22 : checkProfileFor 2550 false 22 9 1 ivs_Lo_9_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_22) (mask := mask_Lo_9_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_22_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_22_5.symm | inr hi => subst hi; exact hst_Lo_9_1_22_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_23_2 : statsWU 194 66 33 = (187272, 21144107, 7987144, 2814800755) := by decide +kernel
private theorem hst_Lo_9_1_23_5 : statsWU 187 54 28 = (126224, 13454812, 4421466, 1715071148) := by decide +kernel
private theorem hst_Lo_9_1_23_7 : statsWU 187 62 30 = (160611, 17419303, 6434794, 2232789229) := by decide +kernel
private def ivs_Lo_9_1_23 : List AQInterval := [⟨5,188,2,2999324,3317930,12243739693,12139182597,0⟩,⟨5,191,2,3317931,3544078,0,0,0⟩,⟨7,194,2,3544079,3880424,30679685711,30551867988,0⟩,⟨2,202,2,3880425,3970000,23755642019,23611165779,0⟩]
private def mask_Lo_9_1_23 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187272, 21144107, 7987144, 2814800755)
  | 5 => (126224, 13454812, 4421466, 1715071148)
  | 7 => (160611, 17419303, 6434794, 2232789229)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_23 : checkProfileFor 2550 false 23 9 1 ivs_Lo_9_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_23) (mask := mask_Lo_9_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_249.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_23_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_1_23_5.symm | inr hi => subst hi; exact hst_Lo_9_1_23_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_24_2 : statsWU 193 66 33 = (186116, 20919843, 7936467, 2771293539) := by decide +kernel
private theorem hst_Lo_9_1_24_7 : statsWU 186 62 30 = (159588, 17228002, 6392696, 2197015942) := by decide +kernel
private def ivs_Lo_9_1_24 : List AQInterval := [⟨7,190,2,3130395,3430551,54135685711,54005539980,0⟩,⟨7,192,2,3430552,3742091,26659690778,26534283639,0⟩,⟨2,201,2,3742092,3970000,39279639199,39132502662,0⟩]
private def mask_Lo_9_1_24 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (186116, 20919843, 7936467, 2771293539)
  | 7 => (159588, 17228002, 6392696, 2197015942)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_24 : checkProfileFor 2550 false 24 9 1 ivs_Lo_9_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_24) (mask := mask_Lo_9_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_24_2.symm | inr hi => subst hi; exact hst_Lo_9_1_24_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_25_2 : statsWU 192 66 33 = (184960, 20696735, 7885790, 2728233695) := by decide +kernel
private theorem hst_Lo_9_1_25_7 : statsWU 185 62 30 = (158565, 17037724, 6350598, 2161624234) := by decide +kernel
private def ivs_Lo_9_1_25 : List AQInterval := [⟨7,191,2,3261466,3593511,40115688239,39987937609,0⟩,⟨7,194,2,3593512,3941683,14383690778,14259502032,0⟩,⟨2,203,2,3941684,3970000,25407639199,25261879458,0⟩]
private def mask_Lo_9_1_25 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (184960, 20696735, 7885790, 2728233695)
  | 7 => (158565, 17037724, 6350598, 2161624234)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_25 : checkProfileFor 2550 false 25 9 1 ivs_Lo_9_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_25) (mask := mask_Lo_9_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_25_2.symm | inr hi => subst hi; exact hst_Lo_9_1_25_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_26_2 : statsWU 191 66 33 = (183804, 20474783, 7835113, 2685618911) := by decide +kernel
private theorem hst_Lo_9_1_26_7 : statsWU 184 62 30 = (157542, 16848469, 6308500, 2126612059) := by decide +kernel
private def ivs_Lo_9_1_26 : List AQInterval := [⟨7,193,2,3392537,3719000,43047683195,42917639096,0⟩,⟨2,200,2,3719001,3970000,36267642019,36121923963,0⟩]
private def mask_Lo_9_1_26 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (183804, 20474783, 7835113, 2685618911)
  | 7 => (157542, 16848469, 6308500, 2126612059)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_26 : checkProfileFor 2550 false 26 9 1 ivs_Lo_9_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_26) (mask := mask_Lo_9_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_26_2.symm | inr hi => subst hi; exact hst_Lo_9_1_26_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_27_2 : statsWU 190 66 33 = (182648, 20253987, 7784436, 2643446875) := by decide +kernel
private theorem hst_Lo_9_1_27_7 : statsWU 183 62 30 = (156519, 16660237, 6266402, 2091977371) := by decide +kernel
private def ivs_Lo_9_1_27 : List AQInterval := [⟨7,195,2,3523608,3922610,30771683195,30642857489,0⟩,⟨2,203,2,3922611,3970000,24507639199,24361968783,0⟩]
private def mask_Lo_9_1_27 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (182648, 20253987, 7784436, 2643446875)
  | 7 => (156519, 16660237, 6266402, 2091977371)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_27 : checkProfileFor 2550 false 27 9 1 ivs_Lo_9_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_27) (mask := mask_Lo_9_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_177.symm | inr hi => subst hi; exact hyWU_205.symm)
    (by intro i hi; unfold mask_Lo_9_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_1_27_2.symm | inr hi => subst hi; exact hst_Lo_9_1_27_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_28_2 : statsWU 189 66 33 = (181492, 20034347, 7733759, 2601715275) := by decide +kernel
private def ivs_Lo_9_1_28 : List AQInterval := [⟨2,201,2,3654679,3970000,37223639199,37076706720,0⟩]
private def mask_Lo_9_1_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (181492, 20034347, 7733759, 2601715275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_28 : checkProfileFor 2550 false 28 9 1 ivs_Lo_9_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_28) (mask := mask_Lo_9_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_177.symm)
    (by intro i hi; unfold mask_Lo_9_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_1_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_9_1_29_2 : statsWU 188 66 33 = (180336, 19815863, 7683082, 2560421799) := by decide +kernel
private def ivs_Lo_9_1_29 : List AQInterval := [⟨2,202,2,3785750,3970000,21371642019,21227402391,0⟩]
private def mask_Lo_9_1_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (180336, 19815863, 7683082, 2560421799)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_1_29 : checkProfileFor 2550 false 29 9 1 ivs_Lo_9_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_1) (ySt := yStLit) (pSt := pSt_Lo_9_1_29) (mask := mask_Lo_9_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_177.symm)
    (by intro i hi; unfold mask_Lo_9_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_1_29_2.symm)
    (by decide +kernel)

theorem groupLo_9_1_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 9 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Lo_9_1_8, hpr_Lo_9_1_8⟩
  | 9 => exact ⟨ivs_Lo_9_1_9, hpr_Lo_9_1_9⟩
  | 10 => exact ⟨ivs_Lo_9_1_10, hpr_Lo_9_1_10⟩
  | 11 => exact ⟨ivs_Lo_9_1_11, hpr_Lo_9_1_11⟩
  | 12 => exact ⟨ivs_Lo_9_1_12, hpr_Lo_9_1_12⟩
  | 13 => exact ⟨ivs_Lo_9_1_13, hpr_Lo_9_1_13⟩
  | 14 => exact ⟨ivs_Lo_9_1_14, hpr_Lo_9_1_14⟩
  | 15 => exact ⟨ivs_Lo_9_1_15, hpr_Lo_9_1_15⟩
  | 16 => exact ⟨ivs_Lo_9_1_16, hpr_Lo_9_1_16⟩
  | 17 => exact ⟨ivs_Lo_9_1_17, hpr_Lo_9_1_17⟩
  | 18 => exact ⟨ivs_Lo_9_1_18, hpr_Lo_9_1_18⟩
  | 19 => exact ⟨ivs_Lo_9_1_19, hpr_Lo_9_1_19⟩
  | 20 => exact ⟨ivs_Lo_9_1_20, hpr_Lo_9_1_20⟩
  | 21 => exact ⟨ivs_Lo_9_1_21, hpr_Lo_9_1_21⟩
  | 22 => exact ⟨ivs_Lo_9_1_22, hpr_Lo_9_1_22⟩
  | 23 => exact ⟨ivs_Lo_9_1_23, hpr_Lo_9_1_23⟩
  | 24 => exact ⟨ivs_Lo_9_1_24, hpr_Lo_9_1_24⟩
  | 25 => exact ⟨ivs_Lo_9_1_25, hpr_Lo_9_1_25⟩
  | 26 => exact ⟨ivs_Lo_9_1_26, hpr_Lo_9_1_26⟩
  | 27 => exact ⟨ivs_Lo_9_1_27, hpr_Lo_9_1_27⟩
  | 28 => exact ⟨ivs_Lo_9_1_28, hpr_Lo_9_1_28⟩
  | 29 => exact ⟨ivs_Lo_9_1_29, hpr_Lo_9_1_29⟩
  | _ + 30 => omega

private def pTbl_Hi_8_4 (idx : Nat) : BTree Nat × BTree Nat :=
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

private theorem hst_Hi_8_4_4_0 : statsWU 226 67 29 = (226395, 29256825, 9761325, 4509966825) := by decide +kernel
private theorem hst_Hi_8_4_4_3 : statsWU 212 61 29 = (180675, 21824880, 7146110, 3152739150) := by decide +kernel
private theorem hst_Hi_8_4_4_4 : statsWU 206 55 25 = (144677, 16836131, 5152225, 2357512521) := by decide +kernel
private def ivs_Hi_8_4_4 : List AQInterval := [⟨0,186,4,507776,818957,15654689663,15328842385,0⟩,⟨4,168,3,818958,1106735,11470111095,11312679951,0⟩,⟨4,173,3,1106736,1414119,1633114209,1479522849,0⟩,⟨4,178,3,1414120,1627730,0,0,0⟩,⟨3,186,3,1627731,1916726,2215034197,2029524037,0⟩,⟨0,200,3,1916727,2159010,13200923801,12968678801,0⟩,⟨0,168,0,2159011,4770000,0,0,0⟩]
private def mask_Hi_8_4_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226395, 29256825, 9761325, 4509966825)
  | 3 => (180675, 21824880, 7146110, 3152739150)
  | 4 => (144677, 16836131, 5152225, 2357512521)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_4 : checkProfileFor 0 true 4 8 4 ivs_Hi_8_4_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_4) (mask := mask_Hi_8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Hi_8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_4_3.symm | inr hi => subst hi; exact hst_Hi_8_4_4_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_5_0 : statsWU 225 67 29 = (225225, 28992405, 9709660, 4450207905) := by decide +kernel
private theorem hst_Hi_8_4_5_3 : statsWU 211 61 29 = (179685, 21615000, 7106055, 3108244590) := by decide +kernel
private theorem hst_Hi_8_4_5_4 : statsWU 205 55 25 = (143871, 16670095, 5122910, 2323309105) := by decide +kernel
private def ivs_Hi_8_4_5 : List AQInterval := [⟨0,189,4,638847,964206,6693695188,6372413013,0⟩,⟨4,170,3,964207,1236133,6469114209,6314242921,0⟩,⟨4,175,3,1236134,1493999,1976607990,1820456774,0⟩,⟨3,183,3,1494000,1726534,8155034197,7967951917,0⟩,⟨3,187,3,1726535,1955986,2611030501,2423948221,0⟩,⟨0,201,3,1955987,2198168,13815919535,13581818163,0⟩,⟨0,205,3,2198169,2466832,0,0,0⟩,⟨0,169,0,2466833,4770000,0,0,0⟩]
private def mask_Hi_8_4_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225225, 28992405, 9709660, 4450207905)
  | 3 => (179685, 21615000, 7106055, 3108244590)
  | 4 => (143871, 16670095, 5122910, 2323309105)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_5 : checkProfileFor 0 true 5 8 4 ivs_Hi_8_4_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_5) (mask := mask_Hi_8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Hi_8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_5_3.symm | inr hi => subst hi; exact hst_Hi_8_4_5_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_6_0 : statsWU 224 67 29 = (224055, 28729155, 9657995, 4390976655) := by decide +kernel
private theorem hst_Hi_8_4_6_3 : statsWU 210 61 29 = (178695, 21406110, 7066000, 3064168800) := by decide +kernel
private theorem hst_Hi_8_4_6_4 : statsWU 204 55 25 = (143065, 16504865, 5093595, 2289436955) := by decide +kernel
private def ivs_Hi_8_4_6 : List AQInterval := [⟨0,192,4,769918,1065904,0,0,0⟩,⟨4,172,3,1065905,1320229,6806607990,6649178434,0⟩,⟨4,176,3,1320230,1541914,0,0,0⟩,⟨3,184,3,1541915,1768405,8545030501,8356377689,0⟩,⟨3,188,3,1768406,1992175,3020526818,2831874006,0⟩,⟨0,202,3,1992176,2287034,5582428082,5353899002,0⟩,⟨0,207,3,2287035,2555032,0,0,0⟩,⟨0,168,0,2555033,4770000,0,0,0⟩]
private def mask_Hi_8_4_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224055, 28729155, 9657995, 4390976655)
  | 3 => (178695, 21406110, 7066000, 3064168800)
  | 4 => (143065, 16504865, 5093595, 2289436955)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_6 : checkProfileFor 0 true 6 8 4 ivs_Hi_8_4_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_6) (mask := mask_Hi_8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Hi_8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_6_3.symm | inr hi => subst hi; exact hst_Hi_8_4_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_7_0 : statsWU 223 67 29 = (222885, 28467075, 9606330, 4332270735) := by decide +kernel
private theorem hst_Hi_8_4_7_3 : statsWU 209 61 29 = (177705, 21198210, 7025945, 3020509800) := by decide +kernel
private theorem hst_Hi_8_4_7_4 : statsWU 203 55 25 = (142259, 16340441, 5064280, 2255894459) := by decide +kernel
private def ivs_Hi_8_4_7 : List AQInterval := [⟨4,172,3,900989,1315209,6797607990,6640180816,0⟩,⟨4,176,3,1315210,1537073,0,0,0⟩,⟨3,184,3,1537074,1761142,8536030501,8347380071,0⟩,⟨3,188,3,1761143,1985871,3011526818,2822876388,0⟩,⟨0,202,3,1985872,2279546,5580928082,5352399399,0⟩,⟨0,207,3,2279547,2548532,0,0,0⟩,⟨0,211,3,2548533,2704651,0,0,0⟩,⟨0,168,0,2704652,4770000,0,0,0⟩]
private def mask_Hi_8_4_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222885, 28467075, 9606330, 4332270735)
  | 3 => (177705, 21198210, 7025945, 3020509800)
  | 4 => (142259, 16340441, 5064280, 2255894459)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_7 : checkProfileFor 0 true 7 8 4 ivs_Hi_8_4_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_7) (mask := mask_Hi_8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Hi_8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_7_3.symm | inr hi => subst hi; exact hst_Hi_8_4_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_8_0 : statsWU 222 67 29 = (221715, 28206165, 9554665, 4274087805) := by decide +kernel
private theorem hst_Hi_8_4_8_3 : statsWU 208 61 29 = (176715, 20991300, 6985890, 2977265610) := by decide +kernel
private theorem hst_Hi_8_4_8_4 : statsWU 202 55 25 = (141453, 16176823, 5034965, 2222680005) := by decide +kernel
private def ivs_Hi_8_4_8 : List AQInterval := [⟨4,174,3,1032060,1387473,7123101811,6963135425,0⟩,⟨4,177,3,1387474,1570155,0,0,0⟩,⟨3,185,3,1570156,1799408,8909526818,8719315384,0⟩,⟨3,188,3,1799409,1993380,0,0,0⟩,⟨0,202,3,1993381,2272162,5576428082,5347900590,0⟩,⟨0,207,3,2272163,2541851,0,0,0⟩,⟨0,211,3,2541852,2697368,0,0,0⟩,⟨0,198,2,2697369,3326247,54127120150,53961993955,0⟩,⟨0,170,0,3326248,4770000,0,0,0⟩]
private def mask_Hi_8_4_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221715, 28206165, 9554665, 4274087805)
  | 3 => (176715, 20991300, 6985890, 2977265610)
  | 4 => (141453, 16176823, 5034965, 2222680005)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_8 : checkProfileFor 0 true 8 8 4 ivs_Hi_8_4_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_8) (mask := mask_Hi_8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => subst hi; exact hyWU_247.symm)
    (by intro i hi; unfold mask_Hi_8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_8_3.symm | inr hi => subst hi; exact hst_Hi_8_4_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_9_0 : statsWU 221 67 29 = (220545, 27946425, 9503000, 4216425525) := by decide +kernel
private theorem hst_Hi_8_4_9_3 : statsWU 207 61 29 = (175725, 20785380, 6945835, 2934434250) := by decide +kernel
private theorem hst_Hi_8_4_9_4 : statsWU 201 55 25 = (140647, 16014011, 5005650, 2189791981) := by decide +kernel
private theorem hst_Hi_8_4_9_8 : statsWU 186 50 21 = (106920, 11242055, 3432748, 1422009215) := by decide +kernel
private def ivs_Hi_8_4_9 : List AQInterval := [⟨4,176,3,1163131,1511593,2113104895,1955688837,0⟩,⟨3,184,3,1511594,1747015,8494030501,8305391187,0⟩,⟨3,188,3,1747016,1972599,2969526818,2780887504,0⟩,⟨0,201,3,1972600,2213116,4998932377,4772262845,0⟩,⟨0,206,3,2213117,2487957,0,0,0⟩,⟨0,210,3,2487958,2654944,0,0,0⟩,⟨8,172,2,2654945,2952226,5293297609,5211547369,0⟩,⟨0,201,2,2952227,3580712,49838617291,49673491096,0⟩,⟨0,171,0,3580713,4770000,0,0,0⟩]
private def mask_Hi_8_4_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220545, 27946425, 9503000, 4216425525)
  | 3 => (175725, 20785380, 6945835, 2934434250)
  | 4 => (140647, 16014011, 5005650, 2189791981)
  | 8 => (106920, 11242055, 3432748, 1422009215)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_9 : checkProfileFor 0 true 9 8 4 ivs_Hi_8_4_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_9) (mask := mask_Hi_8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_9_4.symm | inr hi => subst hi; exact hst_Hi_8_4_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_10_0 : statsWU 220 67 29 = (219375, 27687855, 9451335, 4159281555) := by decide +kernel
private theorem hst_Hi_8_4_10_3 : statsWU 206 61 29 = (174735, 20580450, 6905780, 2892013740) := by decide +kernel
private theorem hst_Hi_8_4_10_4 : statsWU 200 55 25 = (139841, 15852005, 4976335, 2157228775) := by decide +kernel
private theorem hst_Hi_8_4_10_8 : statsWU 185 50 21 = (106260, 11119295, 3411089, 1399175855) := by decide +kernel
private def ivs_Hi_8_4_10 : List AQInterval := [⟨4,179,3,1294202,1626724,0,0,0⟩,⟨3,186,3,1626725,1876307,2183534197,1998032374,0⟩,⟨0,200,3,1876308,2113367,13107923801,12875703415,0⟩,⟨0,204,3,2113368,2351114,6708919535,6476699149,0⟩,⟨0,208,3,2351115,2571446,0,0,0⟩,⟨0,212,3,2571447,2713209,0,0,0⟩,⟨8,173,2,2713210,3062680,1981299361,1901121241,0⟩,⟨0,202,2,3062681,3668167,43597120150,43434780895,0⟩,⟨0,170,0,3668168,4770000,0,0,0⟩]
private def mask_Hi_8_4_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219375, 27687855, 9451335, 4159281555)
  | 3 => (174735, 20580450, 6905780, 2892013740)
  | 4 => (139841, 15852005, 4976335, 2157228775)
  | 8 => (106260, 11119295, 3411089, 1399175855)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_10 : checkProfileFor 0 true 10 8 4 ivs_Hi_8_4_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_10) (mask := mask_Hi_8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_10_4.symm | inr hi => subst hi; exact hst_Hi_8_4_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_11_0 : statsWU 219 67 29 = (218205, 27430455, 9399670, 4102653555) := by decide +kernel
private theorem hst_Hi_8_4_11_3 : statsWU 205 61 29 = (173745, 20376510, 6865725, 2850002100) := by decide +kernel
private theorem hst_Hi_8_4_11_4 : statsWU 199 55 25 = (139035, 15690805, 4947020, 2124988775) := by decide +kernel
private theorem hst_Hi_8_4_11_8 : statsWU 184 50 21 = (105600, 10997195, 3389430, 1376587355) := by decide +kernel
private def ivs_Hi_8_4_11 : List AQInterval := [⟨4,181,3,1425273,1668686,0,0,0⟩,⟨3,186,3,1668687,1869309,2158034197,1972539123,0⟩,⟨0,200,3,1869310,2105434,13058423801,12826216516,0⟩,⟨0,204,3,2105435,2344324,6659419535,6427212250,0⟩,⟨0,208,3,2344325,2564441,0,0,0⟩,⟨0,212,3,2564442,2704810,0,0,0⟩,⟨8,173,2,2704811,3054781,1981299361,1901121241,0⟩,⟨4,187,2,3054782,3424368,8795745929,8692551734,0⟩,⟨0,168,0,3424369,4770000,0,0,0⟩]
private def mask_Hi_8_4_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218205, 27430455, 9399670, 4102653555)
  | 3 => (173745, 20376510, 6865725, 2850002100)
  | 4 => (139035, 15690805, 4947020, 2124988775)
  | 8 => (105600, 10997195, 3389430, 1376587355)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_11 : checkProfileFor 0 true 11 8 4 ivs_Hi_8_4_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_11) (mask := mask_Hi_8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_11_4.symm | inr hi => subst hi; exact hst_Hi_8_4_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_12_0 : statsWU 218 67 29 = (217035, 27174225, 9348005, 4046539185) := by decide +kernel
private theorem hst_Hi_8_4_12_3 : statsWU 204 61 29 = (172755, 20173560, 6825670, 2808397350) := by decide +kernel
private theorem hst_Hi_8_4_12_4 : statsWU 198 55 25 = (138229, 15530411, 4917705, 2093070369) := by decide +kernel
private theorem hst_Hi_8_4_12_8 : statsWU 183 50 21 = (104940, 10875755, 3367771, 1354242395) := by decide +kernel
private def ivs_Hi_8_4_12 : List AQInterval := [⟨3,188,3,1556344,1884774,9691015857,9496246069,0⟩,⟨0,200,3,1884775,2097606,12993923801,12761733587,0⟩,⟨0,204,3,2097607,2337228,6594919535,6362729321,0⟩,⟨0,208,3,2337229,2557422,0,0,0⟩,⟨0,211,3,2557423,2665461,0,0,0⟩,⟨8,172,2,2665462,2926509,5293297609,5211547369,0⟩,⟨8,175,2,2926510,3197827,0,0,0⟩,⟨4,189,2,3197828,3542967,9805241766,9700127679,0⟩,⟨0,207,2,3542968,4088193,34043617291,33882671506,0⟩,⟨0,170,0,4088194,4770000,0,0,0⟩]
private def mask_Hi_8_4_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217035, 27174225, 9348005, 4046539185)
  | 3 => (172755, 20173560, 6825670, 2808397350)
  | 4 => (138229, 15530411, 4917705, 2093070369)
  | 8 => (104940, 10875755, 3367771, 1354242395)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_12 : checkProfileFor 0 true 12 8 4 ivs_Hi_8_4_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_12) (mask := mask_Hi_8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_12_4.symm | inr hi => subst hi; exact hst_Hi_8_4_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_13_0 : statsWU 217 67 29 = (215865, 26919165, 9296340, 3990936105) := by decide +kernel
private theorem hst_Hi_8_4_13_3 : statsWU 203 61 29 = (171765, 19971600, 6785615, 2767197510) := by decide +kernel
private theorem hst_Hi_8_4_13_4 : statsWU 197 55 25 = (137423, 15370823, 4888390, 2061471945) := by decide +kernel
private theorem hst_Hi_8_4_13_8 : statsWU 182 50 21 = (104280, 10754975, 3346112, 1332139655) := by decide +kernel
private def ivs_Hi_8_4_13 : List AQInterval := [⟨3,190,3,1687415,2019287,3412019495,3220355835,0⟩,⟨0,202,3,2019288,2234488,5439928082,5211436717,0⟩,⟨0,206,3,2234489,2459071,0,0,0⟩,⟨0,210,3,2459072,2623983,0,0,0⟩,⟨8,172,2,2623984,2918003,5293297609,5211547369,0⟩,⟨8,175,2,2918004,3189383,0,0,0⟩,⟨4,189,2,3189384,3534560,9805241766,9700127679,0⟩,⟨0,207,2,3534561,4031489,34043617291,33882671506,0⟩,⟨0,169,0,4031490,4770000,0,0,0⟩]
private def mask_Hi_8_4_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215865, 26919165, 9296340, 3990936105)
  | 3 => (171765, 19971600, 6785615, 2767197510)
  | 4 => (137423, 15370823, 4888390, 2061471945)
  | 8 => (104280, 10754975, 3346112, 1332139655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_13 : checkProfileFor 0 true 13 8 4 ivs_Hi_8_4_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_13) (mask := mask_Hi_8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_13_4.symm | inr hi => subst hi; exact hst_Hi_8_4_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_14_0 : statsWU 216 67 29 = (214695, 26665275, 9244675, 3935841975) := by decide +kernel
private theorem hst_Hi_8_4_14_1 : statsWU 186 65 29 = (171495, 18630980, 7156090, 2381300390) := by decide +kernel
private theorem hst_Hi_8_4_14_3 : statsWU 202 61 29 = (170775, 19770630, 6745560, 2726400600) := by decide +kernel
private theorem hst_Hi_8_4_14_4 : statsWU 196 55 25 = (136617, 15212041, 4859075, 2030191891) := by decide +kernel
private theorem hst_Hi_8_4_14_8 : statsWU 181 50 21 = (103620, 10634855, 3324453, 1310277815) := by decide +kernel
private def ivs_Hi_8_4_14 : List AQInterval := [⟨3,192,3,1818486,2107906,0,0,0⟩,⟨0,204,3,2107907,2322012,6413419535,6181277358,0⟩,⟨0,208,3,2322013,2541148,38415285,0,0⟩,⟨0,211,3,2541149,2648017,0,0,0⟩,⟨8,172,2,2648018,2909641,5293297609,5211547369,0⟩,⟨8,175,2,2909642,3181077,0,0,0⟩,⟨4,189,2,3181078,3525465,9805241766,9700127679,0⟩,⟨1,186,2,3525466,3987678,14342691631,14216473024,0⟩,⟨0,168,0,3987679,4770000,0,0,0⟩]
private def mask_Hi_8_4_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214695, 26665275, 9244675, 3935841975)
  | 1 => (171495, 18630980, 7156090, 2381300390)
  | 3 => (170775, 19770630, 6745560, 2726400600)
  | 4 => (136617, 15212041, 4859075, 2030191891)
  | 8 => (103620, 10634855, 3324453, 1310277815)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_14 : checkProfileFor 0 true 14 8 4 ivs_Hi_8_4_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_14) (mask := mask_Hi_8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_213.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_14_4.symm | inr hi => subst hi; exact hst_Hi_8_4_14_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_15_0 : statsWU 215 67 29 = (213525, 26412555, 9193010, 3881254455) := by decide +kernel
private theorem hst_Hi_8_4_15_1 : statsWU 185 65 29 = (170385, 18424520, 7108415, 2342898830) := by decide +kernel
private theorem hst_Hi_8_4_15_4 : statsWU 195 55 25 = (135811, 15054065, 4829760, 1999228595) := by decide +kernel
private theorem hst_Hi_8_4_15_8 : statsWU 180 50 21 = (102960, 10515395, 3302794, 1288655555) := by decide +kernel
private def ivs_Hi_8_4_15 : List AQInterval := [⟨0,205,3,1949557,2273880,15059402641,14818265238,0⟩,⟨0,207,3,2273881,2488764,0,0,0⟩,⟨0,210,3,2488765,2607486,0,0,0⟩,⟨8,172,2,2607487,2901423,5293297609,5211547369,0⟩,⟨8,175,2,2901424,3172910,0,0,0⟩,⟨4,189,2,3172911,3516098,9805241766,9700127679,0⟩,⟨1,185,2,3516099,3914355,13309194272,13184297675,0⟩,⟨1,190,2,3914356,4379949,4394691631,4271105928,0⟩,⟨0,169,0,4379950,4770000,0,0,0⟩]
private def mask_Hi_8_4_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213525, 26412555, 9193010, 3881254455)
  | 1 => (170385, 18424520, 7108415, 2342898830)
  | 4 => (135811, 15054065, 4829760, 1999228595)
  | 8 => (102960, 10515395, 3302794, 1288655555)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_15 : checkProfileFor 0 true 15 8 4 ivs_Hi_8_4_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_15) (mask := mask_Hi_8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_15_4.symm | inr hi => subst hi; exact hst_Hi_8_4_15_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_16_0 : statsWU 214 67 29 = (212355, 26161005, 9141345, 3827171205) := by decide +kernel
private theorem hst_Hi_8_4_16_1 : statsWU 184 65 29 = (169275, 18219170, 7060740, 2304909080) := by decide +kernel
private theorem hst_Hi_8_4_16_4 : statsWU 194 55 25 = (135005, 14896895, 4800445, 1968580445) := by decide +kernel
private theorem hst_Hi_8_4_16_8 : statsWU 179 50 21 = (102300, 10396595, 3281135, 1267271555) := by decide +kernel
private def ivs_Hi_8_4_16 : List AQInterval := [⟨0,207,3,2080628,2420526,7569906837,7332417467,0⟩,⟨0,209,3,2420527,2564038,0,0,0⟩,⟨0,212,3,2564039,2652636,0,0,0⟩,⟨8,172,2,2652637,2892442,5293297609,5211547369,0⟩,⟨8,175,2,2892443,3164644,0,0,0⟩,⟨4,188,2,3164645,3446113,9296743845,9192589704,0⟩,⟨1,185,2,3446114,3904831,13255194272,13130311967,0⟩,⟨1,190,2,3904832,4372402,4352691631,4229117044,0⟩,⟨0,168,0,4372403,4770000,0,0,0⟩]
private def mask_Hi_8_4_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8))))
private def pSt_Hi_8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212355, 26161005, 9141345, 3827171205)
  | 1 => (169275, 18219170, 7060740, 2304909080)
  | 4 => (135005, 14896895, 4800445, 1968580445)
  | 8 => (102300, 10396595, 3281135, 1267271555)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_16 : checkProfileFor 0 true 16 8 4 ivs_Hi_8_4_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_16) (mask := mask_Hi_8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_274.symm)
    (by intro i hi; unfold mask_Hi_8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_16_4.symm | inr hi => subst hi; exact hst_Hi_8_4_16_8.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_17_0 : statsWU 213 67 29 = (211185, 25910625, 9089680, 3773589885) := by decide +kernel
private theorem hst_Hi_8_4_17_1 : statsWU 183 65 29 = (168165, 18014930, 7013065, 2267328920) := by decide +kernel
private theorem hst_Hi_8_4_17_4 : statsWU 193 55 25 = (134199, 14740531, 4771130, 1938245829) := by decide +kernel
private theorem hst_Hi_8_4_17_8 : statsWU 178 50 21 = (101640, 10278455, 3259476, 1246124495) := by decide +kernel
private theorem hst_Hi_8_4_17_12 : statsWU 193 63 27 = (168350, 18804436, 6796272, 2485907382) := by decide +kernel
private def ivs_Hi_8_4_17 : List AQInterval := [⟨0,209,3,2211699,2553543,77411052,0,0⟩,⟨0,211,3,2553544,2617189,0,0,0⟩,⟨8,172,2,2617190,2883091,5291797609,5210047766,0⟩,⟨8,175,2,2883092,3155388,0,0,0⟩,⟨4,188,2,3155389,3436811,9296743845,9192589704,0⟩,⟨12,192,2,3436812,3888691,13991690778,13865226428,0⟩,⟨1,190,2,3888692,4364985,4298691631,4175131336,0⟩,⟨0,216,2,4364986,4770000,6742120150,6589535185,0⟩]
private def mask_Hi_8_4_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Hi_8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211185, 25910625, 9089680, 3773589885)
  | 1 => (168165, 18014930, 7013065, 2267328920)
  | 4 => (134199, 14740531, 4771130, 1938245829)
  | 8 => (101640, 10278455, 3259476, 1246124495)
  | 12 => (168350, 18804436, 6796272, 2485907382)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_17 : checkProfileFor 0 true 17 8 4 ivs_Hi_8_4_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_17) (mask := mask_Hi_8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_17_8.symm | inr hi => subst hi; exact hst_Hi_8_4_17_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_18_0 : statsWU 212 67 29 = (210015, 25661415, 9038015, 3720508155) := by decide +kernel
private theorem hst_Hi_8_4_18_1 : statsWU 182 65 29 = (167055, 17811800, 6965390, 2230156130) := by decide +kernel
private theorem hst_Hi_8_4_18_4 : statsWU 192 55 25 = (133393, 14584973, 4741815, 1908223135) := by decide +kernel
private theorem hst_Hi_8_4_18_8 : statsWU 177 50 21 = (100980, 10160975, 3237817, 1225213055) := by decide +kernel
private theorem hst_Hi_8_4_18_12 : statsWU 192 63 27 = (167314, 18604488, 6753306, 2447317418) := by decide +kernel
private def ivs_Hi_8_4_18 : List AQInterval := [⟨0,211,3,2342770,2603896,0,0,0⟩,⟨8,172,2,2603897,2873928,5287297609,5205548957,0⟩,⟨8,175,2,2873929,3146296,0,0,0⟩,⟨4,188,2,3146297,3427651,9296743845,9192589704,0⟩,⟨12,191,2,3427652,3807184,13153193327,13027962853,0⟩,⟨1,189,2,3807185,4297329,3265194272,3142955987,0⟩,⟨0,215,2,4297330,4755980,12983617291,12828245386,0⟩,⟨0,168,0,4755981,4770000,0,0,0⟩]
private def mask_Hi_8_4_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Hi_8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210015, 25661415, 9038015, 3720508155)
  | 1 => (167055, 17811800, 6965390, 2230156130)
  | 4 => (133393, 14584973, 4741815, 1908223135)
  | 8 => (100980, 10160975, 3237817, 1225213055)
  | 12 => (167314, 18604488, 6753306, 2447317418)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_18 : checkProfileFor 0 true 18 8 4 ivs_Hi_8_4_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_18) (mask := mask_Hi_8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_18_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_18_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_18_8.symm | inr hi => subst hi; exact hst_Hi_8_4_18_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_19_0 : statsWU 211 67 29 = (208845, 25413375, 8986350, 3667923675) := by decide +kernel
private theorem hst_Hi_8_4_19_1 : statsWU 181 65 29 = (165945, 17609780, 6917715, 2193388490) := by decide +kernel
private theorem hst_Hi_8_4_19_4 : statsWU 191 55 25 = (132587, 14430221, 4712500, 1878510751) := by decide +kernel
private theorem hst_Hi_8_4_19_8 : statsWU 176 50 21 = (100320, 10044155, 3216158, 1204535915) := by decide +kernel
private theorem hst_Hi_8_4_19_12 : statsWU 191 63 27 = (166278, 18405576, 6710340, 2409126314) := by decide +kernel
private def ivs_Hi_8_4_19 : List AQInterval := [⟨0,214,3,2473841,2613562,0,0,0⟩,⟨8,172,2,2613563,2864986,5278297609,5196551339,0⟩,⟨8,175,2,2864987,3094431,2657795862,2576049592,0⟩,⟨4,188,2,3094432,3417821,9296743845,9192589704,0⟩,⟨12,191,2,3417822,3797470,13130693327,13005468808,0⟩,⟨1,189,2,3797471,4289856,3197694272,3075473852,0⟩,⟨0,215,2,4289857,4748362,12982117291,12826745783,0⟩,⟨0,221,2,4748363,4770000,0,0,0⟩]
private def mask_Hi_8_4_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Hi_8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208845, 25413375, 8986350, 3667923675)
  | 1 => (165945, 17609780, 6917715, 2193388490)
  | 4 => (132587, 14430221, 4712500, 1878510751)
  | 8 => (100320, 10044155, 3216158, 1204535915)
  | 12 => (166278, 18405576, 6710340, 2409126314)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_19 : checkProfileFor 0 true 19 8 4 ivs_Hi_8_4_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_19) (mask := mask_Hi_8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_19_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_19_8.symm | inr hi => subst hi; exact hst_Hi_8_4_19_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_20_0 : statsWU 210 67 29 = (207675, 25166505, 8934685, 3615834105) := by decide +kernel
private theorem hst_Hi_8_4_20_1 : statsWU 180 65 29 = (164835, 17408870, 6870040, 2157023780) := by decide +kernel
private theorem hst_Hi_8_4_20_4 : statsWU 190 55 25 = (131781, 14276275, 4683185, 1849107065) := by decide +kernel
private theorem hst_Hi_8_4_20_8 : statsWU 175 50 21 = (99660, 9927995, 3194499, 1184091755) := by decide +kernel
private theorem hst_Hi_8_4_20_12 : statsWU 190 63 27 = (165242, 18207700, 6667374, 2371331998) := by decide +kernel
private def ivs_Hi_8_4_20 : List AQInterval := [⟨8,173,2,2604912,2910700,5590295862,5507773457,0⟩,⟨8,175,2,2910701,3128583,0,0,0⟩,⟨4,188,2,3128584,3407344,9295243845,9191090101,0⟩,⟨12,191,2,3407345,3787907,13099193327,12973977145,0⟩,⟨1,189,2,3787908,4282361,3115194272,2992995687,0⟩,⟨0,215,2,4282362,4740416,12977617291,12822246974,0⟩,⟨0,221,2,4740417,4770000,0,0,0⟩]
private def mask_Hi_8_4_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 8) || ((i == 12)))))
private def pSt_Hi_8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207675, 25166505, 8934685, 3615834105)
  | 1 => (164835, 17408870, 6870040, 2157023780)
  | 4 => (131781, 14276275, 4683185, 1849107065)
  | 8 => (99660, 9927995, 3194499, 1184091755)
  | 12 => (165242, 18207700, 6667374, 2371331998)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_20 : checkProfileFor 0 true 20 8 4 ivs_Hi_8_4_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_20) (mask := mask_Hi_8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_274.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_20_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_20_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_20_8.symm | inr hi => subst hi; exact hst_Hi_8_4_20_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_21_1 : statsWU 179 65 29 = (163725, 17209070, 6822365, 2121059780) := by decide +kernel
private theorem hst_Hi_8_4_21_6 : statsWU 234 74 34 = (284130, 38325980, 13582030, 6132251510) := by decide +kernel
private theorem hst_Hi_8_4_21_12 : statsWU 189 63 27 = (164206, 18010860, 6624408, 2333932398) := by decide +kernel
private theorem hst_Hi_8_4_21_13 : statsWU 209 72 30 = (231942, 28256934, 10654080, 4054676744) := by decide +kernel
private def ivs_Hi_8_4_21 : List AQInterval := [⟨6,235,3,2735983,3122638,6638221596,6327438086,0⟩,⟨6,239,3,3122639,3326019,0,0,0⟩,⟨6,242,3,3326020,3429900,0,0,0⟩,⟨12,191,2,3429901,3777260,13057193327,12931988261,0⟩,⟨1,188,2,3777261,4207370,2102696927,1981820352,0⟩,⟨13,214,2,4207371,4724787,19547581224,19376153448,0⟩,⟨13,220,2,4724788,4770000,1648081224,1481390849,0⟩]
private def mask_Hi_8_4_21 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Hi_8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163725, 17209070, 6822365, 2121059780)
  | 6 => (284130, 38325980, 13582030, 6132251510)
  | 12 => (164206, 18010860, 6624408, 2333932398)
  | 13 => (231942, 28256934, 10654080, 4054676744)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_21 : checkProfileFor 0 true 21 8 4 ivs_Hi_8_4_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_21) (mask := mask_Hi_8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Hi_8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_21_12.symm | inr hi => subst hi; exact hst_Hi_8_4_21_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_22_1 : statsWU 178 65 29 = (162615, 17010380, 6774690, 2085494270) := by decide +kernel
private theorem hst_Hi_8_4_22_6 : statsWU 233 74 34 = (282695, 37990190, 13511680, 6053676650) := by decide +kernel
private theorem hst_Hi_8_4_22_12 : statsWU 188 63 27 = (163170, 17815056, 6581442, 2296925442) := by decide +kernel
private theorem hst_Hi_8_4_22_13 : statsWU 208 72 30 = (230609, 27978337, 10591057, 3996449971) := by decide +kernel
private def ivs_Hi_8_4_22 : List AQInterval := [⟨6,237,3,2867054,3189064,7778211390,7463074378,0⟩,⟨6,240,3,3189065,3354644,0,0,0⟩,⟨6,243,3,3354645,3444493,0,0,0⟩,⟨12,192,2,3444494,3842431,13774190778,13647783993,0⟩,⟨1,189,2,3842432,4266079,2899194272,2777052855,0⟩,⟨13,215,2,4266080,4770000,20669578054,20496594832,0⟩]
private def mask_Hi_8_4_22 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Hi_8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162615, 17010380, 6774690, 2085494270)
  | 6 => (282695, 37990190, 13511680, 6053676650)
  | 12 => (163170, 17815056, 6581442, 2296925442)
  | 13 => (230609, 27978337, 10591057, 3996449971)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_22 : checkProfileFor 0 true 22 8 4 ivs_Hi_8_4_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_22) (mask := mask_Hi_8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Hi_8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_22_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_22_12.symm | inr hi => subst hi; exact hst_Hi_8_4_22_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_23_1 : statsWU 177 65 29 = (161505, 16812800, 6727015, 2050325030) := by decide +kernel
private theorem hst_Hi_8_4_23_6 : statsWU 232 74 34 = (281260, 37655835, 13441330, 5975771935) := by decide +kernel
private theorem hst_Hi_8_4_23_12 : statsWU 187 63 27 = (162134, 17620288, 6538476, 2260309058) := by decide +kernel
private theorem hst_Hi_8_4_23_13 : statsWU 207 72 30 = (229276, 27701073, 10528034, 3938779059) := by decide +kernel
private def ivs_Hi_8_4_23 : List AQInterval := [⟨6,240,3,2998125,3344228,0,0,0⟩,⟨6,243,3,3344229,3432712,0,0,0⟩,⟨12,191,2,3432713,3755636,12935693327,12810520418,0⟩,⟨1,188,2,3755637,4119949,8453691631,8329031646,0⟩,⟨13,213,2,4119950,4563519,26486578054,26312055266,0⟩,⟨13,219,2,4563520,4770000,8740078054,8570252173,0⟩]
private def mask_Hi_8_4_23 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Hi_8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161505, 16812800, 6727015, 2050325030)
  | 6 => (281260, 37655835, 13441330, 5975771935)
  | 12 => (162134, 17620288, 6538476, 2260309058)
  | 13 => (229276, 27701073, 10528034, 3938779059)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_23 : checkProfileFor 0 true 23 8 4 ivs_Hi_8_4_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_23) (mask := mask_Hi_8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Hi_8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_23_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_23_12.symm | inr hi => subst hi; exact hst_Hi_8_4_23_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_24_4 : statsWU 186 55 25 = (128557, 13668551, 4565925, 1734547061) := by decide +kernel
private theorem hst_Hi_8_4_24_6 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) := by decide +kernel
private theorem hst_Hi_8_4_24_12 : statsWU 186 63 27 = (161098, 17426556, 6495510, 2224081174) := by decide +kernel
private theorem hst_Hi_8_4_24_13 : statsWU 206 72 30 = (227943, 27425142, 10465011, 3881661342) := by decide +kernel
private def ivs_Hi_8_4_24 : List AQInterval := [⟨6,242,3,3129196,3396030,0,0,0⟩,⟨4,191,2,3396031,3622623,6125741766,6021601520,0⟩,⟨12,194,2,3622624,4034317,9029690778,8904539704,0⟩,⟨13,212,2,4034318,4487195,25243081224,25070146039,0⟩,⟨13,218,2,4487196,4770000,7496581224,7328342946,0⟩]
private def mask_Hi_8_4_24 (i : Nat) : Bool := (i == 4) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Hi_8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (128557, 13668551, 4565925, 1734547061)
  | 6 => (279825, 37322915, 13370980, 5898534495)
  | 12 => (161098, 17426556, 6495510, 2224081174)
  | 13 => (227943, 27425142, 10465011, 3881661342)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_24 : checkProfileFor 0 true 24 8 4 ivs_Hi_8_4_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_24) (mask := mask_Hi_8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Hi_8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_24_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_24_12.symm | inr hi => subst hi; exact hst_Hi_8_4_24_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_25_4 : statsWU 185 55 25 = (127751, 13518635, 4536610, 1706662685) := by decide +kernel
private theorem hst_Hi_8_4_25_6 : statsWU 230 74 34 = (278390, 36991430, 13300630, 5821961460) := by decide +kernel
private theorem hst_Hi_8_4_25_12 : statsWU 185 63 27 = (160062, 17233860, 6452544, 2188239718) := by decide +kernel
private theorem hst_Hi_8_4_25_13 : statsWU 205 72 30 = (226610, 27150544, 10401988, 3825094154) := by decide +kernel
private def ivs_Hi_8_4_25 : List AQInterval := [⟨6,245,3,3260267,3408934,0,0,0⟩,⟨4,191,2,3408935,3673451,1526745929,1425475596,0⟩,⟨12,194,2,3673452,4025603,8930690778,8805565906,0⟩,⟨13,212,2,4025604,4478566,25126081224,24953177005,0⟩,⟨13,218,2,4478567,4770000,15635574897,15462670678,0⟩]
private def mask_Hi_8_4_25 (i : Nat) : Bool := (i == 4) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Hi_8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (127751, 13518635, 4536610, 1706662685)
  | 6 => (278390, 36991430, 13300630, 5821961460)
  | 12 => (160062, 17233860, 6452544, 2188239718)
  | 13 => (226610, 27150544, 10401988, 3825094154)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_25 : checkProfileFor 0 true 25 8 4 ivs_Hi_8_4_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_25) (mask := mask_Hi_8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_137.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_201.symm | inr hi => subst hi; exact hyWU_151.symm)
    (by intro i hi; unfold mask_Hi_8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_25_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_25_12.symm | inr hi => subst hi; exact hst_Hi_8_4_25_13.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_26_0 : statsWU 204 67 29 = (200655, 23709855, 8624695, 3313558755) := by decide +kernel
private theorem hst_Hi_8_4_26_1 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) := by decide +kernel
private theorem hst_Hi_8_4_26_4 : statsWU 184 55 25 = (126945, 13369525, 4507295, 1679077335) := by decide +kernel
private theorem hst_Hi_8_4_26_12 : statsWU 184 63 27 = (159026, 17042200, 6409578, 2152782618) := by decide +kernel
private def ivs_Hi_8_4_26 : List AQInterval := [⟨4,192,2,3391338,3656641,6515739693,6410673246,0⟩,⟨12,194,2,3656642,4016916,8813690778,8688596872,0⟩,⟨1,191,2,4016917,4396252,0,0,0⟩,⟨0,217,2,4396253,4770000,7592617291,7438672204,0⟩]
private def mask_Hi_8_4_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200655, 23709855, 8624695, 3313558755)
  | 1 => (158175, 16226720, 6583990, 1947172730)
  | 4 => (126945, 13369525, 4507295, 1679077335)
  | 12 => (159026, 17042200, 6409578, 2152782618)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_26 : checkProfileFor 0 true 26 8 4 ivs_Hi_8_4_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_26) (mask := mask_Hi_8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_247.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_26_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_26_4.symm | inr hi => subst hi; exact hst_Hi_8_4_26_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_27_0 : statsWU 203 67 29 = (199485, 23471175, 8573030, 3264868035) := by decide +kernel
private theorem hst_Hi_8_4_27_1 : statsWU 173 65 29 = (157065, 16033580, 6536315, 1913566370) := by decide +kernel
private theorem hst_Hi_8_4_27_12 : statsWU 183 63 27 = (157990, 16851576, 6366612, 2117707802) := by decide +kernel
private def ivs_Hi_8_4_27 : List AQInterval := [⟨12,193,2,3522409,3862288,13855188239,13727752033,0⟩,⟨1,189,2,3862289,4223260,1991694272,1869793040,0⟩,⟨0,215,2,4223261,4687288,12736117291,12580810891,0⟩,⟨0,220,2,4687289,4770000,0,0,0⟩]
private def mask_Hi_8_4_27 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199485, 23471175, 8573030, 3264868035)
  | 1 => (157065, 16033580, 6536315, 1913566370)
  | 12 => (157990, 16851576, 6366612, 2117707802)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_27 : checkProfileFor 0 true 27 8 4 ivs_Hi_8_4_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_27) (mask := mask_Hi_8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_27_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_27_1.symm | inr hi => subst hi; exact hst_Hi_8_4_27_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_28_0 : statsWU 202 67 29 = (198315, 23233665, 8521365, 3216653505) := by decide +kernel
private theorem hst_Hi_8_4_28_1 : statsWU 172 65 29 = (155955, 15841550, 6488640, 1880345180) := by decide +kernel
private theorem hst_Hi_8_4_28_12 : statsWU 182 63 27 = (156954, 16661988, 6323646, 2083013198) := by decide +kernel
private def ivs_Hi_8_4_28 : List AQInterval := [⟨12,195,2,3653480,4065592,9193188239,9066985909,0⟩,⟨1,192,2,4065593,4439552,0,0,0⟩,⟨0,217,2,4439553,4770000,7471117291,7317204361,0⟩]
private def mask_Hi_8_4_28 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198315, 23233665, 8521365, 3216653505)
  | 1 => (155955, 15841550, 6488640, 1880345180)
  | 12 => (156954, 16661988, 6323646, 2083013198)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_28 : checkProfileFor 0 true 28 8 4 ivs_Hi_8_4_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_28) (mask := mask_Hi_8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_187.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_28_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_8_4_28_1.symm | inr hi => subst hi; exact hst_Hi_8_4_28_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_29_0 : statsWU 201 67 29 = (197145, 22997325, 8469700, 3168912825) := by decide +kernel
private theorem hst_Hi_8_4_29_12 : statsWU 181 63 27 = (155918, 16473436, 6280680, 2048696734) := by decide +kernel
private def ivs_Hi_8_4_29 : List AQInterval := [⟨12,197,2,3784551,4255968,4531188239,4406219785,0⟩,⟨0,215,2,4255969,4672151,12554617291,12399358928,0⟩,⟨0,220,2,4672152,4770000,0,0,0⟩]
private def mask_Hi_8_4_29 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Hi_8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197145, 22997325, 8469700, 3168912825)
  | 12 => (155918, 16473436, 6280680, 2048696734)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_29 : checkProfileFor 0 true 29 8 4 ivs_Hi_8_4_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_29) (mask := mask_Hi_8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_29_0.symm | inr hi => subst hi; exact hst_Hi_8_4_29_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_30_0 : statsWU 200 67 29 = (195975, 22762155, 8418035, 3121643655) := by decide +kernel
private theorem hst_Hi_8_4_30_12 : statsWU 180 63 27 = (154882, 16285920, 6237714, 2014756338) := by decide +kernel
private def ivs_Hi_8_4_30 : List AQInterval := [⟨12,198,2,3915622,4305153,4967685711,4841598114,0⟩,⟨0,216,2,4305154,4770000,6412120150,6259622525,0⟩]
private def mask_Hi_8_4_30 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Hi_8_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195975, 22762155, 8418035, 3121643655)
  | 12 => (154882, 16285920, 6237714, 2014756338)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_30 : checkProfileFor 0 true 30 8 4 ivs_Hi_8_4_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_30) (mask := mask_Hi_8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_30_0.symm | inr hi => subst hi; exact hst_Hi_8_4_30_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_31_0 : statsWU 199 67 29 = (194805, 22528155, 8366370, 3074843655) := by decide +kernel
private theorem hst_Hi_8_4_31_12 : statsWU 179 63 27 = (153846, 16099440, 6194748, 1981189938) := by decide +kernel
private def ivs_Hi_8_4_31 : List AQInterval := [⟨12,200,2,4046693,4484584,305685711,180831990,0⟩,⟨0,218,2,4484585,4770000,1147120150,996015995,0⟩]
private def mask_Hi_8_4_31 (i : Nat) : Bool := (i == 0) || ((i == 12))
private def pSt_Hi_8_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194805, 22528155, 8366370, 3074843655)
  | 12 => (153846, 16099440, 6194748, 1981189938)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_31 : checkProfileFor 0 true 31 8 4 ivs_Hi_8_4_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_31) (mask := mask_Hi_8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_176.symm | inr hi => subst hi; exact hyWU_201.symm)
    (by intro i hi; unfold mask_Hi_8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_8_4_31_0.symm | inr hi => subst hi; exact hst_Hi_8_4_31_12.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_32_0 : statsWU 198 67 29 = (193635, 22295325, 8314705, 3028510485) := by decide +kernel
private def ivs_Hi_8_4_32 : List AQInterval := [⟨0,214,2,4177764,4583386,11324620150,11170822350,0⟩,⟨0,219,2,4583387,4770000,1907617291,1755176834,0⟩]
private def mask_Hi_8_4_32 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_8_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193635, 22295325, 8314705, 3028510485)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_32 : checkProfileFor 0 true 32 8 4 ivs_Hi_8_4_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_32) (mask := mask_Hi_8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_8_4_32_0.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_33_0 : statsWU 197 67 29 = (192465, 22063665, 8263040, 2982641805) := by decide +kernel
private def ivs_Hi_8_4_33 : List AQInterval := [⟨0,216,2,4308835,4770000,6059620150,5907215820,0⟩]
private def mask_Hi_8_4_33 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_8_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192465, 22063665, 8263040, 2982641805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_33 : checkProfileFor 0 true 33 8 4 ivs_Hi_8_4_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_33) (mask := mask_Hi_8_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_8_4_33_0.symm)
    (by decide +kernel)

private theorem hst_Hi_8_4_34_0 : statsWU 196 67 29 = (191295, 21833175, 8211375, 2937235275) := by decide +kernel
private def ivs_Hi_8_4_34 : List AQInterval := [⟨0,217,2,4439906,4770000,6698617291,6544908816,0⟩]
private def mask_Hi_8_4_34 (i : Nat) : Bool := (i == 0)
private def pSt_Hi_8_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191295, 21833175, 8211375, 2937235275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_8_4_34 : checkProfileFor 0 true 34 8 4 ivs_Hi_8_4_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_8_4) (ySt := yStLit) (pSt := pSt_Hi_8_4_34) (mask := mask_Hi_8_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_8_4_34_0.symm)
    (by decide +kernel)

theorem groupHi_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Hi_8_4_4, hpr_Hi_8_4_4⟩
  | 5 => exact ⟨ivs_Hi_8_4_5, hpr_Hi_8_4_5⟩
  | 6 => exact ⟨ivs_Hi_8_4_6, hpr_Hi_8_4_6⟩
  | 7 => exact ⟨ivs_Hi_8_4_7, hpr_Hi_8_4_7⟩
  | 8 => exact ⟨ivs_Hi_8_4_8, hpr_Hi_8_4_8⟩
  | 9 => exact ⟨ivs_Hi_8_4_9, hpr_Hi_8_4_9⟩
  | 10 => exact ⟨ivs_Hi_8_4_10, hpr_Hi_8_4_10⟩
  | 11 => exact ⟨ivs_Hi_8_4_11, hpr_Hi_8_4_11⟩
  | 12 => exact ⟨ivs_Hi_8_4_12, hpr_Hi_8_4_12⟩
  | 13 => exact ⟨ivs_Hi_8_4_13, hpr_Hi_8_4_13⟩
  | 14 => exact ⟨ivs_Hi_8_4_14, hpr_Hi_8_4_14⟩
  | 15 => exact ⟨ivs_Hi_8_4_15, hpr_Hi_8_4_15⟩
  | 16 => exact ⟨ivs_Hi_8_4_16, hpr_Hi_8_4_16⟩
  | 17 => exact ⟨ivs_Hi_8_4_17, hpr_Hi_8_4_17⟩
  | 18 => exact ⟨ivs_Hi_8_4_18, hpr_Hi_8_4_18⟩
  | 19 => exact ⟨ivs_Hi_8_4_19, hpr_Hi_8_4_19⟩
  | 20 => exact ⟨ivs_Hi_8_4_20, hpr_Hi_8_4_20⟩
  | 21 => exact ⟨ivs_Hi_8_4_21, hpr_Hi_8_4_21⟩
  | 22 => exact ⟨ivs_Hi_8_4_22, hpr_Hi_8_4_22⟩
  | 23 => exact ⟨ivs_Hi_8_4_23, hpr_Hi_8_4_23⟩
  | 24 => exact ⟨ivs_Hi_8_4_24, hpr_Hi_8_4_24⟩
  | 25 => exact ⟨ivs_Hi_8_4_25, hpr_Hi_8_4_25⟩
  | 26 => exact ⟨ivs_Hi_8_4_26, hpr_Hi_8_4_26⟩
  | 27 => exact ⟨ivs_Hi_8_4_27, hpr_Hi_8_4_27⟩
  | 28 => exact ⟨ivs_Hi_8_4_28, hpr_Hi_8_4_28⟩
  | 29 => exact ⟨ivs_Hi_8_4_29, hpr_Hi_8_4_29⟩
  | 30 => exact ⟨ivs_Hi_8_4_30, hpr_Hi_8_4_30⟩
  | 31 => exact ⟨ivs_Hi_8_4_31, hpr_Hi_8_4_31⟩
  | 32 => exact ⟨ivs_Hi_8_4_32, hpr_Hi_8_4_32⟩
  | 33 => exact ⟨ivs_Hi_8_4_33, hpr_Hi_8_4_33⟩
  | 34 => exact ⟨ivs_Hi_8_4_34, hpr_Hi_8_4_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
