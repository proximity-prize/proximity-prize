import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_9_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB179, yT179)
  | 5 => (yB251, yT251)
  | 7 => (yB207, yT207)
  | 9 => (yB277, yT277)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_9_3_6_2 : statsWU 211 66 31 = (206208, 25046112, 8801936, 3612543072) := by decide +kernel
private theorem hst_Lo_9_3_6_5 : statsWU 204 54 26 = (139374, 16046541, 4889520, 2224554939) := by decide +kernel
private theorem hst_Lo_9_3_6_7 : statsWU 204 62 28 = (176610, 20664385, 7066430, 2878569435) := by decide +kernel
private theorem hst_Lo_9_3_6_9 : statsWU 189 49 22 = (106582, 11342450, 3378332, 1456140028) := by decide +kernel
private def ivs_Lo_9_3_6 : List AQInterval := [⟨5,171,3,771117,1168826,0,0,0⟩,⟨5,174,3,1168827,1242194,0,0,0⟩,⟨7,176,3,1242195,1381263,31575522916,31382986650,0⟩,⟨7,178,3,1381264,1528415,14543526681,14354175546,0⟩,⟨7,180,3,1528416,1653856,0,0,0⟩,⟨7,183,3,1653857,1777950,0,0,0⟩,⟨9,163,2,1777951,2064726,37391795862,37307041920,0⟩,⟨9,166,2,2064727,2384943,21195797609,21113344679,0⟩,⟨5,181,2,2384944,2792496,38207741766,38101430724,0⟩,⟨2,160,0,2792497,3970000,0,0,0⟩]
private def mask_Lo_9_3_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206208, 25046112, 8801936, 3612543072)
  | 5 => (139374, 16046541, 4889520, 2224554939)
  | 7 => (176610, 20664385, 7066430, 2878569435)
  | 9 => (106582, 11342450, 3378332, 1456140028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_6 : checkProfileFor 2550 false 6 9 3 ivs_Lo_9_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_6) (mask := mask_Lo_9_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_6_7.symm | inr hi => subst hi; exact hst_Lo_9_3_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_7_2 : statsWU 210 66 31 = (205056, 24803040, 8751520, 3561254880) := by decide +kernel
private theorem hst_Lo_9_3_7_7 : statsWU 203 62 28 = (175595, 20457325, 7024815, 2836329195) := by decide +kernel
private theorem hst_Lo_9_3_7_9 : statsWU 188 49 22 = (105938, 11220734, 3357494, 1433135704) := by decide +kernel
private def ivs_Lo_9_3_7 : List AQInterval := [⟨7,175,3,902188,1229409,48979515444,48782285447,0⟩,⟨7,175,3,1229410,1329667,30395526681,30204602235,0⟩,⟨7,177,3,1329668,1477060,13435530464,13247791149,0⟩,⟨7,180,3,1477061,1649506,0,0,0⟩,⟨7,183,3,1649507,1773740,0,0,0⟩,⟨9,163,2,1773741,2061052,37391795862,37307041920,0⟩,⟨9,166,2,2061053,2382060,21195797609,21113344679,0⟩,⟨9,170,2,2382061,2727130,5739797609,5658878687,0⟩,⟨9,174,2,2727131,2976872,0,0,0⟩,⟨2,160,0,2976873,3970000,0,0,0⟩]
private def mask_Lo_9_3_7 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 9)))
private def pSt_Lo_9_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205056, 24803040, 8751520, 3561254880)
  | 7 => (175595, 20457325, 7024815, 2836329195)
  | 9 => (105938, 11220734, 3357494, 1433135704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_7 : checkProfileFor 2550 false 7 9 3 ivs_Lo_9_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_7) (mask := mask_Lo_9_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_7_7.symm | inr hi => subst hi; exact hst_Lo_9_3_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_8_2 : statsWU 209 66 31 = (203904, 24561120, 8701104, 3510451680) := by decide +kernel
private theorem hst_Lo_9_3_8_5 : statsWU 202 54 26 = (137808, 15727860, 4833432, 2159702964) := by decide +kernel
private theorem hst_Lo_9_3_8_7 : statsWU 202 62 28 = (174580, 20251280, 6983200, 2794502060) := by decide +kernel
private theorem hst_Lo_9_3_8_9 : statsWU 187 49 22 = (105294, 11099662, 3336656, 1410374168) := by decide +kernel
private def ivs_Lo_9_3_8 : List AQInterval := [⟨5,175,3,1033259,1248360,0,0,0⟩,⟨7,176,3,1248361,1371649,30983522916,30791045406,0⟩,⟨7,178,3,1371650,1520575,14155526681,13966214055,0⟩,⟨7,180,3,1520576,1645033,0,0,0⟩,⟨7,183,3,1645034,1769036,0,0,0⟩,⟨9,163,2,1769037,2057447,37391795862,37307041920,0⟩,⟨9,166,2,2057448,2379041,21195797609,21113344679,0⟩,⟨9,170,2,2379042,2724199,5739797609,5658878687,0⟩,⟨5,184,2,2724200,3072333,18335743845,18232230462,0⟩,⟨2,160,0,3072334,3970000,0,0,0⟩]
private def mask_Lo_9_3_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203904, 24561120, 8701104, 3510451680)
  | 5 => (137808, 15727860, 4833432, 2159702964)
  | 7 => (174580, 20251280, 6983200, 2794502060)
  | 9 => (105294, 11099662, 3336656, 1410374168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_8 : checkProfileFor 2550 false 8 9 3 ivs_Lo_9_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_8) (mask := mask_Lo_9_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_8_7.symm | inr hi => subst hi; exact hst_Lo_9_3_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_9_2 : statsWU 208 66 31 = (202752, 24320352, 8650688, 3460131168) := by decide +kernel
private theorem hst_Lo_9_3_9_5 : statsWU 201 54 26 = (137025, 15569694, 4805388, 2127753432) := by decide +kernel
private theorem hst_Lo_9_3_9_7 : statsWU 201 62 28 = (173565, 20046250, 6941585, 2753086000) := by decide +kernel
private theorem hst_Lo_9_3_9_9 : statsWU 186 49 22 = (104650, 10979234, 3315818, 1387854132) := by decide +kernel
private def ivs_Lo_9_3_9 : List AQInterval := [⟨5,177,3,1164330,1251419,0,0,0⟩,⟨7,179,3,1251420,1460539,33035511739,32838393299,0⟩,⟨7,179,3,1460540,1591426,0,0,0⟩,⟨7,182,3,1591427,1726323,0,0,0⟩,⟨9,162,2,1726324,1986889,36651797609,36567810671,0⟩,⟨9,165,2,1986890,2309883,20475799361,20394113435,0⟩,⟨9,169,2,2309884,2608895,14207795862,14125342932,0⟩,⟨5,183,2,2608896,2948064,28811741766,28706363277,0⟩,⟨5,187,2,2948065,3304486,10019741766,9916228383,0⟩,⟨2,160,0,3304487,3970000,0,0,0⟩]
private def mask_Lo_9_3_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202752, 24320352, 8650688, 3460131168)
  | 5 => (137025, 15569694, 4805388, 2127753432)
  | 7 => (173565, 20046250, 6941585, 2753086000)
  | 9 => (104650, 10979234, 3315818, 1387854132)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_9 : checkProfileFor 2550 false 9 9 3 ivs_Lo_9_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_9) (mask := mask_Lo_9_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_9_7.symm | inr hi => subst hi; exact hst_Lo_9_3_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_10_2 : statsWU 207 66 31 = (201600, 24080736, 8600272, 3410291040) := by decide +kernel
private theorem hst_Lo_9_3_10_5 : statsWU 200 54 26 = (136242, 15412311, 4777344, 2096119449) := by decide +kernel
private theorem hst_Lo_9_3_10_7 : statsWU 200 62 28 = (172550, 19842235, 6899970, 2712078985) := by decide +kernel
private theorem hst_Lo_9_3_10_9 : statsWU 185 49 22 = (104006, 10859450, 3294980, 1365574308) := by decide +kernel
private def ivs_Lo_9_3_10 : List AQInterval := [⟨7,181,3,1295401,1619732,15975515444,15781561094,0⟩,⟨7,182,3,1619733,1720720,0,0,0⟩,⟨9,162,2,1720721,1983354,36651797609,36567810671,0⟩,⟨9,165,2,1983355,2306708,20475799361,20394113435,0⟩,⟨9,169,2,2306709,2606151,14207795862,14125342932,0⟩,⟨5,183,2,2606152,2944624,28811741766,28706363277,0⟩,⟨5,187,2,2944625,3301364,10019741766,9916228383,0⟩,⟨2,196,2,3301365,3727441,61067642019,60919462563,0⟩,⟨2,161,0,3727442,3970000,0,0,0⟩]
private def mask_Lo_9_3_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201600, 24080736, 8600272, 3410291040)
  | 5 => (136242, 15412311, 4777344, 2096119449)
  | 7 => (172550, 19842235, 6899970, 2712078985)
  | 9 => (104006, 10859450, 3294980, 1365574308)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_10 : checkProfileFor 2550 false 10 9 3 ivs_Lo_9_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_10) (mask := mask_Lo_9_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_10_7.symm | inr hi => subst hi; exact hst_Lo_9_3_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_11_2 : statsWU 206 66 31 = (200448, 23842272, 8549856, 3360928992) := by decide +kernel
private theorem hst_Lo_9_3_11_5 : statsWU 199 54 26 = (135459, 15255711, 4749300, 2064799449) := by decide +kernel
private theorem hst_Lo_9_3_11_9 : statsWU 184 49 22 = (103362, 10740310, 3274142, 1343533408) := by decide +kernel
private def ivs_Lo_9_3_11 : List AQInterval := [⟨2,189,3,1426472,1525518,51295431830,51064777212,0⟩,⟨2,188,3,1525519,1725921,29431448316,29209508642,0⟩,⟨9,162,2,1725922,1979890,36651797609,36567810671,0⟩,⟨9,165,2,1979891,2303592,20475799361,20394113435,0⟩,⟨9,169,2,2303593,2603456,14207795862,14125342932,0⟩,⟨5,183,2,2603457,2941238,28811741766,28706363277,0⟩,⟨5,187,2,2941239,3298289,10019741766,9916228383,0⟩,⟨5,191,2,3298290,3572648,0,0,0⟩,⟨2,199,2,3572649,3970000,49783639199,49635460140,0⟩]
private def mask_Lo_9_3_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_9_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200448, 23842272, 8549856, 3360928992)
  | 5 => (135459, 15255711, 4749300, 2064799449)
  | 9 => (103362, 10740310, 3274142, 1343533408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_11 : checkProfileFor 2550 false 11 9 3 ivs_Lo_9_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_11) (mask := mask_Lo_9_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_11_5.symm | inr hi => subst hi; exact hst_Lo_9_3_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_12_2 : statsWU 205 66 31 = (199296, 23604960, 8499440, 3312042720) := by decide +kernel
private theorem hst_Lo_9_3_12_5 : statsWU 198 54 26 = (134676, 15099894, 4721256, 2033791866) := by decide +kernel
private theorem hst_Lo_9_3_12_7 : statsWU 198 62 28 = (170520, 19437250, 6816740, 2631283970) := by decide +kernel
private theorem hst_Lo_9_3_12_9 : statsWU 183 49 22 = (102718, 10621814, 3253304, 1321730144) := by decide +kernel
private def ivs_Lo_9_3_12 : List AQInterval := [⟨7,186,3,1557543,1771031,607508056,412145944,0⟩,⟨9,163,2,1771032,2043734,37387795862,37303042317,0⟩,⟨9,166,2,2043735,2366653,21195797609,21113344679,0⟩,⟨9,169,2,2366654,2653486,5019799361,4939647443,0⟩,⟨5,183,2,2653487,2937906,28811741766,28706363277,0⟩,⟨5,187,2,2937907,3295261,10019741766,9916228383,0⟩,⟨5,191,2,3295262,3569304,0,0,0⟩,⟨2,199,2,3569305,3945022,49771639199,49623461331,0⟩,⟨2,160,0,3945023,3970000,0,0,0⟩]
private def mask_Lo_9_3_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199296, 23604960, 8499440, 3312042720)
  | 5 => (134676, 15099894, 4721256, 2033791866)
  | 7 => (170520, 19437250, 6816740, 2631283970)
  | 9 => (102718, 10621814, 3253304, 1321730144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_12 : checkProfileFor 2550 false 12 9 3 ivs_Lo_9_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_12) (mask := mask_Lo_9_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_12_7.symm | inr hi => subst hi; exact hst_Lo_9_3_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_13_2 : statsWU 204 66 31 = (198144, 23368800, 8449024, 3263629920) := by decide +kernel
private theorem hst_Lo_9_3_13_5 : statsWU 197 54 26 = (133893, 14944860, 4693212, 2003095134) := by decide +kernel
private theorem hst_Lo_9_3_13_7 : statsWU 197 62 28 = (169505, 19236280, 6775125, 2591491910) := by decide +kernel
private theorem hst_Lo_9_3_13_9 : statsWU 182 49 22 = (102074, 10503962, 3232466, 1300163228) := by decide +kernel
private def ivs_Lo_9_3_13 : List AQInterval := [⟨2,193,3,1688614,1926215,12379440025,12155901235,0⟩,⟨9,165,2,1926216,2238321,29659795862,29575809321,0⟩,⟨9,168,2,2238322,2542083,13467797609,13386111683,0⟩,⟨5,182,2,2542084,2869509,27731743845,27627297909,0⟩,⟨5,186,2,2869510,3232907,8939743845,8837163015,0⟩,⟨5,190,2,3232908,3515171,0,0,0⟩,⟨7,193,2,3515172,3852965,19675688239,19549966279,0⟩,⟨2,202,2,3852966,3970000,19595642019,19451578659,0⟩]
private def mask_Lo_9_3_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198144, 23368800, 8449024, 3263629920)
  | 5 => (133893, 14944860, 4693212, 2003095134)
  | 7 => (169505, 19236280, 6775125, 2591491910)
  | 9 => (102074, 10503962, 3232466, 1300163228)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_13 : checkProfileFor 2550 false 13 9 3 ivs_Lo_9_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_13) (mask := mask_Lo_9_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_13_7.symm | inr hi => subst hi; exact hst_Lo_9_3_13_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_14_2 : statsWU 203 66 31 = (196992, 23133792, 8398608, 3215688288) := by decide +kernel
private theorem hst_Lo_9_3_14_5 : statsWU 196 54 26 = (133110, 14790609, 4665168, 1972707687) := by decide +kernel
private theorem hst_Lo_9_3_14_7 : statsWU 196 62 28 = (168490, 19036325, 6733510, 2552100775) := by decide +kernel
private theorem hst_Lo_9_3_14_9 : statsWU 181 49 22 = (101430, 10386754, 3211628, 1278831372) := by decide +kernel
private def ivs_Lo_9_3_14 : List AQInterval := [⟨2,195,3,1819685,2013209,0,0,0⟩,⟨9,166,2,2013210,2360808,21195797609,21113344679,0⟩,⟨9,169,2,2360809,2648102,5019799361,4939647443,0⟩,⟨5,183,2,2648103,2931404,28811741766,28706363277,0⟩,⟨5,187,2,2931405,3289345,10019741766,9916228383,0⟩,⟨5,191,2,3289346,3562425,0,0,0⟩,⟨7,194,2,3562426,3907065,21727685711,21600756474,0⟩,⟨2,203,2,3907066,3970000,22123639199,21978205395,0⟩]
private def mask_Lo_9_3_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196992, 23133792, 8398608, 3215688288)
  | 5 => (133110, 14790609, 4665168, 1972707687)
  | 7 => (168490, 19036325, 6733510, 2552100775)
  | 9 => (101430, 10386754, 3211628, 1278831372)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_14 : checkProfileFor 2550 false 14 9 3 ivs_Lo_9_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_14) (mask := mask_Lo_9_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_14_7.symm | inr hi => subst hi; exact hst_Lo_9_3_14_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_15_2 : statsWU 202 66 31 = (195840, 22899936, 8348192, 3168215520) := by decide +kernel
private theorem hst_Lo_9_3_15_5 : statsWU 195 54 26 = (132327, 14637141, 4637124, 1942627959) := by decide +kernel
private theorem hst_Lo_9_3_15_7 : statsWU 195 62 28 = (167475, 18837385, 6691895, 2513108535) := by decide +kernel
private theorem hst_Lo_9_3_15_9 : statsWU 180 49 22 = (100786, 10270190, 3190790, 1257733288) := by decide +kernel
private def ivs_Lo_9_3_15 : List AQInterval := [⟨9,166,2,1950756,2288343,30347794121,30263048119,0⟩,⟨9,169,2,2288344,2591896,14203795862,14121343329,0⟩,⟨5,183,2,2591897,2928234,28811741766,28706363277,0⟩,⟨5,187,2,2928235,3286359,10019741766,9916228383,0⟩,⟨5,191,2,3286360,3559068,0,0,0⟩,⟨7,194,2,3559069,3903451,21703685711,21576758856,0⟩,⟨2,203,2,3903452,3970000,22099639199,21954207777,0⟩]
private def mask_Lo_9_3_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195840, 22899936, 8348192, 3168215520)
  | 5 => (132327, 14637141, 4637124, 1942627959)
  | 7 => (167475, 18837385, 6691895, 2513108535)
  | 9 => (100786, 10270190, 3190790, 1257733288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_15 : checkProfileFor 2550 false 15 9 3 ivs_Lo_9_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_15) (mask := mask_Lo_9_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_15_7.symm | inr hi => subst hi; exact hst_Lo_9_3_15_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_16_2 : statsWU 201 66 31 = (194688, 22667232, 8297776, 3121209312) := by decide +kernel
private theorem hst_Lo_9_3_16_5 : statsWU 194 54 26 = (131544, 14484456, 4609080, 1912854384) := by decide +kernel
private theorem hst_Lo_9_3_16_7 : statsWU 194 62 28 = (166460, 18639460, 6650280, 2474513160) := by decide +kernel
private theorem hst_Lo_9_3_16_9 : statsWU 179 49 22 = (100142, 10154270, 3169952, 1236867688) := by decide +kernel
private def ivs_Lo_9_3_16 : List AQInterval := [⟨9,167,2,2081827,2414424,21895795862,21812579898,0⟩,⟨9,170,2,2414425,2702212,5739797609,5658878687,0⟩,⟨5,184,2,2702213,3045924,18335743845,18232230462,0⟩,⟨5,188,2,3045925,3336128,11123739693,11019293757,0⟩,⟨7,191,2,3336129,3645147,31775688239,31648765354,0⟩,⟨2,200,2,3645148,3970000,33339642019,33194214567,0⟩]
private def mask_Lo_9_3_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_9_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194688, 22667232, 8297776, 3121209312)
  | 5 => (131544, 14484456, 4609080, 1912854384)
  | 7 => (166460, 18639460, 6650280, 2474513160)
  | 9 => (100142, 10154270, 3169952, 1236867688)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_16 : checkProfileFor 2550 false 16 9 3 ivs_Lo_9_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_16) (mask := mask_Lo_9_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_207.symm | inr hi => subst hi; exact hyWU_277.symm)
    (by intro i hi; unfold mask_Lo_9_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_16_7.symm | inr hi => subst hi; exact hst_Lo_9_3_16_9.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_17_2 : statsWU 200 66 31 = (193536, 22435680, 8247360, 3074667360) := by decide +kernel
private theorem hst_Lo_9_3_17_5 : statsWU 193 54 26 = (130761, 14332554, 4581036, 1883385396) := by decide +kernel
private theorem hst_Lo_9_3_17_7 : statsWU 193 62 28 = (165445, 18442550, 6608665, 2436312620) := by decide +kernel
private def ivs_Lo_9_3_17 : List AQInterval := [⟨5,179,2,2212898,2516393,47563741766,47456502141,0⟩,⟨5,182,2,2516394,2856712,27731743845,27627297909,0⟩,⟨5,186,2,2856713,3160832,20515739693,20410361601,0⟩,⟨5,189,2,3160833,3446177,623741766,521160936,0⟩,⟨7,192,2,3446178,3773416,17611690778,17487181653,0⟩,⟨2,201,2,3773417,3970000,17059644851,16916957493,0⟩]
private def mask_Lo_9_3_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193536, 22435680, 8247360, 3074667360)
  | 5 => (130761, 14332554, 4581036, 1883385396)
  | 7 => (165445, 18442550, 6608665, 2436312620)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_17 : checkProfileFor 2550 false 17 9 3 ivs_Lo_9_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_17) (mask := mask_Lo_9_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_17_5.symm | inr hi => subst hi; exact hst_Lo_9_3_17_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_18_2 : statsWU 199 66 31 = (192384, 22205280, 8196944, 3028587360) := by decide +kernel
private theorem hst_Lo_9_3_18_5 : statsWU 192 54 26 = (129978, 14181435, 4552992, 1854219429) := by decide +kernel
private theorem hst_Lo_9_3_18_7 : statsWU 192 62 28 = (164430, 18246655, 6567050, 2398504885) := by decide +kernel
private def ivs_Lo_9_3_18 : List AQInterval := [⟨5,181,2,2343969,2723833,38167741766,38061434694,0⟩,⟨5,184,2,2723834,3039636,18335743845,18232230462,0⟩,⟨5,188,2,3039637,3329976,11119739693,11015294154,0⟩,⟨7,191,2,3329977,3637173,31631688239,31504779646,0⟩,⟨2,200,2,3637174,3970000,33195642019,33050228859,0⟩]
private def mask_Lo_9_3_18 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192384, 22205280, 8196944, 3028587360)
  | 5 => (129978, 14181435, 4552992, 1854219429)
  | 7 => (164430, 18246655, 6567050, 2398504885)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_18 : checkProfileFor 2550 false 18 9 3 ivs_Lo_9_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_18) (mask := mask_Lo_9_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_18_5.symm | inr hi => subst hi; exact hst_Lo_9_3_18_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_19_2 : statsWU 198 66 31 = (191232, 21976032, 8146528, 2982967008) := by decide +kernel
private theorem hst_Lo_9_3_19_5 : statsWU 191 54 26 = (129195, 14031099, 4524948, 1825354917) := by decide +kernel
private theorem hst_Lo_9_3_19_7 : statsWU 191 62 28 = (163415, 18051775, 6525435, 2361087925) := by decide +kernel
private def ivs_Lo_9_3_19 : List AQInterval := [⟨5,182,2,2475040,2783169,39171739693,39064509993,0⟩,⟨5,185,2,2783170,3099092,19399741766,19295297418,0⟩,⟨5,189,2,3099093,3439896,623741766,521160936,0⟩,⟨7,192,2,3439897,3766186,17511690778,17387191578,0⟩,⟨2,201,2,3766187,3970000,16959644851,16816967418,0⟩]
private def mask_Lo_9_3_19 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191232, 21976032, 8146528, 2982967008)
  | 5 => (129195, 14031099, 4524948, 1825354917)
  | 7 => (163415, 18051775, 6525435, 2361087925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_19 : checkProfileFor 2550 false 19 9 3 ivs_Lo_9_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_19) (mask := mask_Lo_9_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_19_5.symm | inr hi => subst hi; exact hst_Lo_9_3_19_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_20_2 : statsWU 197 66 31 = (190080, 21747936, 8096112, 2937804000) := by decide +kernel
private theorem hst_Lo_9_3_20_5 : statsWU 190 54 26 = (128412, 13881546, 4496904, 1796790294) := by decide +kernel
private theorem hst_Lo_9_3_20_7 : statsWU 190 62 28 = (162400, 17857910, 6483820, 2324059710) := by decide +kernel
private def ivs_Lo_9_3_20 : List AQInterval := [⟨5,184,2,2606111,2972296,29775739693,29669442546,0⟩,⟨5,187,2,2972297,3270849,10003741766,9900229971,0⟩,⟨5,190,2,3270850,3493061,0,0,0⟩,⟨7,193,2,3493062,3827917,19339688239,19213999627,0⟩,⟨2,202,2,3827918,3970000,19259642019,19115612007,0⟩]
private def mask_Lo_9_3_20 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190080, 21747936, 8096112, 2937804000)
  | 5 => (128412, 13881546, 4496904, 1796790294)
  | 7 => (162400, 17857910, 6483820, 2324059710)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_20 : checkProfileFor 2550 false 20 9 3 ivs_Lo_9_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_20) (mask := mask_Lo_9_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_20_5.symm | inr hi => subst hi; exact hst_Lo_9_3_20_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_21_2 : statsWU 196 66 31 = (188928, 21520992, 8045696, 2893096032) := by decide +kernel
private theorem hst_Lo_9_3_21_5 : statsWU 189 54 26 = (127629, 13732776, 4468860, 1768523994) := by decide +kernel
private theorem hst_Lo_9_3_21_7 : statsWU 189 62 28 = (161385, 17665060, 6442205, 2287418210) := by decide +kernel
private def ivs_Lo_9_3_21 : List AQInterval := [⟨5,185,2,2737182,3093464,19335741766,19231303770,0⟩,⟨5,188,2,3093465,3374332,0,0,0⟩,⟨7,192,2,3374333,3688609,33043685711,32915633361,0⟩,⟨2,200,2,3688610,3970000,32759642019,32614272132,0⟩]
private def mask_Lo_9_3_21 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188928, 21520992, 8045696, 2893096032)
  | 5 => (127629, 13732776, 4468860, 1768523994)
  | 7 => (161385, 17665060, 6442205, 2287418210)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_21 : checkProfileFor 2550 false 21 9 3 ivs_Lo_9_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_21) (mask := mask_Lo_9_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_21_5.symm | inr hi => subst hi; exact hst_Lo_9_3_21_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_22_2 : statsWU 195 66 31 = (187776, 21295200, 7995280, 2848840800) := by decide +kernel
private theorem hst_Lo_9_3_22_5 : statsWU 188 54 26 = (126846, 13584789, 4440816, 1740554451) := by decide +kernel
private theorem hst_Lo_9_3_22_7 : statsWU 188 62 28 = (160370, 17473225, 6400590, 2251161395) := by decide +kernel
private def ivs_Lo_9_3_22 : List AQInterval := [⟨5,187,2,2868253,3265209,9939741766,9836236323,0⟩,⟨5,190,2,3265210,3487036,0,0,0⟩,⟨7,193,2,3487037,3821368,19015688239,18890031784,0⟩,⟨2,202,2,3821369,3970000,18935642019,18791644164,0⟩]
private def mask_Lo_9_3_22 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_9_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (187776, 21295200, 7995280, 2848840800)
  | 5 => (126846, 13584789, 4440816, 1740554451)
  | 7 => (160370, 17473225, 6400590, 2251161395)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_22 : checkProfileFor 2550 false 22 9 3 ivs_Lo_9_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_22) (mask := mask_Lo_9_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_251.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_22_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_9_3_22_5.symm | inr hi => subst hi; exact hst_Lo_9_3_22_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_23_2 : statsWU 194 66 31 = (186624, 21070560, 7944864, 2805036000) := by decide +kernel
private theorem hst_Lo_9_3_23_7 : statsWU 187 62 28 = (159355, 17282405, 6358975, 2215287235) := by decide +kernel
private def ivs_Lo_9_3_23 : List AQInterval := [⟨7,189,2,2999324,3287075,57679683195,57548186870,0⟩,⟨7,191,2,3287076,3618381,30711688239,30584870956,0⟩,⟨2,199,2,3618382,3967249,30043644851,29899668831,0⟩,⟨2,203,2,3967250,3970000,2795644851,2654373195,0⟩]
private def mask_Lo_9_3_23 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (186624, 21070560, 7944864, 2805036000)
  | 7 => (159355, 17282405, 6358975, 2215287235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_23 : checkProfileFor 2550 false 23 9 3 ivs_Lo_9_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_23) (mask := mask_Lo_9_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_23_2.symm | inr hi => subst hi; exact hst_Lo_9_3_23_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_24_2 : statsWU 193 66 31 = (185472, 20847072, 7894448, 2761679328) := by decide +kernel
private theorem hst_Lo_9_3_24_7 : statsWU 186 62 28 = (158340, 17092600, 6317360, 2179793700) := by decide +kernel
private def ivs_Lo_9_3_24 : List AQInterval := [⟨7,190,2,3130395,3463964,43863685711,43734559476,0⟩,⟨7,193,2,3463965,3814048,18531688239,18406079821,0⟩,⟨2,202,2,3814049,3970000,18451642019,18307692201,0⟩]
private def mask_Lo_9_3_24 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (185472, 20847072, 7894448, 2761679328)
  | 7 => (158340, 17092600, 6317360, 2179793700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_24 : checkProfileFor 2550 false 24 9 3 ivs_Lo_9_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_24) (mask := mask_Lo_9_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_24_2.symm | inr hi => subst hi; exact hst_Lo_9_3_24_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_25_2 : statsWU 192 66 31 = (184320, 20624736, 7844032, 2718768480) := by decide +kernel
private theorem hst_Lo_9_3_25_7 : statsWU 185 62 28 = (157325, 16903810, 6275745, 2144678760) := by decide +kernel
private def ivs_Lo_9_3_25 : List AQInterval := [⟨7,192,2,3261466,3675136,31683685711,31555768341,0⟩,⟨2,200,2,3675137,3970000,31599642019,31454387262,0⟩]
private def mask_Lo_9_3_25 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (184320, 20624736, 7844032, 2718768480)
  | 7 => (157325, 16903810, 6275745, 2144678760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_25 : checkProfileFor 2550 false 25 9 3 ivs_Lo_9_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_25) (mask := mask_Lo_9_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_25_2.symm | inr hi => subst hi; exact hst_Lo_9_3_25_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_26_2 : statsWU 191 66 31 = (183168, 20403552, 7793616, 2676301152) := by decide +kernel
private theorem hst_Lo_9_3_26_7 : statsWU 184 62 28 = (156310, 16716035, 6234130, 2109940385) := by decide +kernel
private def ivs_Lo_9_3_26 : List AQInterval := [⟨7,193,2,3392537,3727855,32775683195,32646658592,0⟩,⟨2,201,2,3727856,3970000,33243639199,33097101735,0⟩]
private def mask_Lo_9_3_26 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (183168, 20403552, 7793616, 2676301152)
  | 7 => (156310, 16716035, 6234130, 2109940385)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_26 : checkProfileFor 2550 false 26 9 3 ivs_Lo_9_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_26) (mask := mask_Lo_9_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_26_2.symm | inr hi => subst hi; exact hst_Lo_9_3_26_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_27_2 : statsWU 190 66 31 = (182016, 20183520, 7743200, 2634275040) := by decide +kernel
private theorem hst_Lo_9_3_27_7 : statsWU 183 62 28 = (155295, 16529275, 6192515, 2075576545) := by decide +kernel
private def ivs_Lo_9_3_27 : List AQInterval := [⟨7,195,2,3523608,3917435,20595683195,20467867457,0⟩,⟨2,203,2,3917436,3970000,19419639199,19274473767,0⟩]
private def mask_Lo_9_3_27 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_9_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (182016, 20183520, 7743200, 2634275040)
  | 7 => (155295, 16529275, 6192515, 2075576545)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_27 : checkProfileFor 2550 false 27 9 3 ivs_Lo_9_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_27) (mask := mask_Lo_9_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_179.symm | inr hi => subst hi; exact hyWU_207.symm)
    (by intro i hi; unfold mask_Lo_9_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_9_3_27_2.symm | inr hi => subst hi; exact hst_Lo_9_3_27_7.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_28_2 : statsWU 189 66 31 = (180864, 19964640, 7692784, 2592687840) := by decide +kernel
private def ivs_Lo_9_3_28 : List AQInterval := [⟨2,201,2,3654679,3970000,32087639199,31941216468,0⟩]
private def mask_Lo_9_3_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (180864, 19964640, 7692784, 2592687840)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_28 : checkProfileFor 2550 false 28 9 3 ivs_Lo_9_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_28) (mask := mask_Lo_9_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Lo_9_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_3_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_9_3_29_2 : statsWU 188 66 31 = (179712, 19746912, 7642368, 2551537248) := by decide +kernel
private def ivs_Lo_9_3_29 : List AQInterval := [⟨2,203,2,3785750,3970000,18263639199,18118588500,0⟩]
private def mask_Lo_9_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_9_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (179712, 19746912, 7642368, 2551537248)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_9_3_29 : checkProfileFor 2550 false 29 9 3 ivs_Lo_9_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_9_3) (ySt := yStLit) (pSt := pSt_Lo_9_3_29) (mask := mask_Lo_9_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_179.symm)
    (by intro i hi; unfold mask_Lo_9_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_9_3_29_2.symm)
    (by decide +kernel)

theorem groupLo_9_3_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 9 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Lo_9_3_6, hpr_Lo_9_3_6⟩
  | 7 => exact ⟨ivs_Lo_9_3_7, hpr_Lo_9_3_7⟩
  | 8 => exact ⟨ivs_Lo_9_3_8, hpr_Lo_9_3_8⟩
  | 9 => exact ⟨ivs_Lo_9_3_9, hpr_Lo_9_3_9⟩
  | 10 => exact ⟨ivs_Lo_9_3_10, hpr_Lo_9_3_10⟩
  | 11 => exact ⟨ivs_Lo_9_3_11, hpr_Lo_9_3_11⟩
  | 12 => exact ⟨ivs_Lo_9_3_12, hpr_Lo_9_3_12⟩
  | 13 => exact ⟨ivs_Lo_9_3_13, hpr_Lo_9_3_13⟩
  | 14 => exact ⟨ivs_Lo_9_3_14, hpr_Lo_9_3_14⟩
  | 15 => exact ⟨ivs_Lo_9_3_15, hpr_Lo_9_3_15⟩
  | 16 => exact ⟨ivs_Lo_9_3_16, hpr_Lo_9_3_16⟩
  | 17 => exact ⟨ivs_Lo_9_3_17, hpr_Lo_9_3_17⟩
  | 18 => exact ⟨ivs_Lo_9_3_18, hpr_Lo_9_3_18⟩
  | 19 => exact ⟨ivs_Lo_9_3_19, hpr_Lo_9_3_19⟩
  | 20 => exact ⟨ivs_Lo_9_3_20, hpr_Lo_9_3_20⟩
  | 21 => exact ⟨ivs_Lo_9_3_21, hpr_Lo_9_3_21⟩
  | 22 => exact ⟨ivs_Lo_9_3_22, hpr_Lo_9_3_22⟩
  | 23 => exact ⟨ivs_Lo_9_3_23, hpr_Lo_9_3_23⟩
  | 24 => exact ⟨ivs_Lo_9_3_24, hpr_Lo_9_3_24⟩
  | 25 => exact ⟨ivs_Lo_9_3_25, hpr_Lo_9_3_25⟩
  | 26 => exact ⟨ivs_Lo_9_3_26, hpr_Lo_9_3_26⟩
  | 27 => exact ⟨ivs_Lo_9_3_27, hpr_Lo_9_3_27⟩
  | 28 => exact ⟨ivs_Lo_9_3_28, hpr_Lo_9_3_28⟩
  | 29 => exact ⟨ivs_Lo_9_3_29, hpr_Lo_9_3_29⟩
  | _ + 30 => omega

private def pTbl_Up_7_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB169, yT169)
  | 1 => (yB178, yT178)
  | 3 => (yB203, yT203)
  | 4 => (yB239, yT239)
  | 8 => (yB268, yT268)
  | 12 => (yB192, yT192)
  | 14 => (yB268, yT268)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_7_1_6_0 : statsWU 224 68 32 = (233211, 29959270, 10267708, 4581454108) := by decide +kernel
private theorem hst_Up_7_1_6_3 : statsWU 210 62 32 = (184320, 22123264, 7414208, 3168696064) := by decide +kernel
private theorem hst_Up_7_1_6_4 : statsWU 204 56 28 = (148857, 17208542, 5415634, 2388397950) := by decide +kernel
private theorem hst_Up_7_1_6_8 : statsWU 189 51 24 = (115150, 12308800, 3808350, 1582124250) := by decide +kernel
private def ivs_Up_7_1_6 : List AQInterval := [⟨4,175,4,772019,1015141,0,0,0⟩,⟨3,181,4,1015142,1155649,1811371549,1561396926,0⟩,⟨3,184,4,1155650,1259036,0,0,0⟩,⟨8,164,3,1259037,1495360,8338200359,8217035959,0⟩,⟨0,202,4,1495361,1680737,5673734592,5368365765,0⟩,⟨0,206,4,1680738,1848164,0,0,0⟩,⟨4,184,3,1848165,2089851,3763117331,3610201665,0⟩,⟨3,193,3,2089852,2361937,11527030501,11337588453,0⟩,⟨0,168,0,2361938,4770000,0,0,0⟩]
private def mask_Up_7_1_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233211, 29959270, 10267708, 4581454108)
  | 3 => (184320, 22123264, 7414208, 3168696064)
  | 4 => (148857, 17208542, 5415634, 2388397950)
  | 8 => (115150, 12308800, 3808350, 1582124250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_6 : checkProfileFor 3301 true 6 7 1 ivs_Up_7_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_6) (mask := mask_Up_7_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_6_4.symm | inr hi => subst hi; exact hst_Up_7_1_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_7_0 : statsWU 223 68 32 = (231990, 29685766, 10212642, 4520189212) := by decide +kernel
private theorem hst_Up_7_1_7_3 : statsWU 209 62 32 = (183296, 21908224, 7372048, 3123537664) := by decide +kernel
private theorem hst_Up_7_1_7_4 : statsWU 203 56 28 = (148016, 17036978, 5384372, 2353398894) := by decide +kernel
private theorem hst_Up_7_1_7_8 : statsWU 188 51 24 = (114450, 12176500, 3784700, 1557119550) := by decide +kernel
private def ivs_Up_7_1_7 : List AQInterval := [⟨3,183,4,903090,1210801,2219361766,1965395308,0⟩,⟨3,185,4,1210802,1277537,0,0,0⟩,⟨8,164,3,1277538,1485481,8338200359,8217035959,0⟩,⟨0,201,4,1485482,1630523,5091740309,4788795167,0⟩,⟨0,205,4,1630524,1801464,0,0,0⟩,⟨0,209,4,1801465,1941448,0,0,0⟩,⟨4,186,3,1941449,2171562,4501111095,4345524413,0⟩,⟨3,194,3,2171563,2448692,4201037905,4016474193,0⟩,⟨0,209,3,2448693,2781422,25808423801,25572842016,0⟩,⟨0,169,0,2781423,4770000,0,0,0⟩]
private def mask_Up_7_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231990, 29685766, 10212642, 4520189212)
  | 3 => (183296, 21908224, 7372048, 3123537664)
  | 4 => (148016, 17036978, 5384372, 2353398894)
  | 8 => (114450, 12176500, 3784700, 1557119550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_7 : checkProfileFor 3301 true 7 7 1 ivs_Up_7_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_7) (mask := mask_Up_7_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_7_4.symm | inr hi => subst hi; exact hst_Up_7_1_7_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_8_0 : statsWU 222 68 32 = (230769, 29413483, 10157576, 4459470103) := by decide +kernel
private theorem hst_Up_7_1_8_3 : statsWU 208 62 32 = (182272, 21694208, 7329888, 3078808320) := by decide +kernel
private theorem hst_Up_7_1_8_4 : statsWU 202 56 28 = (147175, 16866255, 5353110, 2318742125) := by decide +kernel
private theorem hst_Up_7_1_8_8 : statsWU 187 51 24 = (113750, 12044900, 3761050, 1532378750) := by decide +kernel
private def ivs_Up_7_1_8 : List AQInterval := [⟨3,186,4,1034161,1265714,2753347250,2493476608,0⟩,⟨8,164,3,1265715,1475779,8338200359,8217035959,0⟩,⟨0,201,4,1475780,1620740,5052740309,4749805489,0⟩,⟨0,204,4,1620741,1753287,0,0,0⟩,⟨0,207,4,1753288,1865349,0,0,0⟩,⟨4,185,3,1865350,2120468,4126114209,3971863035,0⟩,⟨3,193,3,2120469,2343161,11521030501,11331590041,0⟩,⟨3,197,3,2343162,2611293,0,0,0⟩,⟨0,211,3,2611294,2908374,17579428082,17347723796,0⟩,⟨0,169,0,2908375,4770000,0,0,0⟩]
private def mask_Up_7_1_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230769, 29413483, 10157576, 4459470103)
  | 3 => (182272, 21694208, 7329888, 3078808320)
  | 4 => (147175, 16866255, 5353110, 2318742125)
  | 8 => (113750, 12044900, 3761050, 1532378750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_8 : checkProfileFor 3301 true 8 7 1 ivs_Up_7_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_8) (mask := mask_Up_7_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_8_4.symm | inr hi => subst hi; exact hst_Up_7_1_8_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_9_0 : statsWU 221 68 32 = (229548, 29142421, 10102510, 4399294339) := by decide +kernel
private theorem hst_Up_7_1_9_3 : statsWU 207 62 32 = (181248, 21481216, 7287728, 3034505984) := by decide +kernel
private theorem hst_Up_7_1_9_4 : statsWU 201 56 28 = (146334, 16696373, 5321848, 2284425961) := by decide +kernel
private theorem hst_Up_7_1_9_8 : statsWU 186 51 24 = (113050, 11914000, 3737400, 1507900450) := by decide +kernel
private def ivs_Up_7_1_9 : List AQInterval := [⟨3,189,4,1165232,1295732,0,0,0⟩,⟨8,164,3,1295733,1466254,8338200359,8217035959,0⟩,⟨0,201,4,1466255,1609466,4998740309,4695819781,0⟩,⟨0,204,4,1609467,1725182,6555723217,6245605079,0⟩,⟨0,207,4,1725183,1855312,0,0,0⟩,⟨4,184,3,1855313,2064808,3763117331,3610201665,0⟩,⟨4,188,3,2064809,2276965,0,0,0⟩,⟨3,196,3,2276966,2525017,5377030501,5189216153,0⟩,⟨3,200,3,2525018,2744144,0,0,0⟩,⟨0,214,3,2744145,3087127,10253428082,10023662744,0⟩,⟨0,169,0,3087128,4770000,0,0,0⟩]
private def mask_Up_7_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229548, 29142421, 10102510, 4399294339)
  | 3 => (181248, 21481216, 7287728, 3034505984)
  | 4 => (146334, 16696373, 5321848, 2284425961)
  | 8 => (113050, 11914000, 3737400, 1507900450)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_9 : checkProfileFor 3301 true 9 7 1 ivs_Up_7_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_9) (mask := mask_Up_7_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_9_4.symm | inr hi => subst hi; exact hst_Up_7_1_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_10_0 : statsWU 220 68 32 = (228327, 28872580, 10047444, 4339659478) := by decide +kernel
private theorem hst_Up_7_1_10_3 : statsWU 206 62 32 = (180224, 21269248, 7245568, 2990628608) := by decide +kernel
private theorem hst_Up_7_1_10_4 : statsWU 200 56 28 = (145493, 16527332, 5290586, 2250448720) := by decide +kernel
private theorem hst_Up_7_1_10_8 : statsWU 185 51 24 = (112350, 11783800, 3713750, 1483683250) := by decide +kernel
private def ivs_Up_7_1_10 : List AQInterval := [⟨8,167,3,1296303,1602877,9100192488,8975701625,0⟩,⟨0,204,4,1602878,1714101,6416223217,6106142000,0⟩,⟨4,182,3,1714102,1917444,9170614209,9015027924,0⟩,⟨4,185,3,1917445,2103067,4126114209,3971863035,0⟩,⟨3,193,3,2103068,2323767,11495530501,11306096790,0⟩,⟨3,197,3,2323768,2558080,5971026818,5781593107,0⟩,⟨0,210,3,2558081,2825578,16694432377,16464667436,0⟩,⟨0,215,3,2825579,3123599,11151923801,10920221103,0⟩,⟨0,168,0,3123600,4770000,0,0,0⟩]
private def mask_Up_7_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_7_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228327, 28872580, 10047444, 4339659478)
  | 3 => (180224, 21269248, 7245568, 2990628608)
  | 4 => (145493, 16527332, 5290586, 2250448720)
  | 8 => (112350, 11783800, 3713750, 1483683250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_10 : checkProfileFor 3301 true 10 7 1 ivs_Up_7_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_10) (mask := mask_Up_7_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_239.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_10_4.symm | inr hi => subst hi; exact hst_Up_7_1_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_11_0 : statsWU 219 68 32 = (227106, 28603960, 9992378, 4280563078) := by decide +kernel
private theorem hst_Up_7_1_11_3 : statsWU 205 62 32 = (179200, 21058304, 7203408, 2947174144) := by decide +kernel
private theorem hst_Up_7_1_11_4 : statsWU 199 56 28 = (144652, 16359132, 5259324, 2216808720) := by decide +kernel
private def ivs_Up_7_1_11 : List AQInterval := [⟨0,205,4,1427374,1593615,17433695188,17109570493,0⟩,⟨0,204,4,1593616,1702936,6249723217,5939686067,0⟩,⟨4,182,3,1702937,1907755,9166114209,9010529115,0⟩,⟨4,185,3,1907756,2094452,4124614209,3970363432,0⟩,⟨4,189,3,2094453,2303598,0,0,0⟩,⟨3,196,3,2303599,2506489,5351530501,5163722902,0⟩,⟨3,200,3,2506490,2726538,0,0,0⟩,⟨0,213,3,2726539,3019806,9368432377,9140606384,0⟩,⟨0,218,3,3019807,3302214,3825923801,3596160051,0⟩,⟨0,168,0,3302215,4770000,0,0,0⟩]
private def mask_Up_7_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227106, 28603960, 9992378, 4280563078)
  | 3 => (179200, 21058304, 7203408, 2947174144)
  | 4 => (144652, 16359132, 5259324, 2216808720)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_11 : checkProfileFor 3301 true 11 7 1 ivs_Up_7_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_11) (mask := mask_Up_7_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Up_7_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_11_3.symm | inr hi => subst hi; exact hst_Up_7_1_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_12_0 : statsWU 218 68 32 = (225885, 28336561, 9937312, 4222002697) := by decide +kernel
private theorem hst_Up_7_1_12_3 : statsWU 204 62 32 = (178176, 20848384, 7161248, 2904140544) := by decide +kernel
private theorem hst_Up_7_1_12_4 : statsWU 198 56 28 = (143811, 16191773, 5228062, 2183504279) := by decide +kernel
private def ivs_Up_7_1_12 : List AQInterval := [⟨0,208,4,1558445,1783840,7833700742,7514321785,0⟩,⟨4,183,3,1783841,1944540,9515611095,9358697242,0⟩,⟨4,186,3,1944541,2129550,4486111095,4330528383,0⟩,⟨3,193,3,2129551,2302825,11434030501,11244613067,0⟩,⟨3,196,3,2302826,2497058,5326030501,5138229651,0⟩,⟨3,200,3,2497059,2716929,0,0,0⟩,⟨0,213,3,2716930,3010265,9363932377,9136107575,0⟩,⟨0,218,3,3010266,3293927,3816923801,3587162433,0⟩,⟨0,223,3,3293928,3537637,0,0,0⟩,⟨0,168,0,3537638,4770000,0,0,0⟩]
private def mask_Up_7_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_7_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225885, 28336561, 9937312, 4222002697)
  | 3 => (178176, 20848384, 7161248, 2904140544)
  | 4 => (143811, 16191773, 5228062, 2183504279)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_12 : checkProfileFor 3301 true 12 7 1 ivs_Up_7_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_12) (mask := mask_Up_7_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Up_7_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_12_3.symm | inr hi => subst hi; exact hst_Up_7_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_13_0 : statsWU 217 68 32 = (224664, 28070383, 9882246, 4163975893) := by decide +kernel
private theorem hst_Up_7_1_13_1 : statsWU 187 66 32 = (179025, 19581485, 7622175, 2517378325) := by decide +kernel
private theorem hst_Up_7_1_13_3 : statsWU 203 62 32 = (177152, 20639488, 7119088, 2861525760) := by decide +kernel
private theorem hst_Up_7_1_13_4 : statsWU 197 56 28 = (142970, 16025255, 5196800, 2150533715) := by decide +kernel
private def ivs_Up_7_1_13 : List AQInterval := [⟨0,211,4,1689516,1882725,0,0,0⟩,⟨4,185,3,1882726,2076956,4111114209,3956867005,0⟩,⟨4,188,3,2076957,2242216,0,0,0⟩,⟨3,195,3,2242217,2441450,4726034197,4539859459,0⟩,⟨3,199,3,2441451,2662182,0,0,0⟩,⟨0,212,3,2662183,2896668,18390923801,18157305181,0⟩,⟨0,216,3,2896669,3194740,2037932377,1812046523,0⟩,⟨0,221,3,3194741,3441705,0,0,0⟩,⟨1,184,2,3441706,4050035,28705196927,28577279557,0⟩,⟨0,170,0,4050036,4770000,0,0,0⟩]
private def mask_Up_7_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224664, 28070383, 9882246, 4163975893)
  | 1 => (179025, 19581485, 7622175, 2517378325)
  | 3 => (177152, 20639488, 7119088, 2861525760)
  | 4 => (142970, 16025255, 5196800, 2150533715)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_13 : checkProfileFor 3301 true 13 7 1 ivs_Up_7_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_13) (mask := mask_Up_7_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Up_7_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_13_3.symm | inr hi => subst hi; exact hst_Up_7_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_14_0 : statsWU 216 68 32 = (223443, 27805426, 9827180, 4106480224) := by decide +kernel
private theorem hst_Up_7_1_14_1 : statsWU 186 66 32 = (177870, 19365500, 7571564, 2476989130) := by decide +kernel
private theorem hst_Up_7_1_14_3 : statsWU 202 62 32 = (176128, 20431616, 7076928, 2819327744) := by decide +kernel
private theorem hst_Up_7_1_14_4 : statsWU 196 56 28 = (142129, 15859578, 5165538, 2117895346) := by decide +kernel
private def ivs_Up_7_1_14 : List AQInterval := [⟨4,186,3,1820587,2111014,4444111095,4288539499,0⟩,⟨4,189,3,2111015,2275972,0,0,0⟩,⟨3,196,3,2275973,2477890,5240530501,5052752280,0⟩,⟨3,199,3,2477891,2652747,0,0,0⟩,⟨0,212,3,2652748,2886639,18341423801,18107818282,0⟩,⟨0,216,3,2886640,3185402,2028932377,1803048905,0⟩,⟨0,221,3,3185403,3432995,0,0,0⟩,⟨0,226,3,3432996,3635605,0,0,0⟩,⟨1,186,2,3635606,4235782,23507696927,23381155162,0⟩,⟨0,170,0,4235783,4770000,0,0,0⟩]
private def mask_Up_7_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223443, 27805426, 9827180, 4106480224)
  | 1 => (177870, 19365500, 7571564, 2476989130)
  | 3 => (176128, 20431616, 7076928, 2819327744)
  | 4 => (142129, 15859578, 5165538, 2117895346)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_14 : checkProfileFor 3301 true 14 7 1 ivs_Up_7_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_14) (mask := mask_Up_7_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Up_7_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_14_3.symm | inr hi => subst hi; exact hst_Up_7_1_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_15_0 : statsWU 215 68 32 = (222222, 27541690, 9772114, 4049513248) := by decide +kernel
private theorem hst_Up_7_1_15_1 : statsWU 185 66 32 = (176715, 19150670, 7520953, 2437030750) := by decide +kernel
private theorem hst_Up_7_1_15_3 : statsWU 201 62 32 = (175104, 20224768, 7034768, 2777544448) := by decide +kernel
private theorem hst_Up_7_1_15_4 : statsWU 195 56 28 = (141288, 15694742, 5134276, 2085587490) := by decide +kernel
private def ivs_Up_7_1_15 : List AQInterval := [⟨4,188,3,1951658,2175915,5086104895,4927901983,0⟩,⟨3,194,3,2175916,2368253,4108037905,3923498807,0⟩,⟨3,198,3,2368254,2594568,0,0,0⟩,⟨0,211,3,2594569,2824789,17436928082,17205261511,0⟩,⟨0,215,3,2824790,3078984,11015423801,10783757230,0⟩,⟨0,219,3,3078985,3331887,0,0,0⟩,⟨0,224,3,3331888,3552500,0,0,0⟩,⟨1,185,2,3552501,4034832,29792694272,29663435042,0⟩,⟨0,168,0,4034833,4770000,0,0,0⟩]
private def mask_Up_7_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222222, 27541690, 9772114, 4049513248)
  | 1 => (176715, 19150670, 7520953, 2437030750)
  | 3 => (175104, 20224768, 7034768, 2777544448)
  | 4 => (141288, 15694742, 5134276, 2085587490)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_15 : checkProfileFor 3301 true 15 7 1 ivs_Up_7_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_15) (mask := mask_Up_7_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Up_7_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_15_3.symm | inr hi => subst hi; exact hst_Up_7_1_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_16_0 : statsWU 214 68 32 = (221001, 27279175, 9717048, 3993072523) := by decide +kernel
private theorem hst_Up_7_1_16_1 : statsWU 184 66 32 = (175560, 18936995, 7470342, 2397500875) := by decide +kernel
private theorem hst_Up_7_1_16_3 : statsWU 200 62 32 = (174080, 20018944, 6992608, 2736173824) := by decide +kernel
private theorem hst_Up_7_1_16_4 : statsWU 194 56 28 = (140447, 15530747, 5103014, 2053608465) := by decide +kernel
private def ivs_Up_7_1_16 : List AQInterval := [⟨4,191,3,2082729,2330368,40104895,0,0⟩,⟨3,197,3,2330369,2533573,0,0,0⟩,⟨3,200,3,2533574,2675713,0,0,0⟩,⟨0,212,3,2675714,2864837,18195923801,17962356791,0⟩,⟨0,216,3,2864838,3112289,11796919535,11563352525,0⟩,⟨0,220,3,3112290,3370186,0,0,0⟩,⟨0,225,3,3370187,3581732,0,0,0⟩,⟨1,185,2,3581733,4007189,29725194272,29595952907,0⟩,⟨1,190,2,4007190,4607546,13112696927,12988906372,0⟩,⟨0,169,0,4607547,4770000,0,0,0⟩]
private def mask_Up_7_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_7_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221001, 27279175, 9717048, 3993072523)
  | 1 => (175560, 18936995, 7470342, 2397500875)
  | 3 => (174080, 20018944, 6992608, 2736173824)
  | 4 => (140447, 15530747, 5103014, 2053608465)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_16 : checkProfileFor 3301 true 16 7 1 ivs_Up_7_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_16) (mask := mask_Up_7_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_203.symm | inr hi => subst hi; exact hyWU_239.symm)
    (by intro i hi; unfold mask_Up_7_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_16_3.symm | inr hi => subst hi; exact hst_Up_7_1_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_17_0 : statsWU 213 68 32 = (219780, 27017881, 9661982, 3937155607) := by decide +kernel
private theorem hst_Up_7_1_17_1 : statsWU 183 66 32 = (174405, 18724475, 7419731, 2358397195) := by decide +kernel
private theorem hst_Up_7_1_17_3 : statsWU 199 62 32 = (173056, 19814144, 6950448, 2695213824) := by decide +kernel
private def ivs_Up_7_1_17 : List AQInterval := [⟨3,197,3,2213800,2489123,5492526818,5303219750,0⟩,⟨3,200,3,2489124,2664272,0,0,0⟩,⟨0,212,3,2664273,2853482,18095423801,17861883390,0⟩,⟨0,215,3,2853483,3059371,10869923801,10638295739,0⟩,⟨0,219,3,3059372,3313426,0,0,0⟩,⟨0,224,3,3313427,3532460,0,0,0⟩,⟨1,185,2,3532461,3994961,29642694272,29513474742,0⟩,⟨1,190,2,3994962,4590556,13081196927,12957414709,0⟩,⟨0,169,0,4590557,4770000,0,0,0⟩]
private def mask_Up_7_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_7_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219780, 27017881, 9661982, 3937155607)
  | 1 => (174405, 18724475, 7419731, 2358397195)
  | 3 => (173056, 19814144, 6950448, 2695213824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_17 : checkProfileFor 3301 true 17 7 1 ivs_Up_7_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_17) (mask := mask_Up_7_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Up_7_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_17_1.symm | inr hi => subst hi; exact hst_Up_7_1_17_3.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_18_0 : statsWU 212 68 32 = (218559, 26757808, 9606916, 3881760058) := by decide +kernel
private theorem hst_Up_7_1_18_1 : statsWU 182 66 32 = (173250, 18513110, 7369120, 2319717400) := by decide +kernel
private theorem hst_Up_7_1_18_3 : statsWU 198 62 32 = (172032, 19610368, 6908288, 2654662400) := by decide +kernel
private def ivs_Up_7_1_18 : List AQInterval := [⟨3,200,3,2344871,2651336,0,0,0⟩,⟨0,212,3,2651337,2842053,17973923801,17740415547,0⟩,⟨0,215,3,2842054,3049737,10769423801,10537822338,0⟩,⟨0,219,3,3049738,3303917,0,0,0⟩,⟨0,223,3,3303918,3481904,0,0,0⟩,⟨0,226,3,3481905,3594749,0,0,0⟩,⟨1,185,2,3594750,4073382,22184699595,22059567180,0⟩,⟨1,191,2,4073383,4643838,14200194272,14075061857,0⟩,⟨0,168,0,4643839,4770000,0,0,0⟩]
private def mask_Up_7_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_7_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218559, 26757808, 9606916, 3881760058)
  | 1 => (173250, 18513110, 7369120, 2319717400)
  | 3 => (172032, 19610368, 6908288, 2654662400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_18 : checkProfileFor 3301 true 18 7 1 ivs_Up_7_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_18) (mask := mask_Up_7_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Up_7_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_18_1.symm | inr hi => subst hi; exact hst_Up_7_1_18_3.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_19_0 : statsWU 211 68 32 = (217338, 26498956, 9551850, 3826883434) := by decide +kernel
private theorem hst_Up_7_1_19_1 : statsWU 181 66 32 = (172095, 18302900, 7318509, 2281459180) := by decide +kernel
private theorem hst_Up_7_1_19_3 : statsWU 197 62 32 = (171008, 19407616, 6866128, 2614517504) := by decide +kernel
private def ivs_Up_7_1_19 : List AQInterval := [⟨3,202,3,2475942,2713352,142019495,0,0⟩,⟨0,213,3,2713353,2937212,9081932377,8854182211,0⟩,⟨0,217,3,2937213,3186553,2639428082,2411677916,0⟩,⟨0,221,3,3186554,3386545,0,0,0⟩,⟨0,225,3,3386546,3548778,0,0,0⟩,⟨1,185,2,3548779,3969881,29426694272,29297531910,0⟩,⟨1,190,2,3969882,4571816,12985196927,12861440117,0⟩,⟨1,197,2,4571817,4770000,0,0,0⟩]
private def mask_Up_7_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Up_7_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217338, 26498956, 9551850, 3826883434)
  | 1 => (172095, 18302900, 7318509, 2281459180)
  | 3 => (171008, 19407616, 6866128, 2614517504)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_19 : checkProfileFor 3301 true 19 7 1 ivs_Up_7_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_19) (mask := mask_Up_7_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Up_7_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_19_1.symm | inr hi => subst hi; exact hst_Up_7_1_19_3.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_20_0 : statsWU 210 68 32 = (216117, 26241325, 9496784, 3772523293) := by decide +kernel
private theorem hst_Up_7_1_20_1 : statsWU 180 66 32 = (170940, 18093845, 7267898, 2243620225) := by decide +kernel
private theorem hst_Up_7_1_20_12 : statsWU 190 64 30 = (172515, 19050430, 7122095, 2482768610) := by decide +kernel
private def ivs_Up_7_1_20 : List AQInterval := [⟨12,200,3,2607013,2863558,1937522916,1747607644,0⟩,⟨0,216,3,2863559,3072751,11261419535,11027994254,0⟩,⟨0,219,3,3072752,3284219,0,0,0⟩,⟨0,223,3,3284220,3460361,0,0,0⟩,⟨0,226,3,3460362,3571165,0,0,0⟩,⟨1,185,2,3571166,3956300,29290194272,29161068037,0⟩,⟨1,190,2,3956301,4562679,12917696927,12793957982,0⟩,⟨1,197,2,4562680,4770000,0,0,0⟩]
private def mask_Up_7_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_7_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216117, 26241325, 9496784, 3772523293)
  | 1 => (170940, 18093845, 7267898, 2243620225)
  | 12 => (172515, 19050430, 7122095, 2482768610)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_20 : checkProfileFor 3301 true 20 7 1 ivs_Up_7_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_20) (mask := mask_Up_7_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_192.symm)
    (by intro i hi; unfold mask_Up_7_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_20_1.symm | inr hi => subst hi; exact hst_Up_7_1_20_12.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_21_0 : statsWU 209 68 32 = (214896, 25984915, 9441718, 3718677193) := by decide +kernel
private theorem hst_Up_7_1_21_1 : statsWU 179 66 32 = (169785, 17885945, 7217287, 2206198225) := by decide +kernel
private def ivs_Up_7_1_21 : List AQInterval := [⟨0,215,3,2738084,3017255,10334423801,10102937468,0⟩,⟨0,218,3,3017256,3212714,3177923801,2948331555,0⟩,⟨0,222,3,3212715,3407682,0,0,0⟩,⟨0,225,3,3407683,3523366,0,0,0⟩,⟨1,185,2,3523367,3942793,29132694272,29003609722,0⟩,⟨1,189,2,3942794,4485465,11722199595,11599836255,0⟩,⟨1,196,2,4485466,4770000,0,0,0⟩]
private def mask_Up_7_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_7_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214896, 25984915, 9441718, 3718677193)
  | 1 => (169785, 17885945, 7217287, 2206198225)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_21 : checkProfileFor 3301 true 21 7 1 ivs_Up_7_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_21) (mask := mask_Up_7_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_21_0.symm | inr hi => subst hi; exact hst_Up_7_1_21_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_22_0 : statsWU 208 68 32 = (213675, 25729726, 9386652, 3665342692) := by decide +kernel
private theorem hst_Up_7_1_22_1 : statsWU 178 66 32 = (168630, 17679200, 7166676, 2169190870) := by decide +kernel
private theorem hst_Up_7_1_22_14 : statsWU 158 51 24 = (93450, 8533000, 3075200, 923399050) := by decide +kernel
private def ivs_Up_7_1_22 : List AQInterval := [⟨0,218,3,2869155,3201985,3008423801,2778876416,0⟩,⟨0,222,3,3201986,3395790,0,0,0⟩,⟨0,225,3,3395791,3507661,0,0,0⟩,⟨14,170,2,3507662,3751394,781318906,709217751,0⟩,⟨1,187,2,3751395,4173371,23935194272,23807485327,0⟩,⟨1,192,2,4173372,4750522,7637696927,7515355422,0⟩,⟨1,199,2,4750523,4770000,0,0,0⟩]
private def mask_Up_7_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213675, 25729726, 9386652, 3665342692)
  | 1 => (168630, 17679200, 7166676, 2169190870)
  | 14 => (93450, 8533000, 3075200, 923399050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_22 : checkProfileFor 3301 true 22 7 1 ivs_Up_7_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_22) (mask := mask_Up_7_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_22_1.symm | inr hi => subst hi; exact hst_Up_7_1_22_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_23_0 : statsWU 207 68 32 = (212454, 25475758, 9331586, 3612517348) := by decide +kernel
private theorem hst_Up_7_1_23_1 : statsWU 177 66 32 = (167475, 17473610, 7116065, 2132595850) := by decide +kernel
private theorem hst_Up_7_1_23_14 : statsWU 157 51 24 = (92750, 8422400, 3051550, 905924250) := by decide +kernel
private def ivs_Up_7_1_23 : List AQInterval := [⟨0,220,3,3000226,3271919,4208415285,3975169448,0⟩,⟨0,223,3,3271920,3421692,0,0,0⟩,⟨0,226,3,3421693,3519651,0,0,0⟩,⟨14,170,2,3519652,3738356,749818906,677726088,0⟩,⟨1,187,2,3738357,4161933,23755194272,23627532967,0⟩,⟨1,192,2,4161934,4741682,7538696927,7416381624,0⟩,⟨1,199,2,4741683,4770000,0,0,0⟩]
private def mask_Up_7_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212454, 25475758, 9331586, 3612517348)
  | 1 => (167475, 17473610, 7116065, 2132595850)
  | 14 => (92750, 8422400, 3051550, 905924250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_23 : checkProfileFor 3301 true 23 7 1 ivs_Up_7_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_23) (mask := mask_Up_7_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_23_1.symm | inr hi => subst hi; exact hst_Up_7_1_23_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_24_0 : statsWU 206 68 32 = (211233, 25223011, 9276520, 3560198719) := by decide +kernel
private theorem hst_Up_7_1_24_1 : statsWU 176 66 32 = (166320, 17269175, 7065454, 2096410855) := by decide +kernel
private theorem hst_Up_7_1_24_14 : statsWU 156 51 24 = (92050, 8312500, 3027900, 888669950) := by decide +kernel
private def ivs_Up_7_1_24 : List AQInterval := [⟨0,223,3,3131297,3406330,0,0,0⟩,⟨0,225,3,3406331,3471439,0,0,0⟩,⟨14,170,2,3471440,3725464,707818906,635737204,0⟩,⟨1,187,2,3725465,4150519,23551194272,23423586959,0⟩,⟨1,192,2,4150520,4732955,7421696927,7299412590,0⟩,⟨1,199,2,4732956,4770000,0,0,0⟩]
private def mask_Up_7_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211233, 25223011, 9276520, 3560198719)
  | 1 => (166320, 17269175, 7065454, 2096410855)
  | 14 => (92050, 8312500, 3027900, 888669950)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_24 : checkProfileFor 3301 true 24 7 1 ivs_Up_7_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_24) (mask := mask_Up_7_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_24_1.symm | inr hi => subst hi; exact hst_Up_7_1_24_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_25_0 : statsWU 205 68 32 = (210012, 24971485, 9221454, 3508384363) := by decide +kernel
private theorem hst_Up_7_1_25_1 : statsWU 175 66 32 = (165165, 17065895, 7014843, 2060633575) := by decide +kernel
private theorem hst_Up_7_1_25_14 : statsWU 155 51 24 = (91350, 8203300, 3004250, 871634750) := by decide +kernel
private def ivs_Up_7_1_25 : List AQInterval := [⟨0,226,3,3262368,3466972,0,0,0⟩,⟨14,170,2,3466973,3712651,653818906,581751496,0⟩,⟨1,187,2,3712652,4139078,23321694272,23194147700,0⟩,⟨1,192,2,4139079,4724235,7285196927,7162948717,0⟩,⟨1,199,2,4724236,4770000,0,0,0⟩]
private def mask_Up_7_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210012, 24971485, 9221454, 3508384363)
  | 1 => (165165, 17065895, 7014843, 2060633575)
  | 14 => (91350, 8203300, 3004250, 871634750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_25 : checkProfileFor 3301 true 25 7 1 ivs_Up_7_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_25) (mask := mask_Up_7_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_25_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_25_1.symm | inr hi => subst hi; exact hst_Up_7_1_25_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_26_0 : statsWU 204 68 32 = (208791, 24721180, 9166388, 3457071838) := by decide +kernel
private theorem hst_Up_7_1_26_1 : statsWU 174 66 32 = (164010, 16863770, 6964232, 2025261700) := by decide +kernel
private theorem hst_Up_7_1_26_14 : statsWU 154 51 24 = (90650, 8094800, 2980600, 854817250) := by decide +kernel
private def ivs_Up_7_1_26 : List AQInterval := [⟨0,229,3,3393439,3456053,0,0,0⟩,⟨14,170,2,3456054,3697819,586318906,514269361,0⟩,⟨1,187,2,3697820,4126396,23065194272,22937715587,0⟩,⟨1,192,2,4126397,4715499,7127696927,7005490402,0⟩,⟨1,199,2,4715500,4770000,0,0,0⟩]
private def mask_Up_7_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 14)))
private def pSt_Up_7_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208791, 24721180, 9166388, 3457071838)
  | 1 => (164010, 16863770, 6964232, 2025261700)
  | 14 => (90650, 8094800, 2980600, 854817250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_26 : checkProfileFor 3301 true 26 7 1 ivs_Up_7_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_26) (mask := mask_Up_7_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_7_1_26_1.symm | inr hi => subst hi; exact hst_Up_7_1_26_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_27_1 : statsWU 173 66 32 = (162855, 16662800, 6913621, 1990292920) := by decide +kernel
private theorem hst_Up_7_1_27_14 : statsWU 153 51 24 = (89950, 7987000, 2956950, 838216050) := by decide +kernel
private def ivs_Up_7_1_27 : List AQInterval := [⟨14,171,2,3524510,3742641,962817178,889981970,0⟩,⟨1,187,2,3742642,4112867,22780194272,22652791017,0⟩,⟨1,191,2,4112868,4564319,12926694272,12801898910,0⟩,⟨1,197,2,4564320,4770000,0,0,0⟩]
private def mask_Up_7_1_27 (i : Nat) : Bool := (i == 1) || ((i == 14))
private def pSt_Up_7_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162855, 16662800, 6913621, 1990292920)
  | 14 => (89950, 7987000, 2956950, 838216050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_27 : checkProfileFor 3301 true 27 7 1 ivs_Up_7_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_27) (mask := mask_Up_7_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => subst hi; exact hyWU_268.symm)
    (by intro i hi; unfold mask_Up_7_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_7_1_27_1.symm | inr hi => subst hi; exact hst_Up_7_1_27_14.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_28_1 : statsWU 172 66 32 = (161700, 16462985, 6863010, 1955724925) := by decide +kernel
private def ivs_Up_7_1_28 : List AQInterval := [⟨1,186,2,3655581,4017620,21565196927,21439169277,0⟩,⟨1,190,2,4017621,4487621,11711696927,11588277170,0⟩,⟨1,196,2,4487622,4770000,0,0,0⟩]
private def mask_Up_7_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161700, 16462985, 6863010, 1955724925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_28 : checkProfileFor 3301 true 28 7 1 ivs_Up_7_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_28) (mask := mask_Up_7_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_29_1 : statsWU 171 66 32 = (160545, 16264325, 6812399, 1921555405) := by decide +kernel
private def ivs_Up_7_1_29 : List AQInterval := [⟨1,188,2,3786652,4251738,16367696927,16243044882,0⟩,⟨1,193,2,4251739,4752806,7472694272,7349342402,0⟩,⟨1,199,2,4752807,4770000,0,0,0⟩]
private def mask_Up_7_1_29 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160545, 16264325, 6812399, 1921555405)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_29 : checkProfileFor 3301 true 29 7 1 ivs_Up_7_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_29) (mask := mask_Up_7_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_30_1 : statsWU 170 66 32 = (159390, 16066820, 6761788, 1887782050) := by decide +kernel
private def ivs_Up_7_1_30 : List AQInterval := [⟨1,189,2,3917723,4313135,16921194272,16795341699,0⟩,⟨1,194,2,4313136,4770000,1316696927,1196028380,0⟩]
private def mask_Up_7_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159390, 16066820, 6761788, 1887782050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_30 : checkProfileFor 3301 true 30 7 1 ivs_Up_7_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_30) (mask := mask_Up_7_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_31_1 : statsWU 169 66 32 = (158235, 15870470, 6711177, 1854402550) := by decide +kernel
private def ivs_Up_7_1_31 : List AQInterval := [⟨1,191,2,4048794,4524436,11723694272,11599217304,0⟩,⟨1,196,2,4524437,4770000,0,0,0⟩]
private def mask_Up_7_1_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158235, 15870470, 6711177, 1854402550)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_31 : checkProfileFor 3301 true 31 7 1 ivs_Up_7_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_31) (mask := mask_Up_7_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_32_1 : statsWU 168 66 32 = (157080, 15675275, 6660566, 1821414595) := by decide +kernel
private def ivs_Up_7_1_32 : List AQInterval := [⟨1,192,2,4179865,4657801,5657696927,5535879462,0⟩,⟨1,198,2,4657802,4770000,0,0,0⟩]
private def mask_Up_7_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157080, 15675275, 6660566, 1821414595)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_32 : checkProfileFor 3301 true 32 7 1 ivs_Up_7_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_32) (mask := mask_Up_7_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_33_1 : statsWU 167 66 32 = (155925, 15481235, 6609955, 1788815875) := by decide +kernel
private def ivs_Up_7_1_33 : List AQInterval := [⟨1,194,2,4310936,4770000,460196927,339755067,0⟩]
private def mask_Up_7_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (155925, 15481235, 6609955, 1788815875)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_33 : checkProfileFor 3301 true 33 7 1 ivs_Up_7_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_33) (mask := mask_Up_7_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_7_1_34_1 : statsWU 166 66 32 = (154770, 15288350, 6559344, 1756604080) := by decide +kernel
private def ivs_Up_7_1_34 : List AQInterval := [⟨1,195,2,4442007,4770000,949194272,827568955,0⟩]
private def mask_Up_7_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_7_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (154770, 15288350, 6559344, 1756604080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_7_1_34 : checkProfileFor 3301 true 34 7 1 ivs_Up_7_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_7_1) (ySt := yStLit) (pSt := pSt_Up_7_1_34) (mask := mask_Up_7_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_178.symm)
    (by intro i hi; unfold mask_Up_7_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_7_1_34_1.symm)
    (by decide +kernel)

theorem groupUp_7_1_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 7 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_Up_7_1_6, hpr_Up_7_1_6⟩
  | 7 => exact ⟨ivs_Up_7_1_7, hpr_Up_7_1_7⟩
  | 8 => exact ⟨ivs_Up_7_1_8, hpr_Up_7_1_8⟩
  | 9 => exact ⟨ivs_Up_7_1_9, hpr_Up_7_1_9⟩
  | 10 => exact ⟨ivs_Up_7_1_10, hpr_Up_7_1_10⟩
  | 11 => exact ⟨ivs_Up_7_1_11, hpr_Up_7_1_11⟩
  | 12 => exact ⟨ivs_Up_7_1_12, hpr_Up_7_1_12⟩
  | 13 => exact ⟨ivs_Up_7_1_13, hpr_Up_7_1_13⟩
  | 14 => exact ⟨ivs_Up_7_1_14, hpr_Up_7_1_14⟩
  | 15 => exact ⟨ivs_Up_7_1_15, hpr_Up_7_1_15⟩
  | 16 => exact ⟨ivs_Up_7_1_16, hpr_Up_7_1_16⟩
  | 17 => exact ⟨ivs_Up_7_1_17, hpr_Up_7_1_17⟩
  | 18 => exact ⟨ivs_Up_7_1_18, hpr_Up_7_1_18⟩
  | 19 => exact ⟨ivs_Up_7_1_19, hpr_Up_7_1_19⟩
  | 20 => exact ⟨ivs_Up_7_1_20, hpr_Up_7_1_20⟩
  | 21 => exact ⟨ivs_Up_7_1_21, hpr_Up_7_1_21⟩
  | 22 => exact ⟨ivs_Up_7_1_22, hpr_Up_7_1_22⟩
  | 23 => exact ⟨ivs_Up_7_1_23, hpr_Up_7_1_23⟩
  | 24 => exact ⟨ivs_Up_7_1_24, hpr_Up_7_1_24⟩
  | 25 => exact ⟨ivs_Up_7_1_25, hpr_Up_7_1_25⟩
  | 26 => exact ⟨ivs_Up_7_1_26, hpr_Up_7_1_26⟩
  | 27 => exact ⟨ivs_Up_7_1_27, hpr_Up_7_1_27⟩
  | 28 => exact ⟨ivs_Up_7_1_28, hpr_Up_7_1_28⟩
  | 29 => exact ⟨ivs_Up_7_1_29, hpr_Up_7_1_29⟩
  | 30 => exact ⟨ivs_Up_7_1_30, hpr_Up_7_1_30⟩
  | 31 => exact ⟨ivs_Up_7_1_31, hpr_Up_7_1_31⟩
  | 32 => exact ⟨ivs_Up_7_1_32, hpr_Up_7_1_32⟩
  | 33 => exact ⟨ivs_Up_7_1_33, hpr_Up_7_1_33⟩
  | 34 => exact ⟨ivs_Up_7_1_34, hpr_Up_7_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
