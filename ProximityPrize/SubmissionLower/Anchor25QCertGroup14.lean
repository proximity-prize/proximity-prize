import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_7_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB170, yT170)
  | 5 => (yB241, yT241)
  | 7 => (yB194, yT194)
  | 9 => (yB270, yT270)
  | 11 => (yB270, yT270)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_7_3_4_2 : statsWU 213 68 31 = (218880, 26906736, 9602592, 3920998992) := by decide +kernel
private theorem hst_Lo_7_3_4_5 : statsWU 206 56 26 = (149823, 17470422, 5438601, 2447716662) := by decide +kernel
private theorem hst_Lo_7_3_4_9 : statsWU 191 51 22 = (114885, 12395275, 3774254, 1609574615) := by decide +kernel
private def ivs_Lo_7_3_4 : List AQInterval := [⟨5,169,4,514077,800066,10659462949,10445195697,0⟩,⟨5,172,4,800067,907430,0,0,0⟩,⟨9,158,3,907431,1116412,26875700359,26754075439,0⟩,⟨9,162,3,1116413,1354485,16351697728,16230072808,0⟩,⟨9,166,3,1354486,1571324,5855695104,5734070184,0⟩,⟨5,180,3,1571325,1772816,31331611095,31174106109,0⟩,⟨5,184,3,1772817,1994048,18911607990,18754103004,0⟩,⟨2,160,0,1994049,3970000,0,0,0⟩]
private def mask_Lo_7_3_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_7_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218880, 26906736, 9602592, 3920998992)
  | 5 => (149823, 17470422, 5438601, 2447716662)
  | 9 => (114885, 12395275, 3774254, 1609574615)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_4 : checkProfileFor 2550 false 4 7 3 ivs_Lo_7_3_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_4) (mask := mask_Lo_7_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_4_5.symm | inr hi => subst hi; exact hst_Lo_7_3_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_5_2 : statsWU 212 68 31 = (217664, 26647728, 9547856, 3865830288) := by decide +kernel
private theorem hst_Lo_7_3_5_5 : statsWU 205 56 26 = (148986, 17298000, 5407560, 2412197730) := by decide +kernel
private theorem hst_Lo_7_3_5_9 : statsWU 190 51 22 = (114195, 12263485, 3751093, 1584402725) := by decide +kernel
private def ivs_Lo_7_3_5 : List AQInterval := [⟨5,172,4,645148,905221,0,0,0⟩,⟨9,158,3,905222,1113876,26875700359,26754075439,0⟩,⟨9,162,3,1113877,1352279,16351697728,16230072808,0⟩,⟨9,166,3,1352280,1569095,5855695104,5734070184,0⟩,⟨5,180,3,1569096,1770190,31331611095,31174106109,0⟩,⟨5,184,3,1770191,1991411,18911607990,18754103004,0⟩,⟨5,187,3,1991412,2171885,0,0,0⟩,⟨2,160,0,2171886,3970000,0,0,0⟩]
private def mask_Lo_7_3_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_7_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217664, 26647728, 9547856, 3865830288)
  | 5 => (148986, 17298000, 5407560, 2412197730)
  | 9 => (114195, 12263485, 3751093, 1584402725)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_5 : checkProfileFor 2550 false 5 7 3 ivs_Lo_7_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_5) (mask := mask_Lo_7_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_5_5.symm | inr hi => subst hi; exact hst_Lo_7_3_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_6_2 : statsWU 211 68 31 = (216448, 26389936, 9493120, 3811178384) := by decide +kernel
private theorem hst_Lo_7_3_6_5 : statsWU 204 56 26 = (148149, 17126415, 5376519, 2377022805) := by decide +kernel
private theorem hst_Lo_7_3_6_7 : statsWU 204 64 28 = (185629, 21805506, 7639122, 3041437814) := by decide +kernel
private theorem hst_Lo_7_3_6_9 : statsWU 189 51 22 = (113505, 12132385, 3727932, 1559493725) := by decide +kernel
private def ivs_Lo_7_3_6 : List AQInterval := [⟨5,175,4,776219,959642,0,0,0⟩,⟨9,159,3,959643,1165367,27391697728,27268977088,0⟩,⟨9,163,3,1165368,1396330,16895695104,16772974464,0⟩,⟨9,167,3,1396331,1607049,6431692488,6308971848,0⟩,⟨5,181,3,1607050,1811654,32303607990,32144773848,0⟩,⟨5,184,3,1811655,2030284,2707617331,2555428969,0⟩,⟨5,188,3,2030285,2209466,0,0,0⟩,⟨7,191,3,2209467,2408913,16935534264,16748956174,0⟩,⟨2,160,0,2408914,3970000,0,0,0⟩]
private def mask_Lo_7_3_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_7_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216448, 26389936, 9493120, 3811178384)
  | 5 => (148149, 17126415, 5376519, 2377022805)
  | 7 => (185629, 21805506, 7639122, 3041437814)
  | 9 => (113505, 12132385, 3727932, 1559493725)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_6 : checkProfileFor 2550 false 6 7 3 ivs_Lo_7_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_6) (mask := mask_Lo_7_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_6_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_6_7.symm | inr hi => subst hi; exact hst_Lo_7_3_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_7_2 : statsWU 210 68 31 = (215232, 26133360, 9438384, 3757040848) := by decide +kernel
private theorem hst_Lo_7_3_7_5 : statsWU 203 56 26 = (147312, 16955667, 5345478, 2342190213) := by decide +kernel
private theorem hst_Lo_7_3_7_7 : statsWU 203 64 28 = (184556, 21586614, 7593824, 2996783846) := by decide +kernel
private theorem hst_Lo_7_3_7_9 : statsWU 188 51 22 = (112815, 12001975, 3704771, 1534846235) := by decide +kernel
private def ivs_Lo_7_3_7 : List AQInterval := [⟨9,160,3,907290,1212708,27919695104,27795880332,0⟩,⟨9,163,3,1212709,1394229,16891695104,16768974861,0⟩,⟨9,167,3,1394230,1604928,6427692488,6304972245,0⟩,⟨5,181,3,1604929,1809153,32299607990,32140774245,0⟩,⟨5,184,3,1809154,2027602,2707617331,2555428969,0⟩,⟨5,188,3,2027603,2206697,0,0,0⟩,⟨7,191,3,2206698,2405088,16911534264,16724958556,0⟩,⟨2,200,3,2405089,2656595,32307460915,32090237601,0⟩,⟨2,160,0,2656596,3970000,0,0,0⟩]
private def mask_Lo_7_3_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_7_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215232, 26133360, 9438384, 3757040848)
  | 5 => (147312, 16955667, 5345478, 2342190213)
  | 7 => (184556, 21586614, 7593824, 2996783846)
  | 9 => (112815, 12001975, 3704771, 1534846235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_7 : checkProfileFor 2550 false 7 7 3 ivs_Lo_7_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_7) (mask := mask_Lo_7_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_7_7.symm | inr hi => subst hi; exact hst_Lo_7_3_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_8_2 : statsWU 209 68 31 = (214016, 25878000, 9383648, 3703415248) := by decide +kernel
private theorem hst_Lo_7_3_8_5 : statsWU 202 56 26 = (146475, 16785756, 5314437, 2307698280) := by decide +kernel
private theorem hst_Lo_7_3_8_7 : statsWU 202 64 28 = (183483, 21368795, 7548526, 2952566589) := by decide +kernel
private theorem hst_Lo_7_3_8_9 : statsWU 187 51 22 = (112125, 11872255, 3681610, 1510458875) := by decide +kernel
private def ivs_Lo_7_3_8 : List AQInterval := [⟨9,163,3,1038361,1335464,29527687284,29400608378,0⟩,⟨9,166,3,1335465,1562660,5851695104,5730070581,0⟩,⟨5,180,3,1562661,1762576,31327611095,31170106506,0⟩,⟨5,183,3,1762577,1942806,17939611095,17783435265,0⟩,⟨5,187,3,1942807,2151469,5519607990,5363432160,0⟩,⟨5,190,3,2151470,2276689,0,0,0⟩,⟨7,192,3,2276690,2450094,18767530464,18579261948,0⟩,⟨2,200,3,2450095,2648424,32211460915,31994247129,0⟩,⟨2,204,3,2648425,2884449,15331456695,15114242909,0⟩,⟨2,160,0,2884450,3970000,0,0,0⟩]
private def mask_Lo_7_3_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_7_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214016, 25878000, 9383648, 3703415248)
  | 5 => (146475, 16785756, 5314437, 2307698280)
  | 7 => (183483, 21368795, 7548526, 2952566589)
  | 9 => (112125, 11872255, 3681610, 1510458875)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_8 : checkProfileFor 2550 false 8 7 3 ivs_Lo_7_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_8) (mask := mask_Lo_7_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_8_7.symm | inr hi => subst hi; exact hst_Lo_7_3_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_9_2 : statsWU 208 68 31 = (212800, 25623856, 9328912, 3650299152) := by decide +kernel
private theorem hst_Lo_7_3_9_5 : statsWU 201 56 26 = (145638, 16616682, 5283396, 2273545332) := by decide +kernel
private theorem hst_Lo_7_3_9_7 : statsWU 201 64 28 = (182410, 21152049, 7503228, 2908783897) := by decide +kernel
private def ivs_Lo_7_3_9 : List AQInterval := [⟨7,186,4,1169432,1290166,0,0,0⟩,⟨5,176,3,1290167,1512762,43771614209,43614110811,0⟩,⟨5,179,3,1512763,1712036,30391614209,30235438776,0⟩,⟨5,183,3,1712037,1940315,17935611095,17779435662,0⟩,⟨5,187,3,1940316,2148968,5515607990,5359432557,0⟩,⟨5,190,3,2148969,2274009,0,0,0⟩,⟨7,192,3,2274010,2446526,18671530464,18483271476,0⟩,⟨2,200,3,2446527,2644780,32079460915,31862260230,0⟩,⟨2,204,3,2644781,2881411,15199456695,14982256010,0⟩,⟨2,159,0,2881412,3970000,0,0,0⟩]
private def mask_Lo_7_3_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212800, 25623856, 9328912, 3650299152)
  | 5 => (145638, 16616682, 5283396, 2273545332)
  | 7 => (182410, 21152049, 7503228, 2908783897)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_9 : checkProfileFor 2550 false 9 7 3 ivs_Lo_7_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_9) (mask := mask_Lo_7_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_194.symm)
    (by intro i hi; unfold mask_Lo_7_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_9_5.symm | inr hi => subst hi; exact hst_Lo_7_3_9_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_10_2 : statsWU 207 68 31 = (211584, 25370928, 9274176, 3597690128) := by decide +kernel
private theorem hst_Lo_7_3_10_5 : statsWU 200 56 26 = (144801, 16448445, 5252355, 2239729695) := by decide +kernel
private theorem hst_Lo_7_3_10_7 : statsWU 200 64 28 = (181337, 20936376, 7457930, 2865433624) := by decide +kernel
private def ivs_Lo_7_3_10 : List AQInterval := [⟨5,178,3,1300503,1609621,45543607990,45383459778,0⟩,⟨5,181,3,1609622,1802051,32219607990,32060782185,0⟩,⟨5,184,3,1802052,2019815,2707617331,2555428969,0⟩,⟨5,188,3,2019816,2198660,0,0,0⟩,⟨7,191,3,2198661,2393973,16703534264,16516979200,0⟩,⟨7,194,3,2393974,2584042,0,0,0⟩,⟨2,202,3,2584043,2788063,10255465154,10042113384,0⟩,⟨2,206,3,2788064,3001542,0,0,0⟩,⟨2,193,2,3001543,3634357,161775639199,161616344934,0⟩,⟨2,162,0,3634358,3970000,0,0,0⟩]
private def mask_Lo_7_3_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211584, 25370928, 9274176, 3597690128)
  | 5 => (144801, 16448445, 5252355, 2239729695)
  | 7 => (181337, 20936376, 7457930, 2865433624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_10 : checkProfileFor 2550 false 10 7 3 ivs_Lo_7_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_10) (mask := mask_Lo_7_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_194.symm)
    (by intro i hi; unfold mask_Lo_7_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_10_5.symm | inr hi => subst hi; exact hst_Lo_7_3_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_11_2 : statsWU 206 68 31 = (210368, 25119216, 9219440, 3545585744) := by decide +kernel
private theorem hst_Lo_7_3_11_5 : statsWU 199 56 26 = (143964, 16281045, 5221314, 2206249695) := by decide +kernel
private theorem hst_Lo_7_3_11_7 : statsWU 199 64 28 = (180264, 20721776, 7412632, 2822513624) := by decide +kernel
private def ivs_Lo_7_3_11 : List AQInterval := [⟨5,180,3,1431574,1690001,47211601811,47048834987,0⟩,⟨5,182,3,1690002,1890796,16987614209,16832769123,0⟩,⟨5,186,3,1890797,2105416,4531611095,4376766009,0⟩,⟨5,189,3,2105417,2233709,0,0,0⟩,⟨7,192,3,2233710,2439534,18367530464,18179301648,0⟩,⟨7,195,3,2439535,2627320,1371530464,1184988501,0⟩,⟨2,203,3,2627321,2831963,12451460915,12236208309,0⟩,⟨2,207,3,2831964,3044484,0,0,0⟩,⟨2,211,3,3044485,3201123,0,0,0⟩,⟨2,195,2,3201124,3804436,147183639199,147025793190,0⟩,⟨2,162,0,3804437,3970000,0,0,0⟩]
private def mask_Lo_7_3_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210368, 25119216, 9219440, 3545585744)
  | 5 => (143964, 16281045, 5221314, 2206249695)
  | 7 => (180264, 20721776, 7412632, 2822513624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_11 : checkProfileFor 2550 false 11 7 3 ivs_Lo_7_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_11) (mask := mask_Lo_7_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_194.symm)
    (by intro i hi; unfold mask_Lo_7_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_11_5.symm | inr hi => subst hi; exact hst_Lo_7_3_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_12_2 : statsWU 205 68 31 = (209152, 24868720, 9164704, 3493983568) := by decide +kernel
private theorem hst_Lo_7_3_12_5 : statsWU 198 56 26 = (143127, 16114482, 5190273, 2173103658) := by decide +kernel
private theorem hst_Lo_7_3_12_7 : statsWU 198 64 28 = (179191, 20508249, 7367334, 2780021751) := by decide +kernel
private def ivs_Lo_7_3_12 : List AQInterval := [⟨5,182,3,1562645,1836548,32935604895,32775479312,0⟩,⟨5,185,3,1836549,2060746,3595614209,3442098279,0⟩,⟨5,189,3,2060747,2231124,0,0,0⟩,⟨7,192,3,2231125,2436062,18151530464,17963323086,0⟩,⟨7,195,3,2436063,2623850,1199530464,1013005572,0⟩,⟨2,203,3,2623851,2828916,12235460915,12020229747,0⟩,⟨2,207,3,2828917,3040897,0,0,0⟩,⟨2,210,3,3040898,3163798,0,0,0⟩,⟨2,213,3,3163799,3254508,0,0,0⟩,⟨2,195,2,3254509,3816890,126115644851,125962133685,0⟩,⟨2,161,0,3816891,3970000,0,0,0⟩]
private def mask_Lo_7_3_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209152, 24868720, 9164704, 3493983568)
  | 5 => (143127, 16114482, 5190273, 2173103658)
  | 7 => (179191, 20508249, 7367334, 2780021751)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_12 : checkProfileFor 2550 false 12 7 3 ivs_Lo_7_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_12) (mask := mask_Lo_7_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => subst hi; exact hyWU_194.symm)
    (by intro i hi; unfold mask_Lo_7_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_12_5.symm | inr hi => subst hi; exact hst_Lo_7_3_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_13_2 : statsWU 204 68 31 = (207936, 24619440, 9109968, 3442881168) := by decide +kernel
private theorem hst_Lo_7_3_13_5 : statsWU 197 56 26 = (142290, 15948756, 5159232, 2140289910) := by decide +kernel
private theorem hst_Lo_7_3_13_7 : statsWU 197 64 28 = (178118, 20295795, 7322036, 2737955859) := by decide +kernel
private theorem hst_Lo_7_3_13_11 : statsWU 167 51 22 = (98325, 9422755, 3218390, 1075213775) := by decide +kernel
private def ivs_Lo_7_3_13 : List AQInterval := [⟨5,184,3,1693716,1972322,18663607990,18506127618,0⟩,⟨5,187,3,1972323,2150732,0,0,0⟩,⟨5,190,3,2150733,2262032,0,0,0⟩,⟨7,192,3,2262033,2432578,17883530464,17695349685,0⟩,⟨7,195,3,2432579,2620391,983530464,797027010,0⟩,⟨2,203,3,2620392,2825883,11967460915,11752256346,0⟩,⟨2,207,3,2825884,3037172,0,0,0⟩,⟨2,210,3,3037173,3159672,0,0,0⟩,⟨2,213,3,3159673,3248654,0,0,0⟩,⟨11,168,2,3248655,3534769,123818906,51912281,0⟩,⟨2,198,2,3534770,3970000,114747642019,114594134823,0⟩]
private def mask_Lo_7_3_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207936, 24619440, 9109968, 3442881168)
  | 5 => (142290, 15948756, 5159232, 2140289910)
  | 7 => (178118, 20295795, 7322036, 2737955859)
  | 11 => (98325, 9422755, 3218390, 1075213775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_13 : checkProfileFor 2550 false 13 7 3 ivs_Lo_7_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_13) (mask := mask_Lo_7_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_13_7.symm | inr hi => subst hi; exact hst_Lo_7_3_13_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_14_2 : statsWU 203 68 31 = (206720, 24371376, 9055232, 3392276112) := by decide +kernel
private theorem hst_Lo_7_3_14_5 : statsWU 196 56 26 = (141453, 15783867, 5128191, 2107806777) := by decide +kernel
private theorem hst_Lo_7_3_14_7 : statsWU 196 64 28 = (177045, 20084414, 7276738, 2696313802) := by decide +kernel
private theorem hst_Lo_7_3_14_11 : statsWU 166 51 22 = (97635, 9307525, 3195229, 1055970365) := by decide +kernel
private def ivs_Lo_7_3_14 : List AQInterval := [⟨5,186,3,1824787,2098505,4395611095,4240779507,0⟩,⟨5,189,3,2098506,2225943,0,0,0⟩,⟨7,191,3,2225944,2378446,15915534264,15729057409,0⟩,⟨7,194,3,2378447,2567325,0,0,0⟩,⟨2,202,3,2567326,2774522,9467465154,9254191593,0⟩,⟨2,206,3,2774523,2986698,0,0,0⟩,⟨2,210,3,2986699,3155382,0,0,0⟩,⟨2,213,3,3155383,3242452,0,0,0⟩,⟨11,168,2,3242453,3530759,123818906,51912281,0⟩,⟨2,198,2,3530760,3970000,114687642019,114534140778,0⟩]
private def mask_Lo_7_3_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206720, 24371376, 9055232, 3392276112)
  | 5 => (141453, 15783867, 5128191, 2107806777)
  | 7 => (177045, 20084414, 7276738, 2696313802)
  | 11 => (97635, 9307525, 3195229, 1055970365)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_14 : checkProfileFor 2550 false 14 7 3 ivs_Lo_7_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_14) (mask := mask_Lo_7_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_14_7.symm | inr hi => subst hi; exact hst_Lo_7_3_14_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_15_2 : statsWU 202 68 31 = (205504, 24124528, 9000496, 3342165968) := by decide +kernel
private theorem hst_Lo_7_3_15_5 : statsWU 195 56 26 = (140616, 15619815, 5097150, 2075652585) := by decide +kernel
private theorem hst_Lo_7_3_15_7 : statsWU 195 64 28 = (175972, 19874106, 7231440, 2655093434) := by decide +kernel
private theorem hst_Lo_7_3_15_11 : statsWU 165 51 22 = (96945, 9192985, 3172068, 1036956725) := by decide +kernel
private def ivs_Lo_7_3_15 : List AQInterval := [⟨5,188,3,1955858,2169441,5979604895,5822154695,0⟩,⟨5,190,3,2169442,2255563,0,0,0⟩,⟨7,192,3,2255564,2424830,17175530464,16987419954,0⟩,⟨7,195,3,2424831,2613406,391530464,205085766,0⟩,⟨2,203,3,2613407,2818867,11259460915,11044326615,0⟩,⟨2,207,3,2818868,3027862,0,0,0⟩,⟨2,210,3,3027863,3150893,0,0,0⟩,⟨11,167,2,3150894,3403980,9767817178,9694267370,0⟩,⟨11,170,2,3403981,3636324,2887815458,2814265650,0⟩,⟨2,199,2,3636325,3970000,96891644851,96741034167,0⟩]
private def mask_Lo_7_3_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205504, 24124528, 9000496, 3342165968)
  | 5 => (140616, 15619815, 5097150, 2075652585)
  | 7 => (175972, 19874106, 7231440, 2655093434)
  | 11 => (96945, 9192985, 3172068, 1036956725)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_15 : checkProfileFor 2550 false 15 7 3 ivs_Lo_7_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_15) (mask := mask_Lo_7_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_241.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_15_7.symm | inr hi => subst hi; exact hst_Lo_7_3_15_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_16_2 : statsWU 201 68 31 = (204288, 23878896, 8945760, 3292548304) := by decide +kernel
private theorem hst_Lo_7_3_16_7 : statsWU 194 64 28 = (174899, 19664871, 7186142, 2614292609) := by decide +kernel
private theorem hst_Lo_7_3_16_11 : statsWU 164 51 22 = (96255, 9079135, 3148907, 1018171475) := by decide +kernel
private def ivs_Lo_7_3_16 : List AQInterval := [⟨7,192,3,2086929,2342500,37639519170,37444893890,0⟩,⟨7,193,3,2342501,2503597,0,0,0⟩,⟨2,201,3,2503598,2666205,31715456695,31496616797,0⟩,⟨2,204,3,2666206,2859254,12859456695,12642488255,0⟩,⟨2,207,3,2859255,3022801,0,0,0⟩,⟨2,210,3,3022802,3146164,0,0,0⟩,⟨11,167,2,3146165,3400037,9755817178,9682268561,0⟩,⟨11,170,2,3400038,3632731,2875815458,2802266841,0⟩,⟨7,194,2,3632732,3970000,63547690778,63418622505,0⟩]
private def mask_Lo_7_3_16 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204288, 23878896, 8945760, 3292548304)
  | 7 => (174899, 19664871, 7186142, 2614292609)
  | 11 => (96255, 9079135, 3148907, 1018171475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_16 : checkProfileFor 2550 false 16 7 3 ivs_Lo_7_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_16) (mask := mask_Lo_7_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_16_7.symm | inr hi => subst hi; exact hst_Lo_7_3_16_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_17_2 : statsWU 200 68 31 = (203072, 23634480, 8891024, 3243420688) := by decide +kernel
private theorem hst_Lo_7_3_17_7 : statsWU 193 64 28 = (173826, 19456709, 7140844, 2573909181) := by decide +kernel
private theorem hst_Lo_7_3_17_11 : statsWU 163 51 22 = (95565, 8965975, 3125746, 999613235) := by decide +kernel
private def ivs_Lo_7_3_17 : List AQInterval := [⟨7,194,3,2218000,2501802,19059522916,18868228863,0⟩,⟨2,201,3,2501803,2661830,31031456695,30812684684,0⟩,⟨2,204,3,2661831,2855588,12259456695,12042547805,0⟩,⟨2,207,3,2855589,3017407,0,0,0⟩,⟨2,210,3,3017408,3139607,0,0,0⟩,⟨11,167,2,3139608,3395782,9731817178,9658270943,0⟩,⟨11,170,2,3395783,3629256,2851815458,2778269223,0⟩,⟨7,194,2,3629257,3970000,63507690778,63378626475,0⟩]
private def mask_Lo_7_3_17 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203072, 23634480, 8891024, 3243420688)
  | 7 => (173826, 19456709, 7140844, 2573909181)
  | 11 => (95565, 8965975, 3125746, 999613235)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_17 : checkProfileFor 2550 false 17 7 3 ivs_Lo_7_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_17) (mask := mask_Lo_7_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_17_7.symm | inr hi => subst hi; exact hst_Lo_7_3_17_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_18_2 : statsWU 199 68 31 = (201856, 23391280, 8836288, 3194780688) := by decide +kernel
private theorem hst_Lo_7_3_18_7 : statsWU 192 64 28 = (172753, 19249620, 7095546, 2533941004) := by decide +kernel
private theorem hst_Lo_7_3_18_11 : statsWU 162 51 22 = (94875, 8853505, 3102585, 981280625) := by decide +kernel
private def ivs_Lo_7_3_18 : List AQInterval := [⟨7,196,3,2349071,2643532,467526681,279572589,0⟩,⟨2,203,3,2643533,2807345,9683460915,9468483033,0⟩,⟨2,206,3,2807346,2967117,0,0,0⟩,⟨2,209,3,2967118,3094160,0,0,0⟩,⟨2,211,3,3094161,3163868,0,0,0⟩,⟨11,167,2,3163869,3391644,9691817178,9618274913,0⟩,⟨11,170,2,3391645,3625893,2811815458,2738273193,0⟩,⟨7,194,2,3625894,3970000,63447690778,63318632430,0⟩]
private def mask_Lo_7_3_18 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201856, 23391280, 8836288, 3194780688)
  | 7 => (172753, 19249620, 7095546, 2533941004)
  | 11 => (94875, 8853505, 3102585, 981280625)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_18 : checkProfileFor 2550 false 18 7 3 ivs_Lo_7_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_18) (mask := mask_Lo_7_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_18_7.symm | inr hi => subst hi; exact hst_Lo_7_3_18_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_19_2 : statsWU 198 68 31 = (200640, 23149296, 8781552, 3146625872) := by decide +kernel
private theorem hst_Lo_7_3_19_7 : statsWU 191 64 28 = (171680, 19043604, 7050248, 2494385932) := by decide +kernel
private theorem hst_Lo_7_3_19_11 : statsWU 161 51 22 = (94185, 8741725, 3079424, 963172265) := by decide +kernel
private def ivs_Lo_7_3_19 : List AQInterval := [⟨7,198,3,2480142,2706104,2439519170,2248387490,0⟩,⟨2,205,3,2706105,2915124,0,0,0⟩,⟨2,208,3,2915125,3047192,0,0,0⟩,⟨2,211,3,3047193,3154570,0,0,0⟩,⟨11,167,2,3154571,3387605,9631817178,9558280868,0⟩,⟨11,170,2,3387606,3622377,2751815458,2678279148,0⟩,⟨7,194,2,3622378,3970000,63363690778,63234640767,0⟩]
private def mask_Lo_7_3_19 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200640, 23149296, 8781552, 3146625872)
  | 7 => (171680, 19043604, 7050248, 2494385932)
  | 11 => (94185, 8741725, 3079424, 963172265)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_19 : checkProfileFor 2550 false 19 7 3 ivs_Lo_7_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_19) (mask := mask_Lo_7_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_19_7.symm | inr hi => subst hi; exact hst_Lo_7_3_19_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_20_2 : statsWU 197 68 31 = (199424, 22908528, 8726816, 3098953808) := by decide +kernel
private theorem hst_Lo_7_3_20_7 : statsWU 190 64 28 = (170607, 18838661, 7004950, 2455241819) := by decide +kernel
private theorem hst_Lo_7_3_20_11 : statsWU 160 51 22 = (93495, 8630635, 3056263, 945286775) := by decide +kernel
private def ivs_Lo_7_3_20 : List AQInterval := [⟨2,205,3,2611213,2884132,11631452495,11412938534,0⟩,⟨2,208,3,2884133,3038375,0,0,0⟩,⟨2,211,3,3038376,3141622,0,0,0⟩,⟨11,167,2,3141623,3383649,9547817178,9474289205,0⟩,⟨11,170,2,3383650,3618610,2667815458,2594287485,0⟩,⟨7,194,2,3618611,3970000,63251690778,63122651883,0⟩]
private def mask_Lo_7_3_20 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199424, 22908528, 8726816, 3098953808)
  | 7 => (170607, 18838661, 7004950, 2455241819)
  | 11 => (93495, 8630635, 3056263, 945286775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_20 : checkProfileFor 2550 false 20 7 3 ivs_Lo_7_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_20) (mask := mask_Lo_7_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_194.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_20_7.symm | inr hi => subst hi; exact hst_Lo_7_3_20_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_21_2 : statsWU 196 68 31 = (198208, 22668976, 8672080, 3051762064) := by decide +kernel
private theorem hst_Lo_7_3_21_11 : statsWU 159 51 22 = (92805, 8520235, 3033102, 927622775) := by decide +kernel
private def ivs_Lo_7_3_21 : List AQInterval := [⟨2,208,3,2742284,3028807,0,0,0⟩,⟨2,210,3,3028808,3098450,0,0,0⟩,⟨11,166,2,3098451,3313587,8179818906,8107112723,0⟩,⟨11,169,2,3313588,3564243,1267817178,1195110995,0⟩,⟨11,172,2,3564244,3733172,0,0,0⟩,⟨2,200,2,3733173,3970000,99091642019,98939688681,0⟩]
private def mask_Lo_7_3_21 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (198208, 22668976, 8672080, 3051762064)
  | 11 => (92805, 8520235, 3033102, 927622775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_21 : checkProfileFor 2550 false 21 7 3 ivs_Lo_7_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_21) (mask := mask_Lo_7_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_21_2.symm | inr hi => subst hi; exact hst_Lo_7_3_21_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_22_2 : statsWU 195 68 31 = (196992, 22430640, 8617344, 3005048208) := by decide +kernel
private theorem hst_Lo_7_3_22_11 : statsWU 158 51 22 = (92115, 8410525, 3009941, 910178885) := by decide +kernel
private def ivs_Lo_7_3_22 : List AQInterval := [⟨2,211,3,2873355,3106216,0,0,0⟩,⟨11,166,2,3106217,3309379,8067818906,7995123839,0⟩,⟨11,169,2,3309380,3560519,1155817178,1083122111,0⟩,⟨11,172,2,3560520,3727824,0,0,0⟩,⟨2,200,2,3727825,3970000,98779642019,98627719647,0⟩]
private def mask_Lo_7_3_22 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196992, 22430640, 8617344, 3005048208)
  | 11 => (92115, 8410525, 3009941, 910178885)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_22 : checkProfileFor 2550 false 22 7 3 ivs_Lo_7_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_22) (mask := mask_Lo_7_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_22_2.symm | inr hi => subst hi; exact hst_Lo_7_3_22_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_23_2 : statsWU 194 68 31 = (195776, 22193520, 8562608, 2958809808) := by decide +kernel
private theorem hst_Lo_7_3_23_11 : statsWU 157 51 22 = (91425, 8301505, 2986780, 892953725) := by decide +kernel
private def ivs_Lo_7_3_23 : List AQInterval := [⟨2,214,3,3004426,3098505,0,0,0⟩,⟨11,166,2,3098506,3305090,7923818906,7851138131,0⟩,⟨11,169,2,3305091,3556591,1011817178,939136403,0⟩,⟨11,172,2,3556592,3722119,0,0,0⟩,⟨2,200,2,3722120,3970000,98415642019,98263755774,0⟩]
private def mask_Lo_7_3_23 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195776, 22193520, 8562608, 2958809808)
  | 11 => (91425, 8301505, 2986780, 892953725)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_23 : checkProfileFor 2550 false 23 7 3 ivs_Lo_7_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_23) (mask := mask_Lo_7_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_23_2.symm | inr hi => subst hi; exact hst_Lo_7_3_23_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_24_2 : statsWU 193 68 31 = (194560, 21957616, 8507872, 2913044432) := by decide +kernel
private theorem hst_Lo_7_3_24_9 : statsWU 171 51 22 = (101085, 9890575, 3311034, 1154512715) := by decide +kernel
private theorem hst_Lo_7_3_24_11 : statsWU 156 51 22 = (90735, 8193175, 2963619, 875945915) := by decide +kernel
private def ivs_Lo_7_3_24 : List AQInterval := [⟨11,167,2,3135497,3367649,8891817178,8818354313,0⟩,⟨11,169,2,3367650,3552600,831817178,759154268,0⟩,⟨11,172,2,3552601,3715970,0,0,0⟩,⟨9,184,2,3715971,3859607,0,0,0⟩,⟨2,201,2,3859608,3970000,80923644851,80774618991,0⟩]
private def mask_Lo_7_3_24 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 11)))
private def pSt_Lo_7_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194560, 21957616, 8507872, 2913044432)
  | 9 => (101085, 9890575, 3311034, 1154512715)
  | 11 => (90735, 8193175, 2963619, 875945915)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_24 : checkProfileFor 2550 false 24 7 3 ivs_Lo_7_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_24) (mask := mask_Lo_7_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_270.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_24_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_24_9.symm | inr hi => subst hi; exact hst_Lo_7_3_24_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_25_2 : statsWU 192 68 31 = (193344, 21722928, 8453136, 2867749648) := by decide +kernel
private theorem hst_Lo_7_3_25_9 : statsWU 170 51 22 = (100395, 9772585, 3287873, 1134336425) := by decide +kernel
private theorem hst_Lo_7_3_25_11 : statsWU 155 51 22 = (90045, 8085535, 2940458, 859154075) := by decide +kernel
private def ivs_Lo_7_3_25 : List AQInterval := [⟨11,169,2,3266568,3548462,611817178,539176103,0⟩,⟨11,172,2,3548463,3709260,0,0,0⟩,⟨9,184,2,3709261,3854957,0,0,0⟩,⟨2,201,2,3854958,3970000,80559644851,80410655118,0⟩]
private def mask_Lo_7_3_25 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 11)))
private def pSt_Lo_7_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (193344, 21722928, 8453136, 2867749648)
  | 9 => (100395, 9772585, 3287873, 1134336425)
  | 11 => (90045, 8085535, 2940458, 859154075)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_25 : checkProfileFor 2550 false 25 7 3 ivs_Lo_7_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_25) (mask := mask_Lo_7_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_270.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_25_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_25_9.symm | inr hi => subst hi; exact hst_Lo_7_3_25_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_26_2 : statsWU 191 68 31 = (192128, 21489456, 8398400, 2822923024) := by decide +kernel
private theorem hst_Lo_7_3_26_9 : statsWU 169 51 22 = (99705, 9655285, 3264712, 1114395425) := by decide +kernel
private theorem hst_Lo_7_3_26_11 : statsWU 154 51 22 = (89355, 7978585, 2917297, 842576825) := by decide +kernel
private def ivs_Lo_7_3_26 : List AQInterval := [⟨11,170,2,3397639,3595824,1435815458,1362409761,0⟩,⟨9,183,2,3595825,3791989,0,0,0⟩,⟨2,200,2,3791990,3970000,77343647695,77196106218,0⟩]
private def mask_Lo_7_3_26 (i : Nat) : Bool := (i == 2) || ((i == 9) || ((i == 11)))
private def pSt_Lo_7_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192128, 21489456, 8398400, 2822923024)
  | 9 => (99705, 9655285, 3264712, 1114395425)
  | 11 => (89355, 7978585, 2917297, 842576825)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_26 : checkProfileFor 2550 false 26 7 3 ivs_Lo_7_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_26) (mask := mask_Lo_7_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_270.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_26_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_3_26_9.symm | inr hi => subst hi; exact hst_Lo_7_3_26_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_27_2 : statsWU 190 68 31 = (190912, 21257200, 8343664, 2778562128) := by decide +kernel
private theorem hst_Lo_7_3_27_5 : statsWU 183 56 26 = (130572, 13716477, 4724658, 1714850343) := by decide +kernel
private def ivs_Lo_7_3_27 : List AQInterval := [⟨5,192,2,3528710,3632687,39707743845,39602109291,0⟩,⟨5,194,2,3632688,3878738,29775743845,29671095042,0⟩,⟨2,201,2,3878739,3970000,79659644851,79510744443,0⟩]
private def mask_Lo_7_3_27 (i : Nat) : Bool := (i == 2) || ((i == 5))
private def pSt_Lo_7_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190912, 21257200, 8343664, 2778562128)
  | 5 => (130572, 13716477, 4724658, 1714850343)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_27 : checkProfileFor 2550 false 27 7 3 ivs_Lo_7_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_27) (mask := mask_Lo_7_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_241.symm)
    (by intro i hi; unfold mask_Lo_7_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_27_2.symm | inr hi => subst hi; exact hst_Lo_7_3_27_5.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_28_2 : statsWU 189 68 31 = (189696, 21026160, 8288928, 2734664528) := by decide +kernel
private theorem hst_Lo_7_3_28_9 : statsWU 167 51 22 = (98325, 9422755, 3218390, 1075213775) := by decide +kernel
private def ivs_Lo_7_3_28 : List AQInterval := [⟨9,184,2,3659781,3838144,0,0,0⟩,⟨2,201,2,3838145,3970000,79115644851,78966798435,0⟩]
private def mask_Lo_7_3_28 (i : Nat) : Bool := (i == 2) || ((i == 9))
private def pSt_Lo_7_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189696, 21026160, 8288928, 2734664528)
  | 9 => (98325, 9422755, 3218390, 1075213775)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_28 : checkProfileFor 2550 false 28 7 3 ivs_Lo_7_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_28) (mask := mask_Lo_7_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_270.symm)
    (by intro i hi; unfold mask_Lo_7_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_3_28_2.symm | inr hi => subst hi; exact hst_Lo_7_3_28_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_3_29_2 : statsWU 188 68 31 = (188480, 20796336, 8234192, 2691227792) := by decide +kernel
private def ivs_Lo_7_3_29 : List AQInterval := [⟨2,200,2,3790852,3970000,75899647695,75752249535,0⟩]
private def mask_Lo_7_3_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_7_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (188480, 20796336, 8234192, 2691227792)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_3_29 : checkProfileFor 2550 false 29 7 3 ivs_Lo_7_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_3) (ySt := yStLit) (pSt := pSt_Lo_7_3_29) (mask := mask_Lo_7_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Lo_7_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_7_3_29_2.symm)
    (by decide +kernel)

theorem groupLo_7_3_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 7 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Lo_7_3_4, hpr_Lo_7_3_4⟩
  | 5 => exact ⟨ivs_Lo_7_3_5, hpr_Lo_7_3_5⟩
  | 6 => exact ⟨ivs_Lo_7_3_6, hpr_Lo_7_3_6⟩
  | 7 => exact ⟨ivs_Lo_7_3_7, hpr_Lo_7_3_7⟩
  | 8 => exact ⟨ivs_Lo_7_3_8, hpr_Lo_7_3_8⟩
  | 9 => exact ⟨ivs_Lo_7_3_9, hpr_Lo_7_3_9⟩
  | 10 => exact ⟨ivs_Lo_7_3_10, hpr_Lo_7_3_10⟩
  | 11 => exact ⟨ivs_Lo_7_3_11, hpr_Lo_7_3_11⟩
  | 12 => exact ⟨ivs_Lo_7_3_12, hpr_Lo_7_3_12⟩
  | 13 => exact ⟨ivs_Lo_7_3_13, hpr_Lo_7_3_13⟩
  | 14 => exact ⟨ivs_Lo_7_3_14, hpr_Lo_7_3_14⟩
  | 15 => exact ⟨ivs_Lo_7_3_15, hpr_Lo_7_3_15⟩
  | 16 => exact ⟨ivs_Lo_7_3_16, hpr_Lo_7_3_16⟩
  | 17 => exact ⟨ivs_Lo_7_3_17, hpr_Lo_7_3_17⟩
  | 18 => exact ⟨ivs_Lo_7_3_18, hpr_Lo_7_3_18⟩
  | 19 => exact ⟨ivs_Lo_7_3_19, hpr_Lo_7_3_19⟩
  | 20 => exact ⟨ivs_Lo_7_3_20, hpr_Lo_7_3_20⟩
  | 21 => exact ⟨ivs_Lo_7_3_21, hpr_Lo_7_3_21⟩
  | 22 => exact ⟨ivs_Lo_7_3_22, hpr_Lo_7_3_22⟩
  | 23 => exact ⟨ivs_Lo_7_3_23, hpr_Lo_7_3_23⟩
  | 24 => exact ⟨ivs_Lo_7_3_24, hpr_Lo_7_3_24⟩
  | 25 => exact ⟨ivs_Lo_7_3_25, hpr_Lo_7_3_25⟩
  | 26 => exact ⟨ivs_Lo_7_3_26, hpr_Lo_7_3_26⟩
  | 27 => exact ⟨ivs_Lo_7_3_27, hpr_Lo_7_3_27⟩
  | 28 => exact ⟨ivs_Lo_7_3_28, hpr_Lo_7_3_28⟩
  | 29 => exact ⟨ivs_Lo_7_3_29, hpr_Lo_7_3_29⟩
  | _ + 30 => omega

private def pTbl_Up_5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB160, yT160)
  | 1 => (yB169, yT169)
  | 3 => (yB190, yT190)
  | 4 => (yB233, yT233)
  | 6 => (yB122, yT122)
  | 8 => (yB259, yT259)
  | 12 => (yB180, yT180)
  | 13 => (yB133, yT133)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_5_1_4_0 : statsWU 226 70 32 = (247104, 32107218, 11173668, 4957675866) := by decide +kernel
private theorem hst_Up_5_1_4_3 : statsWU 212 64 32 = (197109, 23948562, 8180656, 3465657558) := by decide +kernel
private theorem hst_Up_5_1_4_4 : statsWU 206 58 28 = (160022, 18735160, 6023416, 2627958598) := by decide +kernel
private theorem hst_Up_5_1_4_8 : statsWU 191 53 24 = (124125, 13451000, 4253325, 1748804750) := by decide +kernel
private def ivs_Up_5_1_4 : List AQInterval := [⟨4,176,6,517079,648864,0,0,0⟩,⟨8,161,5,648865,750344,7241491849,7037839186,0⟩,⟨8,164,5,750345,870519,155500605,0,0⟩,⟨4,178,5,870520,977635,11079846661,10817538439,0⟩,⟨4,181,5,977636,1102259,2403857024,2147959161,0⟩,⟨4,184,5,1102260,1192536,0,0,0⟩,⟨3,191,5,1192537,1297575,7194717516,6882166959,0⟩,⟨3,194,5,1297576,1407651,0,0,0⟩,⟨3,197,5,1407652,1497592,0,0,0⟩,⟨0,209,5,1497593,1618881,11432053976,11053456514,0⟩,⟨0,168,0,1618882,4770000,0,0,0⟩]
private def mask_Up_5_1_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247104, 32107218, 11173668, 4957675866)
  | 3 => (197109, 23948562, 8180656, 3465657558)
  | 4 => (160022, 18735160, 6023416, 2627958598)
  | 8 => (124125, 13451000, 4253325, 1748804750)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_4 : checkProfileFor 3301 true 4 5 1 ivs_Up_5_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_4) (mask := mask_Up_5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_4_4.symm | inr hi => subst hi; exact hst_Up_5_1_4_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_5_0 : statsWU 225 70 32 = (245817, 31816356, 11114015, 4891941054) := by decide +kernel
private theorem hst_Up_5_1_5_3 : statsWU 211 64 32 = (196020, 23717694, 8134368, 3416713542) := by decide +kernel
private theorem hst_Up_5_1_5_4 : statsWU 205 58 28 = (159123, 18549966, 5988819, 2589808634) := by decide +kernel
private theorem hst_Up_5_1_5_8 : statsWU 190 53 24 = (123375, 13307750, 4227050, 1721444000) := by decide +kernel
private def ivs_Up_5_1_5 : List AQInterval := [⟨3,185,6,648150,758614,4361020906,3971166112,0⟩,⟨8,164,5,758615,863110,151000605,0,0⟩,⟨4,177,5,863111,940067,10749851835,10489685031,0⟩,⟨4,180,5,940068,1064534,2115862226,1862105781,0⟩,⟨4,183,5,1064535,1151278,2988846661,2728679857,0⟩,⟨3,190,5,1151279,1256976,6632223675,6322267116,0⟩,⟨3,193,5,1256977,1366371,0,0,0⟩,⟨3,196,5,1366372,1460451,0,0,0⟩,⟨0,208,5,1460452,1572005,10617561155,10242029327,0⟩,⟨0,212,5,1572006,1707940,13880032576,13492291410,0⟩,⟨0,215,5,1707941,1839127,669546819,290956503,0⟩,⟨0,168,0,1839128,4770000,0,0,0⟩]
private def mask_Up_5_1_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (245817, 31816356, 11114015, 4891941054)
  | 3 => (196020, 23717694, 8134368, 3416713542)
  | 4 => (159123, 18549966, 5988819, 2589808634)
  | 8 => (123375, 13307750, 4227050, 1721444000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_5 : checkProfileFor 3301 true 5 5 1 ivs_Up_5_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_5) (mask := mask_Up_5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_5_4.symm | inr hi => subst hi; exact hst_Up_5_1_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_6_0 : statsWU 224 70 32 = (244530, 31526781, 11054362, 4826786679) := by decide +kernel
private theorem hst_Up_5_1_6_3 : statsWU 210 64 32 = (194931, 23487915, 8088080, 3368230173) := by decide +kernel
private theorem hst_Up_5_1_6_4 : statsWU 204 58 28 = (158224, 18365671, 5954222, 2552028159) := by decide +kernel
private theorem hst_Up_5_1_6_8 : statsWU 189 53 24 = (122625, 13165250, 4200775, 1694369000) := by decide +kernel
private def ivs_Up_5_1_6 : List AQInterval := [⟨8,168,5,779221,964034,812483146,607076934,0⟩,⟨4,180,5,964035,1056260,2106862226,1853108163,0⟩,⟨4,183,5,1056261,1143324,2948346661,2688190576,0⟩,⟨4,185,5,1143325,1202823,0,0,0⟩,⟨3,191,5,1202824,1278796,7061217516,6748702292,0⟩,⟨3,193,5,1278797,1356260,0,0,0⟩,⟨3,196,5,1356261,1450321,0,0,0⟩,⟨0,208,5,1450322,1561655,10590561155,10215036473,0⟩,⟨0,211,5,1561656,1668814,12960539685,12575864153,0⟩,⟨0,214,5,1668815,1797371,0,0,0⟩,⟨0,218,5,1797372,1921099,0,0,0⟩,⟨0,210,4,1921100,2114675,39086234592,38772022590,0⟩,⟨0,168,0,2114676,4770000,0,0,0⟩]
private def mask_Up_5_1_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244530, 31526781, 11054362, 4826786679)
  | 3 => (194931, 23487915, 8088080, 3368230173)
  | 4 => (158224, 18365671, 5954222, 2552028159)
  | 8 => (122625, 13165250, 4200775, 1694369000)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_6 : checkProfileFor 3301 true 6 5 1 ivs_Up_5_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_6) (mask := mask_Up_5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_6_4.symm | inr hi => subst hi; exact hst_Up_5_1_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_7_0 : statsWU 223 70 32 = (243243, 31238493, 10994709, 4762210167) := by decide +kernel
private theorem hst_Up_5_1_7_3 : statsWU 209 64 32 = (193842, 23259225, 8041792, 3320205273) := by decide +kernel
private theorem hst_Up_5_1_7_4 : statsWU 203 58 28 = (157325, 18182275, 5919625, 2514615375) := by decide +kernel
private def ivs_Up_5_1_7 : List AQInterval := [⟨4,182,5,910292,1108636,2618351835,2360337168,0⟩,⟨4,184,5,1108637,1168348,0,0,0⟩,⟨3,190,5,1168349,1235157,6498723675,6188802449,0⟩,⟨3,192,5,1235158,1298360,7433211379,7118161310,0⟩,⟨3,194,5,1298361,1379066,0,0,0⟩,⟨3,196,5,1379067,1439896,0,0,0⟩,⟨3,198,5,1439897,1493917,0,0,0⟩,⟨0,209,5,1493918,1589808,11307553976,10928989465,0⟩,⟨0,212,5,1589809,1690391,13656532576,13268850563,0⟩,⟨0,215,5,1690392,1823290,572046819,193482308,0⟩,⟨0,219,5,1823291,1940714,0,0,0⟩,⟨3,201,4,1940715,2112131,12861871549,12608972227,0⟩,⟨0,215,4,2112132,2337041,30500228894,30186027214,0⟩,⟨0,168,0,2337042,4770000,0,0,0⟩]
private def mask_Up_5_1_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243243, 31238493, 10994709, 4762210167)
  | 3 => (193842, 23259225, 8041792, 3320205273)
  | 4 => (157325, 18182275, 5919625, 2514615375)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_7 : checkProfileFor 3301 true 7 5 1 ivs_Up_5_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_7) (mask := mask_Up_5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_233.symm)
    (by intro i hi; unfold mask_Up_5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_7_3.symm | inr hi => subst hi; exact hst_Up_5_1_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_8_0 : statsWU 222 70 32 = (241956, 30951492, 10935056, 4698208944) := by decide +kernel
private theorem hst_Up_5_1_8_1 : statsWU 192 68 32 = (194139, 21812758, 8505596, 2879575468) := by decide +kernel
private theorem hst_Up_5_1_8_3 : statsWU 208 64 32 = (192753, 23031624, 7995504, 3272636664) := by decide +kernel
private theorem hst_Up_5_1_8_4 : statsWU 202 58 28 = (156426, 17999778, 5885028, 2477568484) := by decide +kernel
private def ivs_Up_5_1_8 : List AQInterval := [⟨4,186,5,1041363,1184826,3588831246,3322385887,0⟩,⟨3,191,5,1184827,1255034,6837717516,6525261445,0⟩,⟨3,193,5,1255035,1332752,0,0,0⟩,⟨3,195,5,1332753,1398001,0,0,0⟩,⟨3,197,5,1398002,1454285,0,0,0⟩,⟨0,208,5,1454286,1535493,10493061155,10117562278,0⟩,⟨0,211,5,1535494,1649629,12737039685,12352423306,0⟩,⟨0,214,5,1649630,1780246,0,0,0⟩,⟨0,217,5,1780247,1873573,2073532576,1688916197,0⟩,⟨0,220,5,1873574,1958760,0,0,0⟩,⟨3,201,4,1958761,2103062,12822871549,12569982549,0⟩,⟨1,193,4,2103063,2282113,8046883276,7799913943,0⟩,⟨0,218,4,2282114,2477954,19781234592,19472131980,0⟩,⟨0,168,0,2477955,4770000,0,0,0⟩]
private def mask_Up_5_1_8 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (241956, 30951492, 10935056, 4698208944)
  | 1 => (194139, 21812758, 8505596, 2879575468)
  | 3 => (192753, 23031624, 7995504, 3272636664)
  | 4 => (156426, 17999778, 5885028, 2477568484)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_8 : checkProfileFor 3301 true 8 5 1 ivs_Up_5_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_8) (mask := mask_Up_5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_233.symm)
    (by intro i hi; unfold mask_Up_5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_8_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_8_3.symm | inr hi => subst hi; exact hst_Up_5_1_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_9_0 : statsWU 221 70 32 = (240669, 30665778, 10875403, 4634780436) := by decide +kernel
private theorem hst_Up_5_1_9_1 : statsWU 191 68 32 = (192918, 21578326, 8450530, 2834564524) := by decide +kernel
private theorem hst_Up_5_1_9_3 : statsWU 207 64 32 = (191664, 22805112, 7949216, 3225522168) := by decide +kernel
private theorem hst_Up_5_1_9_8 : statsWU 186 53 24 = (120375, 12742250, 4121950, 1614843500) := by decide +kernel
private def ivs_Up_5_1_9 : List AQInterval := [⟨3,194,5,1172434,1317386,7917699176,7597676285,0⟩,⟨3,195,5,1317387,1384099,0,0,0⟩,⟨3,196,5,1384100,1413029,0,0,0⟩,⟨3,197,5,1413030,1438177,0,0,0⟩,⟨8,174,4,1438178,1509756,2072605757,1915542632,0⟩,⟨0,210,5,1509757,1602619,11855046819,11473496074,0⟩,⟨0,212,5,1602620,1670047,13319032576,12931439888,0⟩,⟨0,214,5,1670048,1770073,0,0,0⟩,⟨0,217,5,1770074,1864588,1920532576,1535956691,0⟩,⟨0,220,5,1864589,1948588,0,0,0⟩,⟨3,201,4,1948589,2094135,12768871549,12515996841,0⟩,⟨3,204,4,2094136,2251045,3905376468,3656800476,0⟩,⟨1,196,4,2251046,2422903,0,0,0⟩,⟨0,221,4,2422904,2622595,9078740309,8774739941,0⟩,⟨0,168,0,2622596,4770000,0,0,0⟩]
private def mask_Up_5_1_9 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8))))
private def pSt_Up_5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240669, 30665778, 10875403, 4634780436)
  | 1 => (192918, 21578326, 8450530, 2834564524)
  | 3 => (191664, 22805112, 7949216, 3225522168)
  | 8 => (120375, 12742250, 4121950, 1614843500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_9 : checkProfileFor 3301 true 9 5 1 ivs_Up_5_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_9) (mask := mask_Up_5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_9_3.symm | inr hi => subst hi; exact hst_Up_5_1_9_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_10_0 : statsWU 220 70 32 = (239382, 30381351, 10815750, 4571922069) := by decide +kernel
private theorem hst_Up_5_1_10_1 : statsWU 190 68 32 = (191697, 21345115, 8395464, 2790021223) := by decide +kernel
private theorem hst_Up_5_1_10_3 : statsWU 206 64 32 = (190575, 22579689, 7902928, 3178859607) := by decide +kernel
private theorem hst_Up_5_1_10_8 : statsWU 185 53 24 = (119625, 12602750, 4095675, 1588896500) := by decide +kernel
private def ivs_Up_5_1_10 : List AQInterval := [⟨3,198,5,1303505,1416717,0,0,0⟩,⟨8,174,4,1416718,1453486,9059591730,8895110660,0⟩,⟨8,175,4,1453487,1543641,2413102238,2254551951,0⟩,⟨0,211,5,1543642,1625575,12399539685,12015012631,0⟩,⟨0,213,5,1625576,1720556,0,0,0⟩,⟨0,216,5,1720557,1826967,1001039685,619529434,0⟩,⟨0,219,5,1826968,1912518,0,0,0⟩,⟨3,200,4,1912519,2048134,11979876468,11729163425,0⟩,⟨3,203,4,2048135,2205246,3141881404,2895467077,0⟩,⟨1,195,4,2205247,2371138,0,0,0⟩,⟨0,220,4,2371139,2574982,8028746044,7727300371,0⟩,⟨0,225,4,2574983,2802721,0,0,0⟩,⟨0,168,0,2802722,4770000,0,0,0⟩]
private def mask_Up_5_1_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8))))
private def pSt_Up_5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239382, 30381351, 10815750, 4571922069)
  | 1 => (191697, 21345115, 8395464, 2790021223)
  | 3 => (190575, 22579689, 7902928, 3178859607)
  | 8 => (119625, 12602750, 4095675, 1588896500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_10 : checkProfileFor 3301 true 10 5 1 ivs_Up_5_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_10) (mask := mask_Up_5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Up_5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_10_3.symm | inr hi => subst hi; exact hst_Up_5_1_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_11_0 : statsWU 219 70 32 = (238095, 30098211, 10756097, 4509631269) := by decide +kernel
private theorem hst_Up_5_1_11_1 : statsWU 189 68 32 = (190476, 21113125, 8340398, 2745943123) := by decide +kernel
private theorem hst_Up_5_1_11_3 : statsWU 205 64 32 = (189486, 22355355, 7856640, 3132646803) := by decide +kernel
private theorem hst_Up_5_1_11_8 : statsWU 184 53 24 = (118875, 12464000, 4069400, 1563227750) := by decide +kernel
private theorem hst_Up_5_1_11_12 : statsWU 199 66 30 = (191549, 22108425, 8143514, 3015411385) := by decide +kernel
private def ivs_Up_5_1_11 : List AQInterval := [⟨3,203,5,1434576,1451641,0,0,0⟩,⟨8,176,4,1451642,1571425,2744598726,2584566438,0⟩,⟨0,212,5,1571426,1642631,12843532576,12456065737,0⟩,⟨0,214,5,1642632,1746942,0,0,0⟩,⟨0,216,5,1746943,1817289,816539685,435078265,0⟩,⟨0,219,5,1817290,1900823,0,0,0⟩,⟨3,200,4,1900824,2037218,11907876468,11657182481,0⟩,⟨3,203,4,2037219,2196040,3102881404,2856477399,0⟩,⟨12,202,4,2196041,2370624,239386664,0,0⟩,⟨0,220,4,2370625,2566933,8001746044,7700307517,0⟩,⟨0,225,4,2566934,2794992,0,0,0⟩,⟨1,192,3,2794993,3138330,21671543401,21484537742,0⟩,⟨0,169,0,3138331,4770000,0,0,0⟩]
private def mask_Up_5_1_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8) || ((i == 12)))))
private def pSt_Up_5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238095, 30098211, 10756097, 4509631269)
  | 1 => (190476, 21113125, 8340398, 2745943123)
  | 3 => (189486, 22355355, 7856640, 3132646803)
  | 8 => (118875, 12464000, 4069400, 1563227750)
  | 12 => (191549, 22108425, 8143514, 3015411385)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_11 : checkProfileFor 3301 true 11 5 1 ivs_Up_5_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_11) (mask := mask_Up_5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_11_8.symm | inr hi => subst hi; exact hst_Up_5_1_11_12.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_12_0 : statsWU 218 70 32 = (236808, 29816358, 10696444, 4447905462) := by decide +kernel
private theorem hst_Up_5_1_12_1 : statsWU 188 68 32 = (189255, 20882356, 8285332, 2702327782) := by decide +kernel
private theorem hst_Up_5_1_12_3 : statsWU 204 64 32 = (188397, 22132110, 7810352, 3086881578) := by decide +kernel
private theorem hst_Up_5_1_12_12 : statsWU 198 66 30 = (190402, 21880172, 8093418, 2969989038) := by decide +kernel
private def ivs_Up_5_1_12 : List AQInterval := [⟨0,215,5,1565647,1692471,14391511416,13995234353,0⟩,⟨0,215,5,1692472,1770979,0,0,0⟩,⟨0,217,5,1770980,1833399,1260532576,876131371,0⟩,⟨0,219,5,1833400,1887758,0,0,0⟩,⟨3,199,4,1887759,1984962,11144381404,10895849082,0⟩,⟨3,202,4,1984963,2146156,2361886355,2117644015,0⟩,⟨3,205,4,2146157,2258702,4437871549,4187201779,0⟩,⟨12,203,4,2258703,2400348,989381566,743601248,0⟩,⟨0,221,4,2400349,2598372,8958740309,8654771701,0⟩,⟨0,226,4,2598373,2827316,383234592,79265984,0⟩,⟨1,193,3,2827317,3163801,22774039429,22585165091,0⟩,⟨0,168,0,3163802,4770000,0,0,0⟩]
private def mask_Up_5_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Up_5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236808, 29816358, 10696444, 4447905462)
  | 1 => (189255, 20882356, 8285332, 2702327782)
  | 3 => (188397, 22132110, 7810352, 3086881578)
  | 12 => (190402, 21880172, 8093418, 2969989038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_12 : checkProfileFor 3301 true 12 5 1 ivs_Up_5_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_12) (mask := mask_Up_5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_12_3.symm | inr hi => subst hi; exact hst_Up_5_1_12_12.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_13_0 : statsWU 217 70 32 = (235521, 29535792, 10636791, 4386742074) := by decide +kernel
private theorem hst_Up_5_1_13_1 : statsWU 187 68 32 = (188034, 20652808, 8230266, 2659172758) := by decide +kernel
private theorem hst_Up_5_1_13_3 : statsWU 203 64 32 = (187308, 21909954, 7764064, 3041561754) := by decide +kernel
private theorem hst_Up_5_1_13_4 : statsWU 197 58 28 = (151931, 17100778, 5712043, 2297759494) := by decide +kernel
private theorem hst_Up_5_1_13_12 : statsWU 197 66 30 = (189255, 21653066, 8043322, 2925022050) := by decide +kernel
private def ivs_Up_5_1_13 : List AQInterval := [⟨0,218,5,1696718,1844199,1583025494,1195727380,0⟩,⟨4,194,4,1844200,1925262,0,0,0⟩,⟨3,200,4,1925263,2013065,11702376468,11451736870,0⟩,⟨3,202,4,2013066,2134757,2307886355,2063658307,0⟩,⟨3,205,4,2134758,2248523,4323871549,4073231951,0⟩,⟨12,203,4,2248524,2390760,849881566,604138169,0⟩,⟨0,221,4,2390761,2589455,8886740309,8582790757,0⟩,⟨0,225,4,2589456,2779039,0,0,0⟩,⟨1,192,3,2779040,3106314,21406043401,21219108011,0⟩,⟨1,198,3,3106315,3513944,7019543401,6836415638,0⟩,⟨0,168,0,3513945,4770000,0,0,0⟩]
private def mask_Up_5_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Up_5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235521, 29535792, 10636791, 4386742074)
  | 1 => (188034, 20652808, 8230266, 2659172758)
  | 3 => (187308, 21909954, 7764064, 3041561754)
  | 4 => (151931, 17100778, 5712043, 2297759494)
  | 12 => (189255, 21653066, 8043322, 2925022050)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_13 : checkProfileFor 3301 true 13 5 1 ivs_Up_5_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_13) (mask := mask_Up_5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_13_4.symm | inr hi => subst hi; exact hst_Up_5_1_13_12.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_14_0 : statsWU 216 70 32 = (234234, 29256513, 10577138, 4326138531) := by decide +kernel
private theorem hst_Up_5_1_14_1 : statsWU 186 68 32 = (186813, 20424481, 8175200, 2616475609) := by decide +kernel
private theorem hst_Up_5_1_14_3 : statsWU 202 64 32 = (186219, 21688887, 7717776, 2996685153) := by decide +kernel
private theorem hst_Up_5_1_14_4 : statsWU 196 58 28 = (151032, 16923675, 5677446, 2262870203) := by decide +kernel
private theorem hst_Up_5_1_14_12 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) := by decide +kernel
private def ivs_Up_5_1_14 : List AQInterval := [⟨0,222,5,1827789,1867766,0,0,0⟩,⟨4,195,4,1867767,1954601,89487695,0,0⟩,⟨3,201,4,1954602,2037594,12185371549,11932651274,0⟩,⟨3,203,4,2037595,2165168,2885381404,2639034964,0⟩,⟨3,206,4,2165169,2287858,0,0,0⟩,⟨12,204,4,2287859,2417154,1473876489,1225952371,0⟩,⟨0,221,4,2417155,2580619,8795240309,8491314974,0⟩,⟨0,225,4,2580620,2771077,0,0,0⟩,⟨1,192,3,2771078,3097491,21236543401,21049652872,0⟩,⟨1,197,3,3097492,3459825,5681547393,5500358578,0⟩,⟨0,167,0,3459826,4770000,0,0,0⟩]
private def mask_Up_5_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Up_5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234234, 29256513, 10577138, 4326138531)
  | 1 => (186813, 20424481, 8175200, 2616475609)
  | 3 => (186219, 21688887, 7717776, 2996685153)
  | 4 => (151032, 16923675, 5677446, 2262870203)
  | 12 => (188108, 21427107, 7993226, 2880508127)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_14 : checkProfileFor 3301 true 14 5 1 ivs_Up_5_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_14) (mask := mask_Up_5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_233.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_14_4.symm | inr hi => subst hi; exact hst_Up_5_1_14_12.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_15_1 : statsWU 185 68 32 = (185592, 20197375, 8120134, 2574233893) := by decide +kernel
private theorem hst_Up_5_1_15_6 : statsWU 240 77 37 = (315495, 43729944, 15727098, 7180296954) := by decide +kernel
private theorem hst_Up_5_1_15_12 : statsWU 195 66 30 = (186961, 21202295, 7943130, 2836444975) := by decide +kernel
private theorem hst_Up_5_1_15_13 : statsWU 215 75 33 = (260967, 32764151, 12558070, 4838926869) := by decide +kernel
private def ivs_Up_5_1_15 : List AQInterval := [⟨6,243,5,1958860,2113242,16410185671,15884053481,0⟩,⟨6,245,5,2113243,2226413,307711226,0,0⟩,⟨6,248,5,2226414,2306102,0,0,0⟩,⟨12,205,4,2306103,2441244,2000371434,1750301134,0⟩,⟨13,222,4,2441245,2627955,20841656121,20501119843,0⟩,⟨13,226,4,2627956,2834461,10178156121,9840442116,0⟩,⟨13,231,4,2834462,3064282,708649808,370935803,0⟩,⟨6,254,4,3064283,3304999,0,0,0⟩,⟨1,201,3,3305000,3689864,0,0,0⟩,⟨6,186,0,3689865,4770000,0,0,0⟩]
private def mask_Up_5_1_15 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 12) || ((i == 13))))
private def pSt_Up_5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (185592, 20197375, 8120134, 2574233893)
  | 6 => (315495, 43729944, 15727098, 7180296954)
  | 12 => (186961, 21202295, 7943130, 2836444975)
  | 13 => (260967, 32764151, 12558070, 4838926869)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_15 : checkProfileFor 3301 true 15 5 1 ivs_Up_5_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_15) (mask := mask_Up_5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_122.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_180.symm | inr hi => subst hi; exact hyWU_133.symm)
    (by intro i hi; unfold mask_Up_5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_15_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_15_12.symm | inr hi => subst hi; exact hst_Up_5_1_15_13.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_16_0 : statsWU 214 70 32 = (231660, 28701816, 10457832, 4206600684) := by decide +kernel
private theorem hst_Up_5_1_16_1 : statsWU 184 68 32 = (184371, 19971490, 8065068, 2532445168) := by decide +kernel
private theorem hst_Up_5_1_16_3 : statsWU 200 64 32 = (184041, 21250020, 7625200, 2908252908) := by decide +kernel
private theorem hst_Up_5_1_16_12 : statsWU 194 66 30 = (185814, 20978630, 7893034, 2792830300) := by decide +kernel
private def ivs_Up_5_1_16 : List AQInterval := [⟨3,206,4,2089931,2244901,4407866648,4155259121,0⟩,⟨12,203,4,2244902,2358000,257381566,11794984,0⟩,⟨0,220,4,2358001,2518379,7631246044,7329905576,0⟩,⟨0,224,4,2518380,2710438,0,0,0⟩,⟨0,228,4,2710439,2865435,0,0,0⟩,⟨1,193,3,2865436,3128768,21926539429,21737889396,0⟩,⟨1,198,3,3128769,3492236,6584543401,6401530768,0⟩,⟨1,204,3,3492237,3825960,0,0,0⟩,⟨0,167,0,3825961,4770000,0,0,0⟩]
private def mask_Up_5_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Up_5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231660, 28701816, 10457832, 4206600684)
  | 1 => (184371, 19971490, 8065068, 2532445168)
  | 3 => (184041, 21250020, 7625200, 2908252908)
  | 12 => (185814, 20978630, 7893034, 2792830300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_16 : checkProfileFor 3301 true 16 5 1 ivs_Up_5_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_16) (mask := mask_Up_5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_190.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_16_3.symm | inr hi => subst hi; exact hst_Up_5_1_16_12.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_17_0 : statsWU 213 70 32 = (230373, 28426398, 10398179, 4147661232) := by decide +kernel
private theorem hst_Up_5_1_17_1 : statsWU 183 68 32 = (183150, 19746826, 8010002, 2491106992) := by decide +kernel
private theorem hst_Up_5_1_17_12 : statsWU 193 66 30 = (184667, 20756112, 7842938, 2749661808) := by decide +kernel
private def ivs_Up_5_1_17 : List AQInterval := [⟨12,204,4,2221002,2382534,678876489,431162781,0⟩,⟨0,221,4,2382535,2550657,8375240309,8071426134,0⟩,⟨0,224,4,2550658,2700259,0,0,0⟩,⟨0,228,4,2700260,2856452,0,0,0⟩,⟨1,193,3,2856453,3119819,21637039429,21448466017,0⟩,⟨1,198,3,3119820,3484756,6388043401,6205082775,0⟩,⟨1,204,3,3484757,3818159,0,0,0⟩,⟨1,188,2,3818160,4614778,39647696927,39516883442,0⟩,⟨0,170,0,4614779,4770000,0,0,0⟩]
private def mask_Up_5_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230373, 28426398, 10398179, 4147661232)
  | 1 => (183150, 19746826, 8010002, 2491106992)
  | 12 => (184667, 20756112, 7842938, 2749661808)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_17 : checkProfileFor 3301 true 17 5 1 ivs_Up_5_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_17) (mask := mask_Up_5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_180.symm)
    (by intro i hi; unfold mask_Up_5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_5_1_17_1.symm | inr hi => subst hi; exact hst_Up_5_1_17_12.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_18_0 : statsWU 212 70 32 = (229086, 28152267, 10338526, 4089271329) := by decide +kernel
private theorem hst_Up_5_1_18_1 : statsWU 182 68 32 = (181929, 19523383, 7954936, 2450216923) := by decide +kernel
private def ivs_Up_5_1_18 : List AQInterval := [⟨0,221,4,2352073,2539014,8178740309,7874978141,0⟩,⟨0,224,4,2539015,2689312,0,0,0⟩,⟨0,227,4,2689313,2813143,0,0,0⟩,⟨1,192,3,2813144,3058787,20269043401,20082408937,0⟩,⟨1,197,3,3058788,3428863,5050047393,4869025715,0⟩,⟨1,203,3,3428864,3764226,0,0,0⟩,⟨0,230,3,3764227,4160473,570936685,347149373,0⟩,⟨1,145,0,4160474,4770000,0,0,0⟩]
private def mask_Up_5_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229086, 28152267, 10338526, 4089271329)
  | 1 => (181929, 19523383, 7954936, 2450216923)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_18 : checkProfileFor 3301 true 18 5 1 ivs_Up_5_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_18) (mask := mask_Up_5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_18_0.symm | inr hi => subst hi; exact hst_Up_5_1_18_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_19_0 : statsWU 211 70 32 = (227799, 27879423, 10278873, 4031428401) := by decide +kernel
private theorem hst_Up_5_1_19_1 : statsWU 181 68 32 = (180708, 19301161, 7899870, 2409772519) := by decide +kernel
private def ivs_Up_5_1_19 : List AQInterval := [⟨0,224,4,2483144,2640322,10361223217,10050097890,0⟩,⟨0,227,4,2640323,2802042,215228894,0,0⟩,⟨1,192,3,2802043,3047503,19945043401,19758494689,0⟩,⟨1,196,3,3047504,3368806,3740551404,3561468674,0⟩,⟨1,202,3,3368807,3708516,0,0,0⟩,⟨0,229,3,3708517,4052701,10704928082,10475043247,0⟩,⟨1,190,2,4052702,4755923,34070696927,33941359488,0⟩,⟨0,169,0,4755924,4770000,0,0,0⟩]
private def mask_Up_5_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227799, 27879423, 10278873, 4031428401)
  | 1 => (180708, 19301161, 7899870, 2409772519)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_19 : checkProfileFor 3301 true 19 5 1 ivs_Up_5_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_19) (mask := mask_Up_5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_19_0.symm | inr hi => subst hi; exact hst_Up_5_1_19_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_20_0 : statsWU 210 70 32 = (226512, 27607866, 10219220, 3974129874) := by decide +kernel
private theorem hst_Up_5_1_20_1 : statsWU 180 68 32 = (179487, 19080160, 7844804, 2369771338) := by decide +kernel
private def ivs_Up_5_1_20 : List AQInterval := [⟨0,227,4,2614215,2789692,0,0,0⟩,⟨1,192,3,2789693,3035967,19583543401,19397090366,0⟩,⟨1,196,3,3035968,3305707,13625539429,13439086394,0⟩,⟨1,201,3,3305708,3647047,0,0,0⟩,⟨1,207,3,3647048,3924779,0,0,0⟩,⟨0,233,3,3924780,4275169,4218923801,3989056037,0⟩,⟨1,193,2,4275170,4770000,29989194272,29859883035,0⟩]
private def mask_Up_5_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226512, 27607866, 10219220, 3974129874)
  | 1 => (179487, 19080160, 7844804, 2369771338)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_20 : checkProfileFor 3301 true 20 5 1 ivs_Up_5_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_20) (mask := mask_Up_5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_20_0.symm | inr hi => subst hi; exact hst_Up_5_1_20_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_21_0 : statsWU 209 70 32 = (225225, 27337596, 10159567, 3917373174) := by decide +kernel
private theorem hst_Up_5_1_21_1 : statsWU 179 68 32 = (178266, 18860380, 7789738, 2330210938) := by decide +kernel
private def ivs_Up_5_1_21 : List AQInterval := [⟨0,230,4,2745286,2872056,0,0,0⟩,⟨1,193,3,2872057,3137916,10295551404,10114733784,0⟩,⟨1,198,3,3137917,3453188,5293043401,5110372585,0⟩,⟨1,203,3,3453189,3738548,0,0,0⟩,⟨0,229,3,3738549,4037591,10559428082,10329581756,0⟩,⟨0,235,3,4037592,4380442,0,0,0⟩,⟨1,194,2,4380443,4770000,23081696927,22955267910,0⟩]
private def mask_Up_5_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225225, 27337596, 10159567, 3917373174)
  | 1 => (178266, 18860380, 7789738, 2330210938)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_21 : checkProfileFor 3301 true 21 5 1 ivs_Up_5_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_21) (mask := mask_Up_5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_21_0.symm | inr hi => subst hi; exact hst_Up_5_1_21_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_22_0 : statsWU 208 70 32 = (223938, 27068613, 10099914, 3861155727) := by decide +kernel
private theorem hst_Up_5_1_22_1 : statsWU 178 68 32 = (177045, 18641821, 7734672, 2291088877) := by decide +kernel
private def ivs_Up_5_1_22 : List AQInterval := [⟨1,193,3,2876357,3124960,9971551404,9790819536,0⟩,⟨1,198,3,3124961,3444464,4931543401,4748968262,0⟩,⟨1,203,3,3444465,3728542,0,0,0⟩,⟨0,229,3,3728543,4029555,10458928082,10229108355,0⟩,⟨0,235,3,4029556,4372722,0,0,0⟩,⟨1,193,2,4372723,4770000,21589199595,21464224789,0⟩]
private def mask_Up_5_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223938, 27068613, 10099914, 3861155727)
  | 1 => (177045, 18641821, 7734672, 2291088877)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_22 : checkProfileFor 3301 true 22 5 1 ivs_Up_5_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_22) (mask := mask_Up_5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_22_0.symm | inr hi => subst hi; exact hst_Up_5_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_23_0 : statsWU 207 70 32 = (222651, 26800917, 10040261, 3805474959) := by decide +kernel
private theorem hst_Up_5_1_23_1 : statsWU 177 68 32 = (175824, 18424483, 7679606, 2252402713) := by decide +kernel
private def ivs_Up_5_1_23 : List AQInterval := [⟨1,196,3,3007428,3277136,12299539429,12113437342,0⟩,⟨1,200,3,3277137,3563187,0,0,0⟩,⟨1,205,3,3563188,3807931,0,0,0⟩,⟨0,231,3,3807932,4168240,1557932377,1332173563,0⟩,⟨1,191,2,4168241,4770000,26867699595,26741327746,0⟩]
private def mask_Up_5_1_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222651, 26800917, 10040261, 3805474959)
  | 1 => (175824, 18424483, 7679606, 2252402713)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_23 : checkProfileFor 3301 true 23 5 1 ivs_Up_5_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_23) (mask := mask_Up_5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_23_0.symm | inr hi => subst hi; exact hst_Up_5_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_24_0 : statsWU 206 70 32 = (221364, 26534508, 9980608, 3750328296) := by decide +kernel
private theorem hst_Up_5_1_24_1 : statsWU 176 68 32 = (174603, 18208366, 7624540, 2214150004) := by decide +kernel
private def ivs_Up_5_1_24 : List AQInterval := [⟨1,198,3,3138499,3425887,4090043401,3907690979,0⟩,⟨1,203,3,3425888,3703903,0,0,0⟩,⟨0,229,3,3703904,4013720,10193428082,9963678624,0⟩,⟨0,234,3,4013721,4309845,0,0,0⟩,⟨1,193,2,4309846,4770000,21373199595,21248281957,0⟩]
private def mask_Up_5_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221364, 26534508, 9980608, 3750328296)
  | 1 => (174603, 18208366, 7624540, 2214150004)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_24 : checkProfileFor 3301 true 24 5 1 ivs_Up_5_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_24) (mask := mask_Up_5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_24_0.symm | inr hi => subst hi; exact hst_Up_5_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_25_0 : statsWU 205 70 32 = (220077, 26269386, 9920955, 3695713164) := by decide +kernel
private theorem hst_Up_5_1_25_1 : statsWU 175 68 32 = (173382, 17993470, 7569474, 2176328308) := by decide +kernel
private def ivs_Up_5_1_25 : List AQInterval := [⟨1,201,3,3269570,3590853,0,0,0⟩,⟨1,206,3,3590854,3824970,0,0,0⟩,⟨0,231,3,3824971,4152732,1335932377,1110232319,0⟩,⟨1,191,2,4152733,4770000,26573699595,26447405558,0⟩]
private def mask_Up_5_1_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220077, 26269386, 9920955, 3695713164)
  | 1 => (173382, 17993470, 7569474, 2176328308)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_25 : checkProfileFor 3301 true 25 5 1 ivs_Up_5_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_25) (mask := mask_Up_5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_25_0.symm | inr hi => subst hi; exact hst_Up_5_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_26_0 : statsWU 204 70 32 = (218790, 26005551, 9861302, 3641626989) := by decide +kernel
private theorem hst_Up_5_1_26_1 : statsWU 174 68 32 = (172161, 17779795, 7514408, 2138935183) := by decide +kernel
private def ivs_Up_5_1_26 : List AQInterval := [⟨1,204,3,3400641,3721777,0,0,0⟩,⟨0,229,3,3721778,3997425,9827428082,9597775492,0⟩,⟨0,234,3,3997426,4293506,0,0,0⟩,⟨1,192,2,4293507,4770000,27682196927,27554550311,0⟩]
private def mask_Up_5_1_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218790, 26005551, 9861302, 3641626989)
  | 1 => (172161, 17779795, 7514408, 2138935183)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_26 : checkProfileFor 3301 true 26 5 1 ivs_Up_5_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_26) (mask := mask_Up_5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_26_0.symm | inr hi => subst hi; exact hst_Up_5_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_27_0 : statsWU 203 70 32 = (217503, 25743003, 9801649, 3588067197) := by decide +kernel
private theorem hst_Up_5_1_27_1 : statsWU 173 68 32 = (170940, 17567341, 7459342, 2101968187) := by decide +kernel
private def ivs_Up_5_1_27 : List AQInterval := [⟨1,207,3,3531712,3831760,0,0,0⟩,⟨0,231,3,3831761,4136653,1022432377,796815292,0⟩,⟨1,190,2,4136654,4736310,24919202275,24794410089,0⟩,⟨1,197,2,4736311,4770000,10247699595,10125726506,0⟩]
private def mask_Up_5_1_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217503, 25743003, 9801649, 3588067197)
  | 1 => (170940, 17567341, 7459342, 2101968187)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_27 : checkProfileFor 3301 true 27 5 1 ivs_Up_5_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_27) (mask := mask_Up_5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_27_0.symm | inr hi => subst hi; exact hst_Up_5_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_28_0 : statsWU 202 70 32 = (216216, 25481742, 9741996, 3535031214) := by decide +kernel
private theorem hst_Up_5_1_28_1 : statsWU 172 68 32 = (169719, 17356108, 7404276, 2065424878) := by decide +kernel
private def ivs_Up_5_1_28 : List AQInterval := [⟨0,228,3,3662783,3931477,8322932377,8095383093,0⟩,⟨0,233,3,3931478,4215911,2924423801,2694898648,0⟩,⟨1,191,2,4215912,4770000,25960199595,25834067931,0⟩]
private def mask_Up_5_1_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216216, 25481742, 9741996, 3535031214)
  | 1 => (169719, 17356108, 7404276, 2065424878)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_28 : checkProfileFor 3301 true 28 5 1 ivs_Up_5_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_28) (mask := mask_Up_5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_28_0.symm | inr hi => subst hi; exact hst_Up_5_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_29_0 : statsWU 201 70 32 = (214929, 25221768, 9682343, 3482516466) := by decide +kernel
private theorem hst_Up_5_1_29_1 : statsWU 171 68 32 = (168498, 17146096, 7349210, 2029302814) := by decide +kernel
private def ivs_Up_5_1_29 : List AQInterval := [⟨0,230,3,3793854,4067047,0,0,0⟩,⟨0,235,3,4067048,4311100,0,0,0⟩,⟨1,193,2,4311101,4770000,20465699595,20341022142,0⟩]
private def mask_Up_5_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214929, 25221768, 9682343, 3482516466)
  | 1 => (168498, 17146096, 7349210, 2029302814)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_29 : checkProfileFor 3301 true 29 5 1 ivs_Up_5_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_29) (mask := mask_Up_5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_29_0.symm | inr hi => subst hi; exact hst_Up_5_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_30_0 : statsWU 200 70 32 = (213642, 24963081, 9622690, 3430520379) := by decide +kernel
private theorem hst_Up_5_1_30_1 : statsWU 170 68 32 = (167277, 16937305, 7294144, 1993599553) := by decide +kernel
private def ivs_Up_5_1_30 : List AQInterval := [⟨0,233,3,3924925,4198987,2310923801,2081561021,0⟩,⟨1,191,2,4198988,4770000,25418699595,25292711248,0⟩]
private def mask_Up_5_1_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213642, 24963081, 9622690, 3430520379)
  | 1 => (167277, 16937305, 7294144, 1993599553)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_30 : checkProfileFor 3301 true 30 5 1 ivs_Up_5_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_30) (mask := mask_Up_5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_30_0.symm | inr hi => subst hi; exact hst_Up_5_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_31_0 : statsWU 199 70 32 = (212355, 24705681, 9563037, 3379040379) := by decide +kernel
private theorem hst_Up_5_1_31_1 : statsWU 169 68 32 = (166056, 16729735, 7239078, 1958312653) := by decide +kernel
private def ivs_Up_5_1_31 : List AQInterval := [⟨0,235,3,4055996,4289405,0,0,0⟩,⟨1,192,2,4289406,4770000,26249696927,26122429446,0⟩]
private def mask_Up_5_1_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212355, 24705681, 9563037, 3379040379)
  | 1 => (166056, 16729735, 7239078, 1958312653)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_31 : checkProfileFor 3301 true 31 5 1 ivs_Up_5_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_31) (mask := mask_Up_5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_5_1_31_0.symm | inr hi => subst hi; exact hst_Up_5_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_32_1 : statsWU 168 68 32 = (164835, 16523386, 7184012, 1923439672) := by decide +kernel
private def ivs_Up_5_1_32 : List AQInterval := [⟨1,191,2,4187067,4764116,24757199595,24631386325,0⟩,⟨1,198,2,4764117,4770000,10427696927,10304617002,0⟩]
private def mask_Up_5_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164835, 16523386, 7184012, 1923439672)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_32 : checkProfileFor 3301 true 32 5 1 ivs_Up_5_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_32) (mask := mask_Up_5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_5_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_33_1 : statsWU 167 68 32 = (163614, 16318258, 7128946, 1888978168) := by decide +kernel
private def ivs_Up_5_1_33 : List AQInterval := [⟨1,192,2,4318138,4770000,18134702275,18011705720,0⟩]
private def mask_Up_5_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_5_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163614, 16318258, 7128946, 1888978168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_33 : checkProfileFor 3301 true 33 5 1 ivs_Up_5_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_33) (mask := mask_Up_5_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_5_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_5_1_34_1 : statsWU 166 68 32 = (162393, 16114351, 7073880, 1854925699) := by decide +kernel
private def ivs_Up_5_1_34 : List AQInterval := [⟨1,194,2,4449209,4770000,19961696927,19836093670,0⟩]
private def mask_Up_5_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_5_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162393, 16114351, 7073880, 1854925699)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_5_1_34 : checkProfileFor 3301 true 34 5 1 ivs_Up_5_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_5_1) (ySt := yStLit) (pSt := pSt_Up_5_1_34) (mask := mask_Up_5_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_169.symm)
    (by intro i hi; unfold mask_Up_5_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_5_1_34_1.symm)
    (by decide +kernel)

theorem groupUp_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_Up_5_1_4, hpr_Up_5_1_4⟩
  | 5 => exact ⟨ivs_Up_5_1_5, hpr_Up_5_1_5⟩
  | 6 => exact ⟨ivs_Up_5_1_6, hpr_Up_5_1_6⟩
  | 7 => exact ⟨ivs_Up_5_1_7, hpr_Up_5_1_7⟩
  | 8 => exact ⟨ivs_Up_5_1_8, hpr_Up_5_1_8⟩
  | 9 => exact ⟨ivs_Up_5_1_9, hpr_Up_5_1_9⟩
  | 10 => exact ⟨ivs_Up_5_1_10, hpr_Up_5_1_10⟩
  | 11 => exact ⟨ivs_Up_5_1_11, hpr_Up_5_1_11⟩
  | 12 => exact ⟨ivs_Up_5_1_12, hpr_Up_5_1_12⟩
  | 13 => exact ⟨ivs_Up_5_1_13, hpr_Up_5_1_13⟩
  | 14 => exact ⟨ivs_Up_5_1_14, hpr_Up_5_1_14⟩
  | 15 => exact ⟨ivs_Up_5_1_15, hpr_Up_5_1_15⟩
  | 16 => exact ⟨ivs_Up_5_1_16, hpr_Up_5_1_16⟩
  | 17 => exact ⟨ivs_Up_5_1_17, hpr_Up_5_1_17⟩
  | 18 => exact ⟨ivs_Up_5_1_18, hpr_Up_5_1_18⟩
  | 19 => exact ⟨ivs_Up_5_1_19, hpr_Up_5_1_19⟩
  | 20 => exact ⟨ivs_Up_5_1_20, hpr_Up_5_1_20⟩
  | 21 => exact ⟨ivs_Up_5_1_21, hpr_Up_5_1_21⟩
  | 22 => exact ⟨ivs_Up_5_1_22, hpr_Up_5_1_22⟩
  | 23 => exact ⟨ivs_Up_5_1_23, hpr_Up_5_1_23⟩
  | 24 => exact ⟨ivs_Up_5_1_24, hpr_Up_5_1_24⟩
  | 25 => exact ⟨ivs_Up_5_1_25, hpr_Up_5_1_25⟩
  | 26 => exact ⟨ivs_Up_5_1_26, hpr_Up_5_1_26⟩
  | 27 => exact ⟨ivs_Up_5_1_27, hpr_Up_5_1_27⟩
  | 28 => exact ⟨ivs_Up_5_1_28, hpr_Up_5_1_28⟩
  | 29 => exact ⟨ivs_Up_5_1_29, hpr_Up_5_1_29⟩
  | 30 => exact ⟨ivs_Up_5_1_30, hpr_Up_5_1_30⟩
  | 31 => exact ⟨ivs_Up_5_1_31, hpr_Up_5_1_31⟩
  | 32 => exact ⟨ivs_Up_5_1_32, hpr_Up_5_1_32⟩
  | 33 => exact ⟨ivs_Up_5_1_33, hpr_Up_5_1_33⟩
  | 34 => exact ⟨ivs_Up_5_1_34, hpr_Up_5_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
