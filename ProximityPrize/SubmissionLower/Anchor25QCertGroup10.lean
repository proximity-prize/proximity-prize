import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_7_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB169, yT169)
  | 5 => (yB240, yT240)
  | 7 => (yB193, yT193)
  | 9 => (yB269, yT269)
  | 11 => (yB269, yT269)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_7_2_5_2 : statsWU 212 68 32 = (218559, 26757808, 9606916, 3881760058) := by decide +kernel
private theorem hst_Lo_7_2_5_5 : statsWU 205 56 27 = (149520, 17360210, 5436928, 2420855150) := by decide +kernel
private theorem hst_Lo_7_2_5_9 : statsWU 190 51 23 = (115188, 12370472, 3799236, 1598197540) := by decide +kernel
private def ivs_Lo_7_2_5 : List AQInterval := [⟨5,172,4,645148,936860,1339467036,1127747333,0⟩,⟨5,175,4,936861,1013762,0,0,0⟩,⟨9,160,3,1013763,1193893,38783695104,38658802080,0⟩,⟨9,163,3,1193894,1389276,27647695104,27523907328,0⟩,⟨9,166,3,1389277,1570030,16511695104,16389012576,0⟩,⟨5,180,3,1570031,1763962,37019611095,36861541575,0⟩,⟨5,183,3,1763963,1949101,23579611095,23422875495,0⟩,⟨5,187,3,1949102,2164098,11159607990,11002872390,0⟩,⟨2,160,0,2164099,3970000,0,0,0⟩]
private def mask_Lo_7_2_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_7_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218559, 26757808, 9606916, 3881760058)
  | 5 => (149520, 17360210, 5436928, 2420855150)
  | 9 => (115188, 12370472, 3799236, 1598197540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_5 : checkProfileFor 2550 false 5 7 2 ivs_Lo_7_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_5) (mask := mask_Lo_7_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_5_5.symm | inr hi => subst hi; exact hst_Lo_7_2_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_6_2 : statsWU 211 68 32 = (217338, 26498956, 9551850, 3826883434) := by decide +kernel
private theorem hst_Lo_7_2_6_5 : statsWU 204 56 27 = (148680, 17188010, 5405722, 2385554150) := by decide +kernel
private theorem hst_Lo_7_2_6_9 : statsWU 189 51 23 = (114492, 12238232, 3775784, 1573071940) := by decide +kernel
private def ivs_Lo_7_2_6 : List AQInterval := [⟨5,175,4,776219,1011471,0,0,0⟩,⟨9,160,3,1011472,1191249,38779695104,38654802477,0⟩,⟨9,163,3,1191250,1386840,27647695104,27523907328,0⟩,⟨9,166,3,1386841,1567684,16511695104,16389012576,0⟩,⟨5,180,3,1567685,1761299,37019611095,36861541575,0⟩,⟨5,183,3,1761300,1946394,23579611095,23422875495,0⟩,⟨5,187,3,1946395,2161383,11159607990,11002872390,0⟩,⟨5,190,3,2161384,2315065,0,0,0⟩,⟨2,198,3,2315066,2526726,63403456695,63181471763,0⟩,⟨2,160,0,2526727,3970000,0,0,0⟩]
private def mask_Lo_7_2_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_7_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217338, 26498956, 9551850, 3826883434)
  | 5 => (148680, 17188010, 5405722, 2385554150)
  | 9 => (114492, 12238232, 3775784, 1573071940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_6 : checkProfileFor 2550 false 6 7 2 ivs_Lo_7_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_6) (mask := mask_Lo_7_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_6_5.symm | inr hi => subst hi; exact hst_Lo_7_2_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_7_2 : statsWU 210 68 32 = (216117, 26241325, 9496784, 3772523293) := by decide +kernel
private theorem hst_Lo_7_2_7_5 : statsWU 203 56 27 = (147840, 17016650, 5374516, 2350596710) := by decide +kernel
private theorem hst_Lo_7_2_7_9 : statsWU 188 51 23 = (113796, 12106688, 3752332, 1548210124) := by decide +kernel
private def ivs_Lo_7_2_7 : List AQInterval := [⟨5,178,4,907290,1042618,0,0,0⟩,⟨9,161,3,1042619,1237013,39415692488,39289698186,0⟩,⟨9,164,3,1237014,1429025,28303692488,28178801052,0⟩,⟨9,167,3,1429026,1607435,17179692488,17055905109,0⟩,⟨5,181,3,1607436,1803316,38035607990,37876204947,0⟩,⟨5,184,3,1803317,2028781,8203617331,8050883491,0⟩,⟨5,188,3,2028782,2229859,0,0,0⟩,⟨5,192,3,2229860,2383974,0,0,0⟩,⟨2,199,3,2383975,2607338,38795465154,38579280789,0⟩,⟨2,160,0,2607339,3970000,0,0,0⟩]
private def mask_Lo_7_2_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_7_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216117, 26241325, 9496784, 3772523293)
  | 5 => (147840, 17016650, 5374516, 2350596710)
  | 9 => (113796, 12106688, 3752332, 1548210124)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_7 : checkProfileFor 2550 false 7 7 2 ivs_Lo_7_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_7) (mask := mask_Lo_7_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_7_5.symm | inr hi => subst hi; exact hst_Lo_7_2_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_8_2 : statsWU 209 68 32 = (214896, 25984915, 9441718, 3718677193) := by decide +kernel
private theorem hst_Lo_7_2_8_5 : statsWU 202 56 27 = (147000, 16846130, 5343310, 2315981150) := by decide +kernel
private theorem hst_Lo_7_2_8_7 : statsWU 202 64 29 = (184680, 21508830, 7621515, 2971868130) := by decide +kernel
private theorem hst_Lo_7_2_8_9 : statsWU 187 51 23 = (113100, 11975840, 3728880, 1523610700) := by decide +kernel
private def ivs_Lo_7_2_8 : List AQInterval := [⟨9,162,3,1038361,1278640,40011689881,39884601447,0⟩,⟨9,165,3,1278641,1517311,15871697728,15750120448,0⟩,⟨9,169,3,1517312,1733500,5375695104,5254117824,0⟩,⟨5,183,3,1733501,1941111,23579611095,23422875495,0⟩,⟨5,187,3,1941112,2156083,11159607990,11002872390,0⟩,⟨5,190,3,2156084,2309834,0,0,0⟩,⟨7,193,3,2309835,2489273,33195526681,33004324335,0⟩,⟨2,201,3,2489274,2691609,43735456695,43515423812,0⟩,⟨2,159,0,2691610,3970000,0,0,0⟩]
private def mask_Lo_7_2_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_7_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214896, 25984915, 9441718, 3718677193)
  | 5 => (147000, 16846130, 5343310, 2315981150)
  | 7 => (184680, 21508830, 7621515, 2971868130)
  | 9 => (113100, 11975840, 3728880, 1523610700)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_8 : checkProfileFor 2550 false 8 7 2 ivs_Lo_7_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_8) (mask := mask_Lo_7_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_8_7.symm | inr hi => subst hi; exact hst_Lo_7_2_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_9_2 : statsWU 208 68 32 = (213675, 25729726, 9386652, 3665342692) := by decide +kernel
private theorem hst_Lo_7_2_9_5 : statsWU 201 56 27 = (146160, 16676450, 5312104, 2281705790) := by decide +kernel
private theorem hst_Lo_7_2_9_7 : statsWU 201 64 29 = (183600, 21290670, 7575790, 2927799810) := by decide +kernel
private theorem hst_Lo_7_2_9_9 : statsWU 186 51 23 = (112404, 11845688, 3705428, 1499272276) := by decide +kernel
private def ivs_Lo_7_2_9 : List AQInterval := [⟨9,165,3,1169432,1464802,28875689881,28749706695,0⟩,⟨9,168,3,1464803,1688104,4735697728,4615225696,0⟩,⟨5,182,3,1688105,1892662,22595614209,22440212529,0⟩,⟨5,186,3,1892663,2113840,10139611095,9984209415,0⟩,⟨5,190,3,2113841,2307281,0,0,0⟩,⟨7,193,3,2307282,2485640,33063526681,32872337436,0⟩,⟨2,201,3,2485641,2687995,43563456695,43343440883,0⟩,⟨2,204,3,2687996,2885924,24199456695,23981362760,0⟩,⟨2,159,0,2885925,3970000,0,0,0⟩]
private def mask_Lo_7_2_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_7_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213675, 25729726, 9386652, 3665342692)
  | 5 => (146160, 16676450, 5312104, 2281705790)
  | 7 => (183600, 21290670, 7575790, 2927799810)
  | 9 => (112404, 11845688, 3705428, 1499272276)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_9 : checkProfileFor 2550 false 9 7 2 ivs_Lo_7_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_9) (mask := mask_Lo_7_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_9_7.symm | inr hi => subst hi; exact hst_Lo_7_2_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_10_2 : statsWU 207 68 32 = (212454, 25475758, 9331586, 3612517348) := by decide +kernel
private theorem hst_Lo_7_2_10_5 : statsWU 200 56 27 = (145320, 16507610, 5280898, 2247768950) := by decide +kernel
private theorem hst_Lo_7_2_10_7 : statsWU 200 64 29 = (182520, 21073590, 7530065, 2884166730) := by decide +kernel
private def ivs_Lo_7_2_10 : List AQInterval := [⟨7,189,4,1300503,1404204,0,0,0⟩,⟨5,178,3,1404205,1597563,51327607990,51166885716,0⟩,⟨5,181,3,1597564,1794823,37955607990,37796212887,0⟩,⟨5,184,3,1794824,2020738,8203617331,8050883491,0⟩,⟨5,188,3,2020739,2222201,0,0,0⟩,⟨5,191,3,2222202,2341237,0,0,0⟩,⟨7,193,3,2341238,2533081,9835538080,9651179617,0⟩,⟨2,202,3,2533082,2789848,19095465154,18881236014,0⟩,⟨2,206,3,2789849,3027210,2139460915,1925231775,0⟩,⟨2,193,2,3027211,3645676,168375639199,168215689884,0⟩,⟨2,162,0,3645677,3970000,0,0,0⟩]
private def mask_Lo_7_2_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212454, 25475758, 9331586, 3612517348)
  | 5 => (145320, 16507610, 5280898, 2247768950)
  | 7 => (182520, 21073590, 7530065, 2884166730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_10 : checkProfileFor 2550 false 10 7 2 ivs_Lo_7_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_10) (mask := mask_Lo_7_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Lo_7_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_10_5.symm | inr hi => subst hi; exact hst_Lo_7_2_10_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_11_2 : statsWU 206 68 32 = (211233, 25223011, 9276520, 3560198719) := by decide +kernel
private theorem hst_Lo_7_2_11_5 : statsWU 199 56 27 = (144480, 16339610, 5249692, 2214168950) := by decide +kernel
private theorem hst_Lo_7_2_11_7 : statsWU 199 64 29 = (181440, 20857590, 7484340, 2840966730) := by decide +kernel
private def ivs_Lo_7_2_11 : List AQInterval := [⟨5,179,3,1431574,1638268,52159604895,51997571330,0⟩,⟨5,181,3,1638269,1837777,21639617331,21485549968,0⟩,⟨5,185,3,1837778,2065338,9151614209,8997546846,0⟩,⟨5,189,3,2065339,2262195,0,0,0⟩,⟨5,192,3,2262196,2371827,0,0,0⟩,⟨7,194,3,2371828,2581682,11687534264,11501477038,0⟩,⟨2,202,3,2581683,2786545,18963465154,18749249115,0⟩,⟨2,206,3,2786546,3024169,2007460915,1793244876,0⟩,⟨2,210,3,3024170,3199884,0,0,0⟩,⟨2,195,2,3199885,3815547,153723639199,153565144095,0⟩,⟨2,162,0,3815548,3970000,0,0,0⟩]
private def mask_Lo_7_2_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211233, 25223011, 9276520, 3560198719)
  | 5 => (144480, 16339610, 5249692, 2214168950)
  | 7 => (181440, 20857590, 7484340, 2840966730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_11 : checkProfileFor 2550 false 11 7 2 ivs_Lo_7_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_11) (mask := mask_Lo_7_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Lo_7_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_11_5.symm | inr hi => subst hi; exact hst_Lo_7_2_11_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_12_2 : statsWU 205 68 32 = (210012, 24971485, 9221454, 3508384363) := by decide +kernel
private theorem hst_Lo_7_2_12_5 : statsWU 198 56 27 = (143640, 16172450, 5218486, 2180904110) := by decide +kernel
private theorem hst_Lo_7_2_12_7 : statsWU 198 64 29 = (180360, 20642670, 7438615, 2798197650) := by decide +kernel
private def ivs_Lo_7_2_12 : List AQInterval := [⟨5,182,3,1562645,1830408,38719604895,38558905250,0⟩,⟨5,185,3,1830409,2062836,9139614209,8985548037,0⟩,⟨5,189,3,2062837,2259731,0,0,0⟩,⟨5,192,3,2259732,2368728,0,0,0⟩,⟨7,194,3,2368729,2577805,11555534264,11369490139,0⟩,⟨2,202,3,2577806,2783267,18791465154,18577266186,0⟩,⟨2,206,3,2783268,3021003,1835460915,1621261947,0⟩,⟨2,210,3,3021004,3196059,0,0,0⟩,⟨2,214,3,3196060,3339858,0,0,0⟩,⟨2,196,2,3339859,3909226,135759642019,135604049382,0⟩,⟨2,161,0,3909227,3970000,0,0,0⟩]
private def mask_Lo_7_2_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210012, 24971485, 9221454, 3508384363)
  | 5 => (143640, 16172450, 5218486, 2180904110)
  | 7 => (180360, 20642670, 7438615, 2798197650)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_12 : checkProfileFor 2550 false 12 7 2 ivs_Lo_7_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_12) (mask := mask_Lo_7_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Lo_7_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_12_5.symm | inr hi => subst hi; exact hst_Lo_7_2_12_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_13_2 : statsWU 204 68 32 = (208791, 24721180, 9166388, 3457071838) := by decide +kernel
private theorem hst_Lo_7_2_13_5 : statsWU 197 56 27 = (142800, 16006130, 5187280, 2147972750) := by decide +kernel
private theorem hst_Lo_7_2_13_7 : statsWU 197 64 29 = (179280, 20428830, 7392890, 2755857330) := by decide +kernel
private def ivs_Lo_7_2_13 : List AQInterval := [⟨5,184,3,1693716,1971399,24351607990,24193563084,0⟩,⟨5,187,3,1971400,2170018,0,0,0⟩,⟨5,190,3,2170019,2296047,0,0,0⟩,⟨7,192,3,2296048,2424758,30259530464,30070121367,0⟩,⟨7,195,3,2424759,2621806,13247530464,13059809808,0⟩,⟨2,203,3,2621807,2828765,20887460915,20671371036,0⟩,⟨2,207,3,2828766,3059285,4007456695,3791366816,0⟩,⟨2,211,3,3059286,3230813,0,0,0⟩,⟨2,214,3,3230814,3333968,0,0,0⟩,⟨2,196,2,3333969,3816810,135699642019,135544055337,0⟩,⟨2,160,0,3816811,3970000,0,0,0⟩]
private def mask_Lo_7_2_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_7_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (208791, 24721180, 9166388, 3457071838)
  | 5 => (142800, 16006130, 5187280, 2147972750)
  | 7 => (179280, 20428830, 7392890, 2755857330)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_13 : checkProfileFor 2550 false 13 7 2 ivs_Lo_7_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_13) (mask := mask_Lo_7_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => subst hi; exact hyWU_193.symm)
    (by intro i hi; unfold mask_Lo_7_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_13_5.symm | inr hi => subst hi; exact hst_Lo_7_2_13_7.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_14_2 : statsWU 203 68 32 = (207570, 24472096, 9111322, 3406258702) := by decide +kernel
private theorem hst_Lo_7_2_14_5 : statsWU 196 56 27 = (141960, 15840650, 5156074, 2115373190) := by decide +kernel
private theorem hst_Lo_7_2_14_7 : statsWU 196 64 29 = (178200, 20216070, 7347165, 2713943610) := by decide +kernel
private theorem hst_Lo_7_2_14_11 : statsWU 166 51 23 = (98484, 9388808, 3236388, 1065170116) := by decide +kernel
private def ivs_Lo_7_2_14 : List AQInterval := [⟨5,186,3,1824787,2101642,9987611095,9832224501,0⟩,⟨5,189,3,2101643,2254107,0,0,0⟩,⟨5,192,3,2254108,2362237,0,0,0⟩,⟨7,194,3,2362238,2570055,11167534264,10981528648,0⟩,⟨2,202,3,2570056,2776079,18307465154,18093314223,0⟩,⟨2,206,3,2776080,3014745,1351460915,1137309984,0⟩,⟨2,210,3,3014746,3188024,0,0,0⟩,⟨2,213,3,3188025,3296696,0,0,0⟩,⟨11,169,2,3296697,3595143,7863817178,7790456342,0⟩,⟨2,199,2,3595144,3970000,103171644851,103020410877,0⟩]
private def mask_Lo_7_2_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207570, 24472096, 9111322, 3406258702)
  | 5 => (141960, 15840650, 5156074, 2115373190)
  | 7 => (178200, 20216070, 7347165, 2713943610)
  | 11 => (98484, 9388808, 3236388, 1065170116)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_14 : checkProfileFor 2550 false 14 7 2 ivs_Lo_7_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_14) (mask := mask_Lo_7_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_14_7.symm | inr hi => subst hi; exact hst_Lo_7_2_14_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_15_2 : statsWU 202 68 32 = (206349, 24224233, 9056256, 3355942513) := by decide +kernel
private theorem hst_Lo_7_2_15_5 : statsWU 195 56 27 = (141120, 15676010, 5124868, 2083103750) := by decide +kernel
private theorem hst_Lo_7_2_15_7 : statsWU 195 64 29 = (177120, 20004390, 7301440, 2672454330) := by decide +kernel
private theorem hst_Lo_7_2_15_11 : statsWU 165 51 23 = (97788, 9273272, 3212936, 1045991140) := by decide +kernel
private def ivs_Lo_7_2_15 : List AQInterval := [⟨5,188,3,1955858,2175474,11667604895,11509590161,0⟩,⟨5,191,3,2175475,2325827,0,0,0⟩,⟨7,193,3,2325828,2462556,31247526681,31056517674,0⟩,⟨7,195,3,2462557,2614330,12655530464,12467868564,0⟩,⟨2,203,3,2614331,2822043,20179460915,19963441305,0⟩,⟨2,206,3,2822044,3011616,1027460915,813342141,0⟩,⟨2,210,3,3011617,3183741,0,0,0⟩,⟨2,213,3,3183742,3290482,0,0,0⟩,⟨11,168,2,3290483,3529113,6423818906,6351287006,0⟩,⟨11,171,2,3529114,3769035,0,0,0⟩,⟨2,201,2,3769036,3970000,88519644851,88369865088,0⟩]
private def mask_Lo_7_2_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206349, 24224233, 9056256, 3355942513)
  | 5 => (141120, 15676010, 5124868, 2083103750)
  | 7 => (177120, 20004390, 7301440, 2672454330)
  | 11 => (97788, 9273272, 3212936, 1045991140)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_15 : checkProfileFor 2550 false 15 7 2 ivs_Lo_7_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_15) (mask := mask_Lo_7_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_15_7.symm | inr hi => subst hi; exact hst_Lo_7_2_15_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_16_2 : statsWU 201 68 32 = (205128, 23977591, 9001190, 3306120829) := by decide +kernel
private theorem hst_Lo_7_2_16_5 : statsWU 194 56 27 = (140280, 15512210, 5093662, 2051162750) := by decide +kernel
private theorem hst_Lo_7_2_16_7 : statsWU 194 64 29 = (176040, 19793790, 7255715, 2631387330) := by decide +kernel
private theorem hst_Lo_7_2_16_11 : statsWU 164 51 23 = (97092, 9158432, 3189484, 1027042540) := by decide +kernel
private def ivs_Lo_7_2_16 : List AQInterval := [⟨5,191,3,2086929,2322397,0,0,0⟩,⟨7,193,3,2322398,2458007,30723526681,30532569681,0⟩,⟨7,195,3,2458008,2610473,12271530464,12083906676,0⟩,⟨2,203,3,2610474,2818196,19727460915,19511486166,0⟩,⟨2,206,3,2818197,3008452,643460915,429380253,0⟩,⟨2,210,3,3008453,3179234,0,0,0⟩,⟨2,213,3,3179235,3283838,0,0,0⟩,⟨11,168,2,3283839,3524950,6423818906,6351287006,0⟩,⟨11,171,2,3524951,3764995,0,0,0⟩,⟨2,201,2,3764996,3970000,88479644851,88329869058,0⟩]
private def mask_Lo_7_2_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_7_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205128, 23977591, 9001190, 3306120829)
  | 5 => (140280, 15512210, 5093662, 2051162750)
  | 7 => (176040, 19793790, 7255715, 2631387330)
  | 11 => (97092, 9158432, 3189484, 1027042540)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_16 : checkProfileFor 2550 false 16 7 2 ivs_Lo_7_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_16) (mask := mask_Lo_7_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_240.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_16_7.symm | inr hi => subst hi; exact hst_Lo_7_2_16_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_17_2 : statsWU 200 68 32 = (203907, 23732170, 8946124, 3256791208) := by decide +kernel
private theorem hst_Lo_7_2_17_7 : statsWU 193 64 29 = (174960, 19584270, 7209990, 2590740450) := by decide +kernel
private theorem hst_Lo_7_2_17_11 : statsWU 163 51 23 = (96396, 9044288, 3166032, 1008322924) := by decide +kernel
private def ivs_Lo_7_2_17 : List AQInterval := [⟨7,193,3,2218000,2453245,30123526681,29932629231,0⟩,⟨7,195,3,2453246,2606481,11819530464,11631951537,0⟩,⟨2,203,3,2606482,2814223,19203460915,18987538173,0⟩,⟨2,206,3,2814224,3005154,191460915,0,0⟩,⟨2,210,3,3005155,3174458,0,0,0⟩,⟨2,213,3,3174459,3276699,0,0,0⟩,⟨11,168,2,3276700,3520869,6419818906,6347287403,0⟩,⟨11,171,2,3520870,3760999,0,0,0⟩,⟨7,195,2,3761000,3970000,74735688239,74604501574,0⟩]
private def mask_Lo_7_2_17 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (203907, 23732170, 8946124, 3256791208)
  | 7 => (174960, 19584270, 7209990, 2590740450)
  | 11 => (96396, 9044288, 3166032, 1008322924)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_17 : checkProfileFor 2550 false 17 7 2 ivs_Lo_7_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_17) (mask := mask_Lo_7_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_17_7.symm | inr hi => subst hi; exact hst_Lo_7_2_17_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_18_2 : statsWU 199 68 32 = (202686, 23487970, 8891058, 3207951208) := by decide +kernel
private theorem hst_Lo_7_2_18_7 : statsWU 192 64 29 = (173880, 19375830, 7164265, 2550511530) := by decide +kernel
private theorem hst_Lo_7_2_18_11 : statsWU 162 51 23 = (95700, 8930840, 3142580, 989830900) := by decide +kernel
private def ivs_Lo_7_2_18 : List AQInterval := [⟨7,196,3,2349071,2646274,12843526681,12654344271,0⟩,⟨2,204,3,2646275,2856081,20575456695,20357722442,0⟩,⟨2,207,3,2856082,3044006,1723456695,1507593503,0⟩,⟨2,210,3,3044007,3169192,0,0,0⟩,⟨2,213,3,3169193,3268344,0,0,0⟩,⟨11,168,2,3268345,3516880,6407818906,6335288594,0⟩,⟨11,171,2,3516881,3757022,0,0,0⟩,⟨7,195,2,3757023,3970000,74651688239,74520509911,0⟩]
private def mask_Lo_7_2_18 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202686, 23487970, 8891058, 3207951208)
  | 7 => (173880, 19375830, 7164265, 2550511530)
  | 11 => (95700, 8930840, 3142580, 989830900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_18 : checkProfileFor 2550 false 18 7 2 ivs_Lo_7_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_18) (mask := mask_Lo_7_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_18_7.symm | inr hi => subst hi; exact hst_Lo_7_2_18_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_19_2 : statsWU 198 68 32 = (201465, 23244991, 8835992, 3159598387) := by decide +kernel
private theorem hst_Lo_7_2_19_7 : statsWU 191 64 29 = (172800, 19168470, 7118540, 2510698410) := by decide +kernel
private theorem hst_Lo_7_2_19_11 : statsWU 161 51 23 = (95004, 8818088, 3119128, 971565076) := by decide +kernel
private def ivs_Lo_7_2_19 : List AQInterval := [⟨7,198,3,2480142,2714266,15039519170,14847136940,0⟩,⟨2,205,3,2714267,2942918,0,0,0⟩,⟨2,209,3,2942919,3125259,0,0,0⟩,⟨2,212,3,3125260,3230393,0,0,0⟩,⟨11,168,2,3230394,3512990,6383818906,6311290976,0⟩,⟨11,171,2,3512991,3753041,0,0,0⟩,⟨7,195,2,3753042,3970000,74539688239,74408521027,0⟩]
private def mask_Lo_7_2_19 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201465, 23244991, 8835992, 3159598387)
  | 7 => (172800, 19168470, 7118540, 2510698410)
  | 11 => (95004, 8818088, 3119128, 971565076)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_19 : checkProfileFor 2550 false 19 7 2 ivs_Lo_7_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_19) (mask := mask_Lo_7_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_19_7.symm | inr hi => subst hi; exact hst_Lo_7_2_19_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_20_2 : statsWU 197 68 32 = (200244, 23003233, 8780926, 3111730303) := by decide +kernel
private theorem hst_Lo_7_2_20_7 : statsWU 190 64 29 = (171720, 18962190, 7072815, 2471298930) := by decide +kernel
private theorem hst_Lo_7_2_20_11 : statsWU 160 51 23 = (94308, 8706032, 3095676, 953524060) := by decide +kernel
private def ivs_Lo_7_2_20 : List AQInterval := [⟨2,205,3,2611213,2889607,20711452495,20492037344,0⟩,⟨2,208,3,2889608,3079487,0,0,0⟩,⟨2,211,3,3079488,3190150,0,0,0⟩,⟨2,213,3,3190151,3246797,0,0,0⟩,⟨11,168,2,3246798,3509182,6343818906,6271294946,0⟩,⟨11,171,2,3509183,3749007,0,0,0⟩,⟨7,195,2,3749008,3970000,74395688239,74264535319,0⟩]
private def mask_Lo_7_2_20 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200244, 23003233, 8780926, 3111730303)
  | 7 => (171720, 18962190, 7072815, 2471298930)
  | 11 => (94308, 8706032, 3095676, 953524060)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_20 : checkProfileFor 2550 false 20 7 2 ivs_Lo_7_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_20) (mask := mask_Lo_7_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_20_7.symm | inr hi => subst hi; exact hst_Lo_7_2_20_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_21_2 : statsWU 196 68 32 = (199023, 22762696, 8725860, 3064344514) := by decide +kernel
private theorem hst_Lo_7_2_21_7 : statsWU 189 64 29 = (170640, 18756990, 7027090, 2432310930) := by decide +kernel
private theorem hst_Lo_7_2_21_11 : statsWU 159 51 23 = (93612, 8594672, 3072224, 935706460) := by decide +kernel
private def ivs_Lo_7_2_21 : List AQInterval := [⟨2,207,3,2742284,3029573,0,0,0⟩,⟨2,210,3,3029574,3148187,0,0,0⟩,⟨2,212,3,3148188,3209937,0,0,0⟩,⟨11,168,2,3209938,3430951,17207815458,17132844390,0⟩,⟨11,170,2,3430952,3676709,0,0,0⟩,⟨11,173,2,3676710,3856376,0,0,0⟩,⟨7,196,2,3856377,3970000,58775690778,58647096126,0⟩]
private def mask_Lo_7_2_21 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_7_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199023, 22762696, 8725860, 3064344514)
  | 7 => (170640, 18756990, 7027090, 2432310930)
  | 11 => (93612, 8594672, 3072224, 935706460)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_21 : checkProfileFor 2550 false 21 7 2 ivs_Lo_7_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_21) (mask := mask_Lo_7_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_193.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_7_2_21_7.symm | inr hi => subst hi; exact hst_Lo_7_2_21_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_22_2 : statsWU 195 68 32 = (197802, 22523380, 8670794, 3017438578) := by decide +kernel
private theorem hst_Lo_7_2_22_11 : statsWU 158 51 23 = (92916, 8484008, 3048772, 918110884) := by decide +kernel
private def ivs_Lo_7_2_22 : List AQInterval := [⟨2,209,3,2873355,3104429,0,0,0⟩,⟨2,211,3,3104430,3171033,0,0,0⟩,⟨11,167,2,3171034,3368679,15735817178,15661675046,0⟩,⟨11,169,2,3368680,3565061,7527817178,7454489690,0⟩,⟨11,172,2,3565062,3798074,647815458,574487970,0⟩,⟨2,200,2,3798075,3970000,84623647695,84475383678,0⟩]
private def mask_Lo_7_2_22 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197802, 22523380, 8670794, 3017438578)
  | 11 => (92916, 8484008, 3048772, 918110884)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_22 : checkProfileFor 2550 false 22 7 2 ivs_Lo_7_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_22) (mask := mask_Lo_7_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_22_2.symm | inr hi => subst hi; exact hst_Lo_7_2_22_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_23_2 : statsWU 194 68 32 = (196581, 22285285, 8615728, 2971010053) := by decide +kernel
private theorem hst_Lo_7_2_23_11 : statsWU 157 51 23 = (92220, 8374040, 3025320, 900735940) := by decide +kernel
private def ivs_Lo_7_2_23 : List AQInterval := [⟨2,212,3,3004426,3182045,0,0,0⟩,⟨11,167,2,3182046,3364492,15555817178,15481692911,0⟩,⟨11,169,2,3364493,3561303,7383817178,7310503982,0⟩,⟨11,172,2,3561304,3794813,503815458,430502262,0⟩,⟨2,200,2,3794814,3970000,84403647695,84255405513,0⟩]
private def mask_Lo_7_2_23 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196581, 22285285, 8615728, 2971010053)
  | 11 => (92220, 8374040, 3025320, 900735940)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_23 : checkProfileFor 2550 false 23 7 2 ivs_Lo_7_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_23) (mask := mask_Lo_7_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_23_2.symm | inr hi => subst hi; exact hst_Lo_7_2_23_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_24_2 : statsWU 193 68 32 = (195360, 22048411, 8560662, 2925056497) := by decide +kernel
private theorem hst_Lo_7_2_24_11 : statsWU 156 51 23 = (91524, 8264768, 3001868, 883580236) := by decide +kernel
private def ivs_Lo_7_2_24 : List AQInterval := [⟨2,215,3,3135497,3188274,0,0,0⟩,⟨11,167,2,3188275,3360204,15335817178,15261714746,0⟩,⟨11,169,2,3360205,3556987,7203817178,7130521847,0⟩,⟨11,172,2,3556988,3791553,323815458,250520127,0⟩,⟨2,200,2,3791554,3970000,84139647695,83991431715,0⟩]
private def mask_Lo_7_2_24 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195360, 22048411, 8560662, 2925056497)
  | 11 => (91524, 8264768, 3001868, 883580236)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_24 : checkProfileFor 2550 false 24 7 2 ivs_Lo_7_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_24) (mask := mask_Lo_7_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_24_2.symm | inr hi => subst hi; exact hst_Lo_7_2_24_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_25_2 : statsWU 192 68 32 = (194139, 21812758, 8505596, 2879575468) := by decide +kernel
private theorem hst_Lo_7_2_25_11 : statsWU 155 51 23 = (90828, 8156192, 2978416, 866642380) := by decide +kernel
private def ivs_Lo_7_2_25 : List AQInterval := [⟨11,168,2,3266568,3487315,5763818906,5691352511,0⟩,⟨11,171,2,3487316,3726123,0,0,0⟩,⟨11,174,2,3726124,3880504,0,0,0⟩,⟨2,201,2,3880505,3970000,86739644851,86590041753,0⟩]
private def mask_Lo_7_2_25 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (194139, 21812758, 8505596, 2879575468)
  | 11 => (90828, 8156192, 2978416, 866642380)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_25 : checkProfileFor 2550 false 25 7 2 ivs_Lo_7_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_25) (mask := mask_Lo_7_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_25_2.symm | inr hi => subst hi; exact hst_Lo_7_2_25_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_26_2 : statsWU 191 68 32 = (192918, 21578326, 8450530, 2834564524) := by decide +kernel
private theorem hst_Lo_7_2_26_11 : statsWU 154 51 23 = (90132, 8048312, 2954964, 849920980) := by decide +kernel
private def ivs_Lo_7_2_26 : List AQInterval := [⟨11,170,2,3397639,3603288,7879815458,7805770194,0⟩,⟨11,172,2,3603289,3781697,0,0,0⟩,⟨11,174,2,3781698,3873629,0,0,0⟩,⟨2,201,2,3873630,3970000,86319644851,86170083438,0⟩]
private def mask_Lo_7_2_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (192918, 21578326, 8450530, 2834564524)
  | 11 => (90132, 8048312, 2954964, 849920980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_26 : checkProfileFor 2550 false 26 7 2 ivs_Lo_7_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_26) (mask := mask_Lo_7_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_26_2.symm | inr hi => subst hi; exact hst_Lo_7_2_26_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_27_2 : statsWU 190 68 32 = (191697, 21345115, 8395464, 2790021223) := by decide +kernel
private theorem hst_Lo_7_2_27_11 : statsWU 153 51 23 = (89436, 7941128, 2931512, 833414644) := by decide +kernel
private def ivs_Lo_7_2_27 : List AQInterval := [⟨11,172,2,3528710,3773238,0,0,0⟩,⟨11,174,2,3773239,3866063,0,0,0⟩,⟨2,201,2,3866064,3970000,85839644851,85690131078,0⟩]
private def mask_Lo_7_2_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (191697, 21345115, 8395464, 2790021223)
  | 11 => (89436, 7941128, 2931512, 833414644)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_27 : checkProfileFor 2550 false 27 7 2 ivs_Lo_7_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_27) (mask := mask_Lo_7_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_27_2.symm | inr hi => subst hi; exact hst_Lo_7_2_27_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_28_2 : statsWU 189 68 32 = (190476, 21113125, 8340398, 2745943123) := by decide +kernel
private theorem hst_Lo_7_2_28_11 : statsWU 152 51 23 = (88740, 7834640, 2908060, 817121980) := by decide +kernel
private def ivs_Lo_7_2_28 : List AQInterval := [⟨11,173,2,3659781,3816998,0,0,0⟩,⟨2,201,2,3816999,3970000,85295644851,85146185070,0⟩]
private def mask_Lo_7_2_28 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_7_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (190476, 21113125, 8340398, 2745943123)
  | 11 => (88740, 7834640, 2908060, 817121980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_28 : checkProfileFor 2550 false 28 7 2 ivs_Lo_7_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_28) (mask := mask_Lo_7_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_28_2.symm | inr hi => subst hi; exact hst_Lo_7_2_28_11.symm)
    (by decide +kernel)

private theorem hst_Lo_7_2_29_2 : statsWU 188 68 32 = (189255, 20882356, 8285332, 2702327782) := by decide +kernel
private theorem hst_Lo_7_2_29_9 : statsWU 166 51 23 = (98484, 9388808, 3236388, 1065170116) := by decide +kernel
private def ivs_Lo_7_2_29 : List AQInterval := [⟨9,185,2,3790852,3942843,0,0,0⟩,⟨2,202,2,3942844,3970000,67911647695,67765042344,0⟩]
private def mask_Lo_7_2_29 (i : Nat) : Bool := (i == 2) || ((i == 9))
private def pSt_Lo_7_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (189255, 20882356, 8285332, 2702327782)
  | 9 => (98484, 9388808, 3236388, 1065170116)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_7_2_29 : checkProfileFor 2550 false 29 7 2 ivs_Lo_7_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_7_2) (ySt := yStLit) (pSt := pSt_Lo_7_2_29) (mask := mask_Lo_7_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_169.symm | inr hi => subst hi; exact hyWU_269.symm)
    (by intro i hi; unfold mask_Lo_7_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_7_2_29_2.symm | inr hi => subst hi; exact hst_Lo_7_2_29_9.symm)
    (by decide +kernel)

theorem groupLo_7_2_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 7 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Lo_7_2_5, hpr_Lo_7_2_5⟩
  | 6 => exact ⟨ivs_Lo_7_2_6, hpr_Lo_7_2_6⟩
  | 7 => exact ⟨ivs_Lo_7_2_7, hpr_Lo_7_2_7⟩
  | 8 => exact ⟨ivs_Lo_7_2_8, hpr_Lo_7_2_8⟩
  | 9 => exact ⟨ivs_Lo_7_2_9, hpr_Lo_7_2_9⟩
  | 10 => exact ⟨ivs_Lo_7_2_10, hpr_Lo_7_2_10⟩
  | 11 => exact ⟨ivs_Lo_7_2_11, hpr_Lo_7_2_11⟩
  | 12 => exact ⟨ivs_Lo_7_2_12, hpr_Lo_7_2_12⟩
  | 13 => exact ⟨ivs_Lo_7_2_13, hpr_Lo_7_2_13⟩
  | 14 => exact ⟨ivs_Lo_7_2_14, hpr_Lo_7_2_14⟩
  | 15 => exact ⟨ivs_Lo_7_2_15, hpr_Lo_7_2_15⟩
  | 16 => exact ⟨ivs_Lo_7_2_16, hpr_Lo_7_2_16⟩
  | 17 => exact ⟨ivs_Lo_7_2_17, hpr_Lo_7_2_17⟩
  | 18 => exact ⟨ivs_Lo_7_2_18, hpr_Lo_7_2_18⟩
  | 19 => exact ⟨ivs_Lo_7_2_19, hpr_Lo_7_2_19⟩
  | 20 => exact ⟨ivs_Lo_7_2_20, hpr_Lo_7_2_20⟩
  | 21 => exact ⟨ivs_Lo_7_2_21, hpr_Lo_7_2_21⟩
  | 22 => exact ⟨ivs_Lo_7_2_22, hpr_Lo_7_2_22⟩
  | 23 => exact ⟨ivs_Lo_7_2_23, hpr_Lo_7_2_23⟩
  | 24 => exact ⟨ivs_Lo_7_2_24, hpr_Lo_7_2_24⟩
  | 25 => exact ⟨ivs_Lo_7_2_25, hpr_Lo_7_2_25⟩
  | 26 => exact ⟨ivs_Lo_7_2_26, hpr_Lo_7_2_26⟩
  | 27 => exact ⟨ivs_Lo_7_2_27, hpr_Lo_7_2_27⟩
  | 28 => exact ⟨ivs_Lo_7_2_28, hpr_Lo_7_2_28⟩
  | 29 => exact ⟨ivs_Lo_7_2_29, hpr_Lo_7_2_29⟩
  | _ + 30 => omega

private def pTbl_Hi_10_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB188, yT188)
  | 1 => (yB200, yT200)
  | 3 => (yB226, yT226)
  | 4 => (yB259, yT259)
  | 6 => (yB148, yT148)
  | 8 => (yB283, yT283)
  | 10 => (yB206, yT206)
  | 14 => (yB283, yT283)
  | 15 => (yB187, yT187)
  | 16 => (yB199, yT199)
  | 17 => (yB181, yT181)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_10_5_5_0 : statsWU 225 65 28 = (213237, 27349436, 8920255, 4193349134) := by decide +kernel
private theorem hst_Hi_10_5_5_3 : statsWU 211 59 28 = (169360, 20293504, 6482138, 2914826192) := by decide +kernel
private theorem hst_Hi_10_5_5_4 : statsWU 205 53 24 = (134625, 15535250, 4621175, 2162699000) := by decide +kernel
private theorem hst_Hi_10_5_5_8 : statsWU 190 48 20 = (101703, 10849741, 3135762, 1399228859) := by decide +kernel
private def ivs_Hi_10_5_5 : List AQInterval := [⟨3,174,3,632245,1019030,0,0,0⟩,⟨0,186,3,1019031,1263269,2028919535,1797937789,0⟩,⟨0,190,3,1263270,1435289,0,0,0⟩,⟨8,159,2,1435290,1857776,496299361,416514271,0⟩,⟨4,175,2,1857777,2328196,9211241766,9106284891,0⟩,⟨4,180,2,2328197,2730747,2726739693,2622676068,0⟩,⟨0,169,0,2730748,4770000,0,0,0⟩]
private def mask_Hi_10_5_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_5_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213237, 27349436, 8920255, 4193349134)
  | 3 => (169360, 20293504, 6482138, 2914826192)
  | 4 => (134625, 15535250, 4621175, 2162699000)
  | 8 => (101703, 10849741, 3135762, 1399228859)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_5 : checkProfileFor 0 true 5 10 5 ivs_Hi_10_5_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_5) (mask := mask_Hi_10_5_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_5_4.symm | inr hi => subst hi; exact hst_Hi_10_5_5_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_6_0 : statsWU 224 65 28 = (212135, 27101486, 8873072, 4137560384) := by decide +kernel
private theorem hst_Hi_10_5_6_4 : statsWU 204 53 24 = (133875, 15381500, 4594900, 2131180250) := by decide +kernel
private theorem hst_Hi_10_5_6_8 : statsWU 189 48 20 = (101094, 10734031, 3116596, 1377243959) := by decide +kernel
private def ivs_Hi_10_5_6 : List AQInterval := [⟨0,187,3,763316,1244243,9294902641,9055290909,0⟩,⟨0,190,3,1244244,1428925,0,0,0⟩,⟨8,159,2,1428926,1805238,3469295862,3387334815,0⟩,⟨4,174,2,1805239,2257623,8954743845,8850680220,0⟩,⟨4,179,2,2257624,2670027,2461241766,2358071391,0⟩,⟨0,198,2,2670028,3127379,29140114442,28979335397,0⟩,⟨0,170,0,3127380,4770000,0,0,0⟩]
private def mask_Hi_10_5_6 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 8)))
private def pSt_Hi_10_5_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212135, 27101486, 8873072, 4137560384)
  | 4 => (133875, 15381500, 4594900, 2131180250)
  | 8 => (101094, 10734031, 3116596, 1377243959)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_6 : checkProfileFor 0 true 6 10 5 ivs_Hi_10_5_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_6) (mask := mask_Hi_10_5_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_6_4.symm | inr hi => subst hi; exact hst_Hi_10_5_6_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_7_0 : statsWU 223 65 28 = (211033, 26854638, 8825889, 4082266432) := by decide +kernel
private theorem hst_Hi_10_5_7_4 : statsWU 203 53 24 = (133125, 15228500, 4568625, 2099968250) := by decide +kernel
private theorem hst_Hi_10_5_7_8 : statsWU 188 48 20 = (100485, 10618930, 3097430, 1355489870) := by decide +kernel
private def ivs_Hi_10_5_7 : List AQInterval := [⟨0,189,3,894387,1298789,9512394310,9269417606,0⟩,⟨8,158,2,1298790,1742896,3349297609,3268061881,0⟩,⟨4,173,2,1742897,2130671,12586241766,12480391641,0⟩,⟨4,178,2,2130672,2549450,6101739693,5996782818,0⟩,⟨4,182,2,2549451,2866050,0,0,0⟩,⟨0,200,2,2866051,3302468,24181114442,24021647879,0⟩,⟨0,170,0,3302469,4770000,0,0,0⟩]
private def mask_Hi_10_5_7 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 8)))
private def pSt_Hi_10_5_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211033, 26854638, 8825889, 4082266432)
  | 4 => (133125, 15228500, 4568625, 2099968250)
  | 8 => (100485, 10618930, 3097430, 1355489870)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_7 : checkProfileFor 0 true 7 10 5 ivs_Hi_10_5_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_7) (mask := mask_Hi_10_5_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_7_4.symm | inr hi => subst hi; exact hst_Hi_10_5_7_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_8_0 : statsWU 222 65 28 = (209931, 26608892, 8778706, 4027465074) := by decide +kernel
private theorem hst_Hi_10_5_8_3 : statsWU 208 59 28 = (166576, 19708864, 6373214, 2792049936) := by decide +kernel
private theorem hst_Hi_10_5_8_4 : statsWU 202 53 24 = (132375, 15076250, 4542350, 2069061500) := by decide +kernel
private theorem hst_Hi_10_5_8_8 : statsWU 187 48 20 = (99876, 10504438, 3078264, 1333965374) := by decide +kernel
private def ivs_Hi_10_5_8 : List AQInterval := [⟨0,192,3,1025458,1450422,2900394310,2659167582,0⟩,⟨8,159,2,1450423,1841500,496299361,416514271,0⟩,⟨4,174,2,1841501,2244963,8954743845,8850680220,0⟩,⟨4,179,2,2244964,2657109,2461241766,2358071391,0⟩,⟨3,188,2,2657110,3064768,10982685770,10855029626,0⟩,⟨0,203,2,3064769,3614390,13577617291,13422088174,0⟩,⟨0,170,0,3614391,4770000,0,0,0⟩]
private def mask_Hi_10_5_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209931, 26608892, 8778706, 4027465074)
  | 3 => (166576, 19708864, 6373214, 2792049936)
  | 4 => (132375, 15076250, 4542350, 2069061500)
  | 8 => (99876, 10504438, 3078264, 1333965374)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_8 : checkProfileFor 0 true 8 10 5 ivs_Hi_10_5_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_8) (mask := mask_Hi_10_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_8_4.symm | inr hi => subst hi; exact hst_Hi_10_5_8_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_9_0 : statsWU 221 65 28 = (208829, 26364248, 8731523, 3973154106) := by decide +kernel
private theorem hst_Hi_10_5_9_3 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) := by decide +kernel
private theorem hst_Hi_10_5_9_4 : statsWU 201 53 24 = (131625, 14924750, 4516075, 2038458500) := by decide +kernel
private theorem hst_Hi_10_5_9_8 : statsWU 186 48 20 = (99267, 10390555, 3059098, 1312669253) := by decide +kernel
private def ivs_Hi_10_5_9 : List AQInterval := [⟨0,194,3,1156529,1508166,0,0,0⟩,⟨8,160,2,1508167,1895692,608797609,528287200,0⟩,⟨4,175,2,1895693,2303094,9211241766,9106284891,0⟩,⟨4,180,2,2303095,2705139,2726739693,2622676068,0⟩,⟨3,188,2,2705140,3118132,5846690698,5722350298,0⟩,⟨0,203,2,3118133,3593676,13577617291,13422088174,0⟩,⟨0,169,0,3593677,4770000,0,0,0⟩]
private def mask_Hi_10_5_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208829, 26364248, 8731523, 3973154106)
  | 3 => (165648, 19515840, 6336906, 2751900944)
  | 4 => (131625, 14924750, 4516075, 2038458500)
  | 8 => (99267, 10390555, 3059098, 1312669253)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_9 : checkProfileFor 0 true 9 10 5 ivs_Hi_10_5_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_9) (mask := mask_Hi_10_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_9_4.symm | inr hi => subst hi; exact hst_Hi_10_5_9_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_10_0 : statsWU 220 65 28 = (207727, 26120706, 8684340, 3919331324) := by decide +kernel
private theorem hst_Hi_10_5_10_3 : statsWU 206 59 28 = (164720, 19323744, 6300598, 2712137072) := by decide +kernel
private theorem hst_Hi_10_5_10_4 : statsWU 200 53 24 = (130875, 14774000, 4489800, 2008157750) := by decide +kernel
private theorem hst_Hi_10_5_10_8 : statsWU 185 48 20 = (98658, 10277281, 3039932, 1291600289) := by decide +kernel
private def ivs_Hi_10_5_10 : List AQInterval := [⟨0,196,3,1287600,1504300,0,0,0⟩,⟨8,160,2,1504301,1890580,608797609,528287200,0⟩,⟨4,175,2,1890581,2297062,9211241766,9106284891,0⟩,⟨4,180,2,2297063,2698978,2726739693,2622676068,0⟩,⟨3,188,2,2698979,3110093,5846690698,5722350298,0⟩,⟨0,203,2,3110094,3583293,13577617291,13422088174,0⟩,⟨0,208,2,3583294,4016733,4345114442,4190897807,0⟩,⟨0,170,0,4016734,4770000,0,0,0⟩]
private def mask_Hi_10_5_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207727, 26120706, 8684340, 3919331324)
  | 3 => (164720, 19323744, 6300598, 2712137072)
  | 4 => (130875, 14774000, 4489800, 2008157750)
  | 8 => (98658, 10277281, 3039932, 1291600289)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_10 : checkProfileFor 0 true 10 10 5 ivs_Hi_10_5_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_10) (mask := mask_Hi_10_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_10_4.symm | inr hi => subst hi; exact hst_Hi_10_5_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_11_0 : statsWU 219 65 28 = (206625, 25878266, 8637157, 3865994524) := by decide +kernel
private theorem hst_Hi_10_5_11_3 : statsWU 205 59 28 = (163792, 19132576, 6264290, 2672756464) := by decide +kernel
private theorem hst_Hi_10_5_11_4 : statsWU 199 53 24 = (130125, 14624000, 4463525, 1978157750) := by decide +kernel
private theorem hst_Hi_10_5_11_8 : statsWU 184 48 20 = (98049, 10164616, 3020766, 1270757264) := by decide +kernel
private def ivs_Hi_10_5_11 : List AQInterval := [⟨8,161,2,1418671,1878524,3721292386,3637884671,0⟩,⟨4,175,2,1878525,2290647,9211241766,9106284891,0⟩,⟨4,179,2,2290648,2638459,2461241766,2358071391,0⟩,⟨3,188,2,2638460,3041615,10982685770,10855029626,0⟩,⟨0,202,2,3041616,3439848,19222114442,19063960361,0⟩,⟨0,207,2,3439849,3950979,3659617291,3506713138,0⟩,⟨0,169,0,3950980,4770000,0,0,0⟩]
private def mask_Hi_10_5_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206625, 25878266, 8637157, 3865994524)
  | 3 => (163792, 19132576, 6264290, 2672756464)
  | 4 => (130125, 14624000, 4463525, 1978157750)
  | 8 => (98049, 10164616, 3020766, 1270757264)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_11 : checkProfileFor 0 true 11 10 5 ivs_Hi_10_5_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_11) (mask := mask_Hi_10_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_11_4.symm | inr hi => subst hi; exact hst_Hi_10_5_11_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_12_0 : statsWU 218 65 28 = (205523, 25636928, 8589974, 3813141502) := by decide +kernel
private theorem hst_Hi_10_5_12_3 : statsWU 204 59 28 = (162864, 18942336, 6227982, 2633757264) := by decide +kernel
private theorem hst_Hi_10_5_12_4 : statsWU 198 53 24 = (129375, 14474750, 4437250, 1948457000) := by decide +kernel
private theorem hst_Hi_10_5_12_8 : statsWU 183 48 20 = (97440, 10052560, 3001600, 1250138960) := by decide +kernel
private def ivs_Hi_10_5_12 : List AQInterval := [⟨8,163,2,1549742,2027123,980792386,898109990,0⟩,⟨4,177,2,2027124,2462261,5836241766,5732178141,0⟩,⟨4,181,2,2462262,2779842,0,0,0⟩,⟨3,189,2,2779843,3159065,6320688230,6195242582,0⟩,⟨0,203,2,3159066,3566513,13577617291,13422088174,0⟩,⟨0,208,2,3566514,4001448,4345114442,4190897807,0⟩,⟨0,168,0,4001449,4770000,0,0,0⟩]
private def mask_Hi_10_5_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205523, 25636928, 8589974, 3813141502)
  | 3 => (162864, 18942336, 6227982, 2633757264)
  | 4 => (129375, 14474750, 4437250, 1948457000)
  | 8 => (97440, 10052560, 3001600, 1250138960)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_12 : checkProfileFor 0 true 12 10 5 ivs_Hi_10_5_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_12) (mask := mask_Hi_10_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_12_4.symm | inr hi => subst hi; exact hst_Hi_10_5_12_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_13_0 : statsWU 217 65 28 = (204421, 25396692, 8542791, 3760770054) := by decide +kernel
private theorem hst_Hi_10_5_13_3 : statsWU 203 59 28 = (161936, 18753024, 6191674, 2595137616) := by decide +kernel
private theorem hst_Hi_10_5_13_4 : statsWU 197 53 24 = (128625, 14326250, 4410975, 1919054000) := by decide +kernel
private theorem hst_Hi_10_5_13_8 : statsWU 182 48 20 = (96831, 9941113, 2982434, 1229744159) := by decide +kernel
private def ivs_Hi_10_5_13 : List AQInterval := [⟨8,164,2,1680813,2081561,0,0,0⟩,⟨4,177,2,2081562,2456338,5836241766,5732178141,0⟩,⟨4,181,2,2456339,2773403,0,0,0⟩,⟨3,189,2,2773404,3151462,6320688230,6195242582,0⟩,⟨0,203,2,3151463,3558276,13577617291,13422088174,0⟩,⟨0,208,2,3558277,3993939,4345114442,4190897807,0⟩,⟨0,213,2,3993940,4328850,0,0,0⟩,⟨0,169,0,4328851,4770000,0,0,0⟩]
private def mask_Hi_10_5_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_10_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204421, 25396692, 8542791, 3760770054)
  | 3 => (161936, 18753024, 6191674, 2595137616)
  | 4 => (128625, 14326250, 4410975, 1919054000)
  | 8 => (96831, 9941113, 2982434, 1229744159)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_13 : checkProfileFor 0 true 13 10 5 ivs_Hi_10_5_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_13) (mask := mask_Hi_10_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_13_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_13_4.symm | inr hi => subst hi; exact hst_Hi_10_5_13_8.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_14_0 : statsWU 216 65 28 = (203319, 25157558, 8495608, 3708877976) := by decide +kernel
private theorem hst_Hi_10_5_14_3 : statsWU 202 59 28 = (161008, 18564640, 6155366, 2556895664) := by decide +kernel
private theorem hst_Hi_10_5_14_4 : statsWU 196 53 24 = (127875, 14178500, 4384700, 1889947250) := by decide +kernel
private def ivs_Hi_10_5_14 : List AQInterval := [⟨4,176,2,1811884,2331092,9470739693,9364891156,0⟩,⟨4,180,2,2331093,2708538,0,0,0⟩,⟨3,188,2,2708539,3079015,5846690698,5722350298,0⟩,⟨0,203,2,3079016,3550140,13577617291,13422088174,0⟩,⟨0,208,2,3550141,3986519,4345114442,4190897807,0⟩,⟨0,213,2,3986520,4321362,0,0,0⟩,⟨0,168,0,4321363,4770000,0,0,0⟩]
private def mask_Hi_10_5_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203319, 25157558, 8495608, 3708877976)
  | 3 => (161008, 18564640, 6155366, 2556895664)
  | 4 => (127875, 14178500, 4384700, 1889947250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_14 : checkProfileFor 0 true 14 10 5 ivs_Hi_10_5_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_14) (mask := mask_Hi_10_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Hi_10_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_14_3.symm | inr hi => subst hi; exact hst_Hi_10_5_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_15_0 : statsWU 215 65 28 = (202217, 24919526, 8448425, 3657463064) := by decide +kernel
private theorem hst_Hi_10_5_15_3 : statsWU 201 59 28 = (160080, 18377184, 6119058, 2519029552) := by decide +kernel
private theorem hst_Hi_10_5_15_4 : statsWU 195 53 24 = (127125, 14031500, 4358425, 1861135250) := by decide +kernel
private def ivs_Hi_10_5_15 : List AQInterval := [⟨4,178,2,1942955,2428096,9983735566,9876112836,0⟩,⟨4,181,2,2428097,2760842,0,0,0⟩,⟨3,189,2,2760843,3136388,6319188230,6193742979,0⟩,⟨0,203,2,3136389,3541602,13576117291,13420588571,0⟩,⟨0,208,2,3541603,3979189,4345114442,4190897807,0⟩,⟨0,213,2,3979190,4313318,0,0,0⟩,⟨0,192,1,4313319,4770000,81004309359,80907185691,0⟩]
private def mask_Hi_10_5_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202217, 24919526, 8448425, 3657463064)
  | 3 => (160080, 18377184, 6119058, 2519029552)
  | 4 => (127125, 14031500, 4358425, 1861135250)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_15 : checkProfileFor 0 true 15 10 5 ivs_Hi_10_5_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_15) (mask := mask_Hi_10_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Hi_10_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_15_3.symm | inr hi => subst hi; exact hst_Hi_10_5_15_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_16_0 : statsWU 214 65 28 = (201115, 24682596, 8401242, 3606523114) := by decide +kernel
private theorem hst_Hi_10_5_16_3 : statsWU 200 59 28 = (159152, 18190656, 6082750, 2481537424) := by decide +kernel
private theorem hst_Hi_10_5_16_4 : statsWU 194 53 24 = (126375, 13885250, 4332150, 1832616500) := by decide +kernel
private def ivs_Hi_10_5_16 : List AQInterval := [⟨4,179,2,2074026,2545988,6346237626,6240395441,0⟩,⟨4,183,2,2545989,2859425,0,0,0⟩,⟨3,190,2,2859426,3187914,6791685770,6665138844,0⟩,⟨0,204,2,3187915,3596146,14248114442,14091276813,0⟩,⟨0,209,2,3596147,4076243,0,0,0⟩,⟨0,214,2,4076244,4353250,0,0,0⟩,⟨0,218,2,4353251,4506829,0,0,0⟩,⟨0,193,1,4506830,4770000,77698309359,77602060679,0⟩]
private def mask_Hi_10_5_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_10_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201115, 24682596, 8401242, 3606523114)
  | 3 => (159152, 18190656, 6082750, 2481537424)
  | 4 => (126375, 13885250, 4332150, 1832616500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_16 : checkProfileFor 0 true 16 10 5 ivs_Hi_10_5_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_16) (mask := mask_Hi_10_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Hi_10_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_16_3.symm | inr hi => subst hi; exact hst_Hi_10_5_16_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_17_0 : statsWU 213 65 28 = (200013, 24446768, 8354059, 3556055922) := by decide +kernel
private theorem hst_Hi_10_5_17_1 : statsWU 183 63 28 = (159210, 16982400, 6439160, 2134103910) := by decide +kernel
private theorem hst_Hi_10_5_17_3 : statsWU 199 59 28 = (158224, 18005056, 6046442, 2444417424) := by decide +kernel
private theorem hst_Hi_10_5_17_4 : statsWU 193 53 24 = (125625, 13739750, 4305875, 1804389500) := by decide +kernel
private def ivs_Hi_10_5_17 : List AQInterval := [⟨4,181,2,2205097,2705240,2971237626,2866288691,0⟩,⟨3,188,2,2705241,3053993,5840690698,5716351886,0⟩,⟨3,192,2,3053994,3383884,0,0,0⟩,⟨0,206,2,3383885,3779393,9289114442,9133589295,0⟩,⟨0,211,2,3779394,4192777,0,0,0⟩,⟨0,216,2,4192778,4429918,0,0,0⟩,⟨0,219,2,4429919,4519493,0,0,0⟩,⟨1,172,1,4519494,4770000,51589346474,51514742631,0⟩]
private def mask_Hi_10_5_17 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_10_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200013, 24446768, 8354059, 3556055922)
  | 1 => (159210, 16982400, 6439160, 2134103910)
  | 3 => (158224, 18005056, 6046442, 2444417424)
  | 4 => (125625, 13739750, 4305875, 1804389500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_17 : checkProfileFor 0 true 17 10 5 ivs_Hi_10_5_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_17) (mask := mask_Hi_10_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_259.symm)
    (by intro i hi; unfold mask_Hi_10_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_17_3.symm | inr hi => subst hi; exact hst_Hi_10_5_17_4.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_18_0 : statsWU 212 65 28 = (198911, 24212042, 8306876, 3506059284) := by decide +kernel
private theorem hst_Hi_10_5_18_3 : statsWU 198 59 28 = (157296, 17820384, 6010134, 2407667696) := by decide +kernel
private theorem hst_Hi_10_5_18_4 : statsWU 192 53 24 = (124875, 13595000, 4279600, 1776452750) := by decide +kernel
private theorem hst_Hi_10_5_18_14 : statsWU 162 48 20 = (84651, 7840063, 2599114, 866908049) := by decide +kernel
private def ivs_Hi_10_5_18 : List AQInterval := [⟨4,182,2,2336168,2797063,0,0,0⟩,⟨3,189,2,2797064,3112365,6290688230,6165250522,0⟩,⟨0,203,2,3112366,3515488,13547617291,13392096114,0⟩,⟨0,208,2,3515489,3955761,4330114442,4175901777,0⟩,⟨0,213,2,3955762,4289738,0,0,0⟩,⟨0,217,2,4289739,4456340,0,0,0⟩,⟨0,219,2,4456341,4507351,0,0,0⟩,⟨14,156,1,4507352,4770000,13729409886,13690000887,0⟩]
private def mask_Hi_10_5_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_10_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198911, 24212042, 8306876, 3506059284)
  | 3 => (157296, 17820384, 6010134, 2407667696)
  | 4 => (124875, 13595000, 4279600, 1776452750)
  | 14 => (84651, 7840063, 2599114, 866908049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_18 : checkProfileFor 0 true 18 10 5 ivs_Hi_10_5_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_18) (mask := mask_Hi_10_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_18_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_18_4.symm | inr hi => subst hi; exact hst_Hi_10_5_18_14.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_19_0 : statsWU 211 65 28 = (197809, 23978418, 8259693, 3456530996) := by decide +kernel
private theorem hst_Hi_10_5_19_3 : statsWU 197 59 28 = (156368, 17636640, 5973826, 2371286384) := by decide +kernel
private theorem hst_Hi_10_5_19_4 : statsWU 191 53 24 = (124125, 13451000, 4253325, 1748804750) := by decide +kernel
private theorem hst_Hi_10_5_19_14 : statsWU 161 48 20 = (84042, 7741405, 2579948, 850925453) := by decide +kernel
private def ivs_Hi_10_5_19 : List AQInterval := [⟨4,184,2,2467239,2883221,0,0,0⟩,⟨3,190,2,2883222,3222042,1655690698,1532459516,0⟩,⟨0,204,2,3222043,3571195,14179114442,14022295075,0⟩,⟨0,208,2,3571196,3948188,4315114442,4160905747,0⟩,⟨0,213,2,3948189,4282032,0,0,0⟩,⟨0,217,2,4282033,4446191,0,0,0⟩,⟨0,219,2,4446192,4494419,0,0,0⟩,⟨14,156,1,4494420,4770000,13729409886,13690000887,0⟩]
private def mask_Hi_10_5_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Hi_10_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (197809, 23978418, 8259693, 3456530996)
  | 3 => (156368, 17636640, 5973826, 2371286384)
  | 4 => (124125, 13451000, 4253325, 1748804750)
  | 14 => (84042, 7741405, 2579948, 850925453)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_19 : checkProfileFor 0 true 19 10 5 ivs_Hi_10_5_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_19) (mask := mask_Hi_10_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => subst hi; exact hyWU_283.symm)
    (by intro i hi; unfold mask_Hi_10_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_19_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_19_4.symm | inr hi => subst hi; exact hst_Hi_10_5_19_14.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_20_4 : statsWU 190 53 24 = (123375, 13307750, 4227050, 1721444000) := by decide +kernel
private theorem hst_Hi_10_5_20_6 : statsWU 235 72 33 = (272000, 36699940, 12658880, 5889551740) := by decide +kernel
private theorem hst_Hi_10_5_20_10 : statsWU 226 62 29 = (199920, 25602425, 8040750, 3935797925) := by decide +kernel
private theorem hst_Hi_10_5_20_16 : statsWU 226 63 29 = (205275, 26336275, 8378115, 4050783275) := by decide +kernel
private theorem hst_Hi_10_5_20_17 : statsWU 226 66 29 = (221160, 28528975, 9410580, 4395290615) := by decide +kernel
private def ivs_Hi_10_5_20 : List AQInterval := [⟨4,185,2,2598310,2912942,0,0,0⟩,⟨10,212,2,2912943,3318242,18290608274,18130252034,0⟩,⟨16,217,2,3318243,3763648,11911096866,11747900091,0⟩,⟨17,222,2,3763649,4263679,2566074211,2396356711,0⟩,⟨6,234,2,4263680,4770000,12650486195,12443157312,0⟩]
private def mask_Hi_10_5_20 (i : Nat) : Bool := (i == 4) || ((i == 6) || ((i == 10) || ((i == 16) || ((i == 17)))))
private def pSt_Hi_10_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (123375, 13307750, 4227050, 1721444000)
  | 6 => (272000, 36699940, 12658880, 5889551740)
  | 10 => (199920, 25602425, 8040750, 3935797925)
  | 16 => (205275, 26336275, 8378115, 4050783275)
  | 17 => (221160, 28528975, 9410580, 4395290615)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_20 : checkProfileFor 0 true 20 10 5 ivs_Hi_10_5_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_20) (mask := mask_Hi_10_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_259.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_20_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_20_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_20_16.symm | inr hi => subst hi; exact hst_Hi_10_5_20_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_21_3 : statsWU 195 59 28 = (154512, 17271936, 5901210, 2299621584) := by decide +kernel
private theorem hst_Hi_10_5_21_6 : statsWU 234 72 33 = (270640, 36380340, 12594025, 5814445740) := by decide +kernel
private theorem hst_Hi_10_5_21_10 : statsWU 225 62 29 = (198900, 25371905, 7998835, 3883700405) := by decide +kernel
private theorem hst_Hi_10_5_21_17 : statsWU 225 66 29 = (220020, 28271335, 9360925, 4337063975) := by decide +kernel
private def ivs_Hi_10_5_21 : List AQInterval := [⟨3,191,2,2729381,3205077,7058683319,6931092680,0⟩,⟨10,215,2,3205078,3566696,14219605560,14059249320,0⟩,⟨17,219,2,3566697,3952826,13495071241,13321282109,0⟩,⟨6,230,2,3952827,4470278,16850493075,16644783952,0⟩,⟨6,236,2,4470279,4770000,6530486195,6324777072,0⟩]
private def mask_Hi_10_5_21 (i : Nat) : Bool := (i == 3) || ((i == 6) || ((i == 10) || ((i == 17))))
private def pSt_Hi_10_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (154512, 17271936, 5901210, 2299621584)
  | 6 => (270640, 36380340, 12594025, 5814445740)
  | 10 => (198900, 25371905, 7998835, 3883700405)
  | 17 => (220020, 28271335, 9360925, 4337063975)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_21 : checkProfileFor 0 true 21 10 5 ivs_Hi_10_5_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_21) (mask := mask_Hi_10_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_21_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_21_10.symm | inr hi => subst hi; exact hst_Hi_10_5_21_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_22_6 : statsWU 233 72 33 = (269280, 36062100, 12529170, 5739977580) := by decide +kernel
private theorem hst_Hi_10_5_22_10 : statsWU 224 62 29 = (197880, 25142405, 7956920, 3832062905) := by decide +kernel
private theorem hst_Hi_10_5_22_17 : statsWU 224 66 29 = (218880, 28014835, 9311270, 4279351475) := by decide +kernel
private def ivs_Hi_10_5_22 : List AQInterval := [⟨10,212,2,2860452,3231664,23896102851,23732110091,0⟩,⟨10,216,2,3231665,3680874,9110608274,8952681674,0⟩,⟨17,221,2,3680875,4129809,8365071241,8192639849,0⟩,⟨6,232,2,4129810,4655617,10730493075,10526403712,0⟩,⟨6,238,2,4655618,4770000,410486195,206396832,0⟩]
private def mask_Hi_10_5_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_10_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269280, 36062100, 12529170, 5739977580)
  | 10 => (197880, 25142405, 7956920, 3832062905)
  | 17 => (218880, 28014835, 9311270, 4279351475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_22 : checkProfileFor 0 true 22 10 5 ivs_Hi_10_5_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_22) (mask := mask_Hi_10_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_22_10.symm | inr hi => subst hi; exact hst_Hi_10_5_22_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_23_6 : statsWU 232 72 33 = (267920, 35745220, 12464315, 5666144540) := by decide +kernel
private theorem hst_Hi_10_5_23_10 : statsWU 223 62 29 = (196860, 24913925, 7915005, 3780883385) := by decide +kernel
private theorem hst_Hi_10_5_23_16 : statsWU 223 63 29 = (202125, 25627525, 8246700, 3891312425) := by decide +kernel
private theorem hst_Hi_10_5_23_17 : statsWU 223 66 29 = (217740, 27759475, 9261615, 4222150835) := by decide +kernel
private def ivs_Hi_10_5_23 : List AQInterval := [⟨10,214,2,2991523,3421595,19306102851,19143324911,0⟩,⟨16,218,2,3421596,3861264,6629599645,6468903970,0⟩,⟨17,223,2,3861265,4300868,3235071241,3063997589,0⟩,⟨6,234,2,4300869,4770000,12621986195,12414664855,0⟩]
private def mask_Hi_10_5_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16) || ((i == 17))))
private def pSt_Hi_10_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267920, 35745220, 12464315, 5666144540)
  | 10 => (196860, 24913925, 7915005, 3780883385)
  | 16 => (202125, 25627525, 8246700, 3891312425)
  | 17 => (217740, 27759475, 9261615, 4222150835)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_23 : checkProfileFor 0 true 23 10 5 ivs_Hi_10_5_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_23) (mask := mask_Hi_10_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_23_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_23_16.symm | inr hi => subst hi; exact hst_Hi_10_5_23_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_24_6 : statsWU 231 72 33 = (266560, 35429700, 12399460, 5592943900) := by decide +kernel
private theorem hst_Hi_10_5_24_10 : statsWU 222 62 29 = (195840, 24686465, 7873090, 3730159805) := by decide +kernel
private theorem hst_Hi_10_5_24_15 : statsWU 222 65 29 = (211455, 26802800, 8872390, 4056749930) := by decide +kernel
private def ivs_Hi_10_5_24 : List AQInterval := [⟨10,216,2,3122594,3602916,14716102851,14554539731,0⟩,⟨15,220,2,3602917,4048273,5780582613,5613349936,0⟩,⟨6,231,2,4048274,4511679,17751989630,17544674245,0⟩,⟨6,237,2,4511680,4770000,0,0,0⟩]
private def mask_Hi_10_5_24 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Hi_10_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (266560, 35429700, 12399460, 5592943900)
  | 10 => (195840, 24686465, 7873090, 3730159805)
  | 15 => (211455, 26802800, 8872390, 4056749930)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_24 : checkProfileFor 0 true 24 10 5 ivs_Hi_10_5_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_24) (mask := mask_Hi_10_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_10_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_24_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_24_10.symm | inr hi => subst hi; exact hst_Hi_10_5_24_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_25_6 : statsWU 230 72 33 = (265200, 35115540, 12334605, 5520372940) := by decide +kernel
private theorem hst_Hi_10_5_25_10 : statsWU 221 62 29 = (194820, 24460025, 7831175, 3679890125) := by decide +kernel
private theorem hst_Hi_10_5_25_17 : statsWU 221 66 29 = (215460, 27252175, 9162305, 4109276015) := by decide +kernel
private def ivs_Hi_10_5_25 : List AQInterval := [⟨10,217,2,3253665,3720815,9614605560,9455468110,0⟩,⟨17,221,2,3720816,4107824,8318571241,8146152156,0⟩,⟨6,232,2,4107825,4565278,18645986195,18437070503,0⟩,⟨6,237,2,4565279,4770000,0,0,0⟩]
private def mask_Hi_10_5_25 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 17)))
private def pSt_Hi_10_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265200, 35115540, 12334605, 5520372940)
  | 10 => (194820, 24460025, 7831175, 3679890125)
  | 17 => (215460, 27252175, 9162305, 4109276015)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_25 : checkProfileFor 0 true 25 10 5 ivs_Hi_10_5_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_25) (mask := mask_Hi_10_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_206.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_25_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_25_10.symm | inr hi => subst hi; exact hst_Hi_10_5_25_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_26_6 : statsWU 229 72 33 = (263840, 34802740, 12269750, 5448428940) := by decide +kernel
private theorem hst_Hi_10_5_26_16 : statsWU 220 63 29 = (198975, 24928225, 8115285, 3736065725) := by decide +kernel
private theorem hst_Hi_10_5_26_17 : statsWU 220 66 29 = (214320, 27000235, 9112650, 4053597275) := by decide +kernel
private def ivs_Hi_10_5_26 : List AQInterval := [⟨16,218,2,3384736,3777195,12392594093,12228169000,0⟩,⟨17,222,2,3777196,4219741,2536074211,2366364651,0⟩,⟨6,233,2,4219742,4689567,11600489630,11394802342,0⟩,⟨6,239,2,4689568,4770000,0,0,0⟩]
private def mask_Hi_10_5_26 (i : Nat) : Bool := (i == 6) || ((i == 16) || ((i == 17)))
private def pSt_Hi_10_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263840, 34802740, 12269750, 5448428940)
  | 16 => (198975, 24928225, 8115285, 3736065725)
  | 17 => (214320, 27000235, 9112650, 4053597275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_26 : checkProfileFor 0 true 26 10 5 ivs_Hi_10_5_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_26) (mask := mask_Hi_10_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_199.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_26_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_10_5_26_16.symm | inr hi => subst hi; exact hst_Hi_10_5_26_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_27_6 : statsWU 228 72 33 = (262480, 34491300, 12204895, 5377109180) := by decide +kernel
private theorem hst_Hi_10_5_27_15 : statsWU 219 65 29 = (208125, 26066870, 8729365, 3894107180) := by decide +kernel
private def ivs_Hi_10_5_27 : List AQInterval := [⟨15,220,2,3515807,3962725,11881076806,11709924151,0⟩,⟨6,230,2,3962726,4421530,16725993075,16520316903,0⟩,⟨6,236,2,4421531,4770000,6405986195,6200310023,0⟩]
private def mask_Hi_10_5_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Hi_10_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (262480, 34491300, 12204895, 5377109180)
  | 15 => (208125, 26066870, 8729365, 3894107180)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_27 : checkProfileFor 0 true 27 10 5 ivs_Hi_10_5_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_27) (mask := mask_Hi_10_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_187.symm)
    (by intro i hi; unfold mask_Hi_10_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_27_6.symm | inr hi => subst hi; exact hst_Hi_10_5_27_15.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_28_6 : statsWU 227 72 33 = (261120, 34181220, 12140040, 5306410940) := by decide +kernel
private theorem hst_Hi_10_5_28_17 : statsWU 218 66 29 = (212040, 26499775, 9013340, 3943745735) := by decide +kernel
private def ivs_Hi_10_5_28 : List AQInterval := [⟨17,222,2,3646878,4143053,8810568279,8636843064,0⟩,⟨6,232,2,4143054,4609517,10605993075,10401936663,0⟩,⟨6,238,2,4609518,4770000,285986195,81929783,0⟩]
private def mask_Hi_10_5_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_10_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261120, 34181220, 12140040, 5306410940)
  | 17 => (212040, 26499775, 9013340, 3943745735)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_28 : checkProfileFor 0 true 28 10 5 ivs_Hi_10_5_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_28) (mask := mask_Hi_10_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_28_6.symm | inr hi => subst hi; exact hst_Hi_10_5_28_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_29_6 : statsWU 226 72 33 = (259760, 33872500, 12075185, 5236331500) := by decide +kernel
private theorem hst_Hi_10_5_29_17 : statsWU 217 66 29 = (210900, 26251255, 8963685, 3889568375) := by decide +kernel
private def ivs_Hi_10_5_29 : List AQInterval := [⟨17,223,2,3777949,4258009,3061071241,2890043641,0⟩,⟨6,234,2,4258010,4727293,12321986195,12114744255,0⟩,⟨6,239,2,4727294,4770000,0,0,0⟩]
private def mask_Hi_10_5_29 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_10_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259760, 33872500, 12075185, 5236331500)
  | 17 => (210900, 26251255, 8963685, 3889568375)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_29 : checkProfileFor 0 true 29 10 5 ivs_Hi_10_5_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_29) (mask := mask_Hi_10_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_29_6.symm | inr hi => subst hi; exact hst_Hi_10_5_29_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_30_6 : statsWU 225 72 33 = (258400, 33565140, 12010330, 5166868140) := by decide +kernel
private theorem hst_Hi_10_5_30_17 : statsWU 216 66 29 = (209760, 26003875, 8914030, 3835886915) := by decide +kernel
private def ivs_Hi_10_5_30 : List AQInterval := [⟨17,225,2,3909020,4354877,4198065325,4024388147,0⟩,⟨6,235,2,4354878,4770000,5316989630,5112965375,0⟩]
private def mask_Hi_10_5_30 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Hi_10_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258400, 33565140, 12010330, 5166868140)
  | 17 => (209760, 26003875, 8914030, 3835886915)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_30 : checkProfileFor 0 true 30 10 5 ivs_Hi_10_5_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_30) (mask := mask_Hi_10_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_10_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_10_5_30_6.symm | inr hi => subst hi; exact hst_Hi_10_5_30_17.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_31_6 : statsWU 224 72 33 = (257040, 33259140, 11945475, 5098018140) := by decide +kernel
private def ivs_Hi_10_5_31 : List AQInterval := [⟨6,232,2,4040091,4520558,18089486195,17880717790,0⟩,⟨6,237,2,4520559,4770000,0,0,0⟩]
private def mask_Hi_10_5_31 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257040, 33259140, 11945475, 5098018140)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_31 : checkProfileFor 0 true 31 10 5 ivs_Hi_10_5_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_31) (mask := mask_Hi_10_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_10_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_5_31_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_32_6 : statsWU 223 72 33 = (255680, 32954500, 11880620, 5029778780) := by decide +kernel
private def ivs_Hi_10_5_32 : List AQInterval := [⟨6,234,2,4171162,4706161,11969486195,11762337550,0⟩,⟨6,239,2,4706162,4770000,0,0,0⟩]
private def mask_Hi_10_5_32 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255680, 32954500, 11880620, 5029778780)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_32 : checkProfileFor 0 true 32 10 5 ivs_Hi_10_5_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_32) (mask := mask_Hi_10_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_10_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_5_32_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_33_6 : statsWU 222 72 33 = (254320, 32651220, 11815765, 4962147340) := by decide +kernel
private def ivs_Hi_10_5_33 : List AQInterval := [⟨6,236,2,4302233,4770000,5849486195,5643957310,0⟩]
private def mask_Hi_10_5_33 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254320, 32651220, 11815765, 4962147340)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_33 : checkProfileFor 0 true 33 10 5 ivs_Hi_10_5_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_33) (mask := mask_Hi_10_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_10_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_5_33_6.symm)
    (by decide +kernel)

private theorem hst_Hi_10_5_34_6 : statsWU 221 72 33 = (252960, 32349300, 11750910, 4895121100) := by decide +kernel
private def ivs_Hi_10_5_34 : List AQInterval := [⟨6,237,2,4433304,4770000,6494482770,6287423450,0⟩]
private def mask_Hi_10_5_34 (i : Nat) : Bool := (i == 6)
private def pSt_Hi_10_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252960, 32349300, 11750910, 4895121100)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_10_5_34 : checkProfileFor 0 true 34 10 5 ivs_Hi_10_5_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_10_5) (ySt := yStLit) (pSt := pSt_Hi_10_5_34) (mask := mask_Hi_10_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Hi_10_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_10_5_34_6.symm)
    (by decide +kernel)

theorem groupHi_10_5_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 10 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_Hi_10_5_5, hpr_Hi_10_5_5⟩
  | 6 => exact ⟨ivs_Hi_10_5_6, hpr_Hi_10_5_6⟩
  | 7 => exact ⟨ivs_Hi_10_5_7, hpr_Hi_10_5_7⟩
  | 8 => exact ⟨ivs_Hi_10_5_8, hpr_Hi_10_5_8⟩
  | 9 => exact ⟨ivs_Hi_10_5_9, hpr_Hi_10_5_9⟩
  | 10 => exact ⟨ivs_Hi_10_5_10, hpr_Hi_10_5_10⟩
  | 11 => exact ⟨ivs_Hi_10_5_11, hpr_Hi_10_5_11⟩
  | 12 => exact ⟨ivs_Hi_10_5_12, hpr_Hi_10_5_12⟩
  | 13 => exact ⟨ivs_Hi_10_5_13, hpr_Hi_10_5_13⟩
  | 14 => exact ⟨ivs_Hi_10_5_14, hpr_Hi_10_5_14⟩
  | 15 => exact ⟨ivs_Hi_10_5_15, hpr_Hi_10_5_15⟩
  | 16 => exact ⟨ivs_Hi_10_5_16, hpr_Hi_10_5_16⟩
  | 17 => exact ⟨ivs_Hi_10_5_17, hpr_Hi_10_5_17⟩
  | 18 => exact ⟨ivs_Hi_10_5_18, hpr_Hi_10_5_18⟩
  | 19 => exact ⟨ivs_Hi_10_5_19, hpr_Hi_10_5_19⟩
  | 20 => exact ⟨ivs_Hi_10_5_20, hpr_Hi_10_5_20⟩
  | 21 => exact ⟨ivs_Hi_10_5_21, hpr_Hi_10_5_21⟩
  | 22 => exact ⟨ivs_Hi_10_5_22, hpr_Hi_10_5_22⟩
  | 23 => exact ⟨ivs_Hi_10_5_23, hpr_Hi_10_5_23⟩
  | 24 => exact ⟨ivs_Hi_10_5_24, hpr_Hi_10_5_24⟩
  | 25 => exact ⟨ivs_Hi_10_5_25, hpr_Hi_10_5_25⟩
  | 26 => exact ⟨ivs_Hi_10_5_26, hpr_Hi_10_5_26⟩
  | 27 => exact ⟨ivs_Hi_10_5_27, hpr_Hi_10_5_27⟩
  | 28 => exact ⟨ivs_Hi_10_5_28, hpr_Hi_10_5_28⟩
  | 29 => exact ⟨ivs_Hi_10_5_29, hpr_Hi_10_5_29⟩
  | 30 => exact ⟨ivs_Hi_10_5_30, hpr_Hi_10_5_30⟩
  | 31 => exact ⟨ivs_Hi_10_5_31, hpr_Hi_10_5_31⟩
  | 32 => exact ⟨ivs_Hi_10_5_32, hpr_Hi_10_5_32⟩
  | 33 => exact ⟨ivs_Hi_10_5_33, hpr_Hi_10_5_33⟩
  | 34 => exact ⟨ivs_Hi_10_5_34, hpr_Hi_10_5_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
