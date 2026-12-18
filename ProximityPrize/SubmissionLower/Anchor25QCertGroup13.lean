import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB166, yT166)
  | 5 => (yB238, yT238)
  | 7 => (yB188, yT188)
  | 9 => (yB267, yT267)
  | 11 => (yB267, yT267)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_6_3_3_2 : statsWU 214 69 31 = (225264, 27856816, 10013920, 4080225344) := by decide +kernel
private theorem hst_Lo_6_3_3_5 : statsWU 207 57 26 = (155088, 18198576, 5722038, 2563176384) := by decide +kernel
private theorem hst_Lo_6_3_3_9 : statsWU 192 52 22 = (119071, 12934533, 3979207, 1689149049) := by decide +kernel
private def ivs_Lo_6_3_3 : List AQInterval := [⟨5,169,5,385557,587585,0,0,0⟩,⟨9,156,4,587586,748981,6283598726,6123669261,0⟩,⟨9,160,4,748982,898380,0,0,0⟩,⟨5,174,4,898381,1073815,15127491862,14924259622,0⟩,⟨5,178,4,1073816,1220268,17819475259,17609384447,0⟩,⟨5,181,4,1220269,1355900,0,0,0⟩,⟨5,184,4,1355901,1445505,0,0,0⟩,⟨9,167,3,1445506,1645003,27795700359,27673984129,0⟩,⟨2,160,0,1645004,3970000,0,0,0⟩]
private def mask_Lo_6_3_3 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (225264, 27856816, 10013920, 4080225344)
  | 5 => (155088, 18198576, 5722038, 2563176384)
  | 9 => (119071, 12934533, 3979207, 1689149049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_3 : checkProfileFor 2550 false 3 6 3 ivs_Lo_6_3_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_3) (mask := mask_Lo_6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_3_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_3_5.symm | inr hi => subst hi; exact hst_Lo_6_3_3_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_4_2 : statsWU 213 69 31 = (224016, 27589744, 9956976, 4023071936) := by decide +kernel
private theorem hst_Lo_6_3_4_5 : statsWU 206 57 26 = (154224, 18019728, 5689458, 2526154848) := by decide +kernel
private theorem hst_Lo_6_3_4_9 : statsWU 191 52 22 = (118358, 12797637, 3954850, 1662865017) := by decide +kernel
private def ivs_Lo_6_3_4 : List AQInterval := [⟨9,158,4,516628,773237,22139577884,21969800437,0⟩,⟨9,161,4,773238,928098,0,0,0⟩,⟨5,175,4,928099,1111837,15739487695,15534540415,0⟩,⟨5,179,4,1111838,1282504,0,0,0⟩,⟨5,183,4,1282505,1415606,0,0,0⟩,⟨5,186,4,1415607,1489312,0,0,0⟩,⟨9,168,3,1489313,1674128,28679697728,28556849254,0⟩,⟨2,197,4,1674129,1814828,18675284050,18389198307,0⟩,⟨2,160,0,1814829,3970000,0,0,0⟩]
private def mask_Lo_6_3_4 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (224016, 27589744, 9956976, 4023071936)
  | 5 => (154224, 18019728, 5689458, 2526154848)
  | 9 => (118358, 12797637, 3954850, 1662865017)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_4 : checkProfileFor 2550 false 4 6 3 ivs_Lo_6_3_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_4) (mask := mask_Lo_6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_4_5.symm | inr hi => subst hi; exact hst_Lo_6_3_4_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_5_2 : statsWU 212 69 31 = (222768, 27323920, 9900032, 3966451424) := by decide +kernel
private theorem hst_Lo_6_3_5_5 : statsWU 205 57 26 = (153360, 17841744, 5656878, 2489490144) := by decide +kernel
private theorem hst_Lo_6_3_5_9 : statsWU 190 52 22 = (117645, 12661454, 3930493, 1636854064) := by decide +kernel
private def ivs_Lo_6_3_5 : List AQInterval := [⟨9,161,4,647699,908599,7571581324,7404615431,0⟩,⟨5,174,4,908600,1069627,15127491862,14924259622,0⟩,⟨5,178,4,1069628,1216283,17751475259,17541391196,0⟩,⟨5,181,4,1216284,1351700,0,0,0⟩,⟨5,184,4,1351701,1440685,0,0,0⟩,⟨5,186,4,1440686,1486286,0,0,0⟩,⟨9,168,3,1486287,1668644,28679697728,28556849254,0⟩,⟨2,197,4,1668645,1811207,18483284050,18197217363,0⟩,⟨2,200,4,1811208,1950562,0,0,0⟩,⟨2,203,4,1950563,2067621,0,0,0⟩,⟨2,160,0,2067622,3970000,0,0,0⟩]
private def mask_Lo_6_3_5 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222768, 27323920, 9900032, 3966451424)
  | 5 => (153360, 17841744, 5656878, 2489490144)
  | 9 => (117645, 12661454, 3930493, 1636854064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_5 : checkProfileFor 2550 false 5 6 3 ivs_Lo_6_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_5) (mask := mask_Lo_6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_5_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_5_5.symm | inr hi => subst hi; exact hst_Lo_6_3_5_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_6_2 : statsWU 211 69 31 = (221520, 27059344, 9843088, 3910361312) := by decide +kernel
private theorem hst_Lo_6_3_6_5 : statsWU 204 57 26 = (152496, 17664624, 5624298, 2453180544) := by decide +kernel
private theorem hst_Lo_6_3_6_9 : statsWU 189 52 22 = (116932, 12525984, 3906136, 1611114764) := by decide +kernel
private def ivs_Lo_6_3_6 : List AQInterval := [⟨5,174,4,778770,1036438,34855475259,34643693624,0⟩,⟨5,177,4,1036439,1181113,17003479392,16795110369,0⟩,⟨5,181,4,1181114,1349613,0,0,0⟩,⟨5,184,4,1349614,1438285,0,0,0⟩,⟨5,186,4,1438286,1483268,0,0,0⟩,⟨9,168,3,1483269,1664834,28679697728,28556849254,0⟩,⟨9,171,3,1664835,1857302,17271697728,17149981498,0⟩,⟨2,201,4,1857303,1987211,0,0,0⟩,⟨2,204,4,1987212,2099192,0,0,0⟩,⟨2,194,3,2099193,2344060,119631460915,119405570694,0⟩,⟨2,160,0,2344061,3970000,0,0,0⟩]
private def mask_Lo_6_3_6 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221520, 27059344, 9843088, 3910361312)
  | 5 => (152496, 17664624, 5624298, 2453180544)
  | 9 => (116932, 12525984, 3906136, 1611114764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_6 : checkProfileFor 2550 false 6 6 3 ivs_Lo_6_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_6) (mask := mask_Lo_6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_6_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_6_5.symm | inr hi => subst hi; exact hst_Lo_6_3_6_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_7_2 : statsWU 210 69 31 = (220272, 26796016, 9786144, 3854799104) := by decide +kernel
private theorem hst_Lo_6_3_7_5 : statsWU 203 57 26 = (151632, 17488368, 5591718, 2417224320) := by decide +kernel
private theorem hst_Lo_6_3_7_9 : statsWU 188 52 22 = (116219, 12391227, 3881779, 1585645691) := by decide +kernel
private def ivs_Lo_6_3_7 : List AQInterval := [⟨5,177,4,909841,1179219,16931479392,16723117515,0⟩,⟨5,181,4,1179220,1347510,0,0,0⟩,⟨5,184,4,1347511,1435903,0,0,0⟩,⟨5,186,4,1435904,1480227,0,0,0⟩,⟨9,168,3,1480228,1661094,28679697728,28556849254,0⟩,⟨9,171,3,1661095,1854231,17271697728,17149981498,0⟩,⟨2,201,4,1854232,1983209,0,0,0⟩,⟨2,204,4,1983210,2094478,0,0,0⟩,⟨5,189,3,2094479,2279213,34139611095,33981827415,0⟩,⟨2,197,3,2279214,2527792,99663460915,99439552518,0⟩,⟨2,160,0,2527793,3970000,0,0,0⟩]
private def mask_Lo_6_3_7 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220272, 26796016, 9786144, 3854799104)
  | 5 => (151632, 17488368, 5591718, 2417224320)
  | 9 => (116219, 12391227, 3881779, 1585645691)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_7 : checkProfileFor 2550 false 7 6 3 ivs_Lo_6_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_7) (mask := mask_Lo_6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_7_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_7_5.symm | inr hi => subst hi; exact hst_Lo_6_3_7_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_8_2 : statsWU 209 69 31 = (219024, 26533936, 9729200, 3799762304) := by decide +kernel
private theorem hst_Lo_6_3_8_5 : statsWU 202 57 26 = (150768, 17312976, 5559138, 2381619744) := by decide +kernel
private theorem hst_Lo_6_3_8_9 : statsWU 187 52 22 = (115506, 12257183, 3857422, 1560445419) := by decide +kernel
private def ivs_Lo_6_3_8 : List AQInterval := [⟨5,180,4,1040912,1270581,18663467036,18450027926,0⟩,⟨5,182,4,1270582,1378034,0,0,0⟩,⟨5,185,4,1378035,1457570,0,0,0⟩,⟨9,167,3,1457571,1601422,27795700359,27673984129,0⟩,⟨9,170,3,1601423,1750986,30519692488,30394581114,0⟩,⟨2,199,4,1750987,1873836,21507272798,21216438935,0⟩,⟨2,201,4,1873837,1979052,0,0,0⟩,⟨2,204,4,1979053,2089490,0,0,0⟩,⟨5,189,3,2089491,2275584,34139611095,33981827415,0⟩,⟨5,192,3,2275585,2463736,20315611095,20159199447,0⟩,⟨2,200,3,2463737,2710688,79695460915,79473534342,0⟩,⟨2,160,0,2710689,3970000,0,0,0⟩]
private def mask_Lo_6_3_8 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 9)))
private def pSt_Lo_6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (219024, 26533936, 9729200, 3799762304)
  | 5 => (150768, 17312976, 5559138, 2381619744)
  | 9 => (115506, 12257183, 3857422, 1560445419)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_8 : checkProfileFor 2550 false 8 6 3 ivs_Lo_6_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_8) (mask := mask_Lo_6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_8_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_8_5.symm | inr hi => subst hi; exact hst_Lo_6_3_8_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_9_2 : statsWU 208 69 31 = (217776, 26273104, 9672256, 3745248416) := by decide +kernel
private theorem hst_Lo_6_3_9_5 : statsWU 201 57 26 = (149904, 17138448, 5526558, 2346365088) := by decide +kernel
private theorem hst_Lo_6_3_9_7 : statsWU 201 65 28 = (186789, 21702788, 7787863, 2986522486) := by decide +kernel
private theorem hst_Lo_6_3_9_9 : statsWU 186 52 22 = (114793, 12123852, 3833065, 1535512522) := by decide +kernel
private def ivs_Lo_6_3_9 : List AQInterval := [⟨5,183,4,1171983,1404109,763471140,553437893,0⟩,⟨5,186,4,1404110,1473957,0,0,0⟩,⟨7,187,4,1473958,1566602,4619381566,4373404733,0⟩,⟨7,189,4,1566603,1646040,7355371434,7105100649,0⟩,⟨9,170,3,1646041,1797463,16387700359,16267116373,0⟩,⟨2,199,4,1797464,1889879,0,0,0⟩,⟨2,202,4,1889880,2012584,0,0,0⟩,⟨2,205,4,2012585,2115553,0,0,0⟩,⟨5,189,3,2115554,2272014,34139611095,33981827415,0⟩,⟨5,192,3,2272015,2460711,20315611095,20159199447,0⟩,⟨7,195,3,2460712,2665621,43495530464,43304807694,0⟩,⟨2,204,3,2665622,2942825,62643456695,62421547193,0⟩,⟨2,160,0,2942826,3970000,0,0,0⟩]
private def mask_Lo_6_3_9 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (217776, 26273104, 9672256, 3745248416)
  | 5 => (149904, 17138448, 5526558, 2346365088)
  | 7 => (186789, 21702788, 7787863, 2986522486)
  | 9 => (114793, 12123852, 3833065, 1535512522)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_9 : checkProfileFor 2550 false 9 6 3 ivs_Lo_6_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_9) (mask := mask_Lo_6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_9_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_9_7.symm | inr hi => subst hi; exact hst_Lo_6_3_9_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_10_2 : statsWU 207 69 31 = (216528, 26013520, 9615312, 3691254944) := by decide +kernel
private theorem hst_Lo_6_3_10_5 : statsWU 200 57 26 = (149040, 16964784, 5493978, 2311458624) := by decide +kernel
private theorem hst_Lo_6_3_10_7 : statsWU 200 65 28 = (185687, 21481286, 7740680, 2942000584) := by decide +kernel
private theorem hst_Lo_6_3_10_9 : statsWU 185 52 22 = (114080, 11991234, 3808708, 1510845574) := by decide +kernel
private def ivs_Lo_6_3_10 : List AQInterval := [⟨5,186,4,1303054,1470652,0,0,0⟩,⟨7,187,4,1470653,1561286,4247381566,4001441654,0⟩,⟨7,189,4,1561287,1641039,6831371434,6581152656,0⟩,⟨9,170,3,1641040,1793787,16387700359,16267116373,0⟩,⟨9,173,3,1793788,1975909,4979700359,4860248617,0⟩,⟨2,204,4,1975910,2076653,0,0,0⟩,⟨5,188,3,2076654,2220308,32771614209,32615202561,0⟩,⟨5,191,3,2220309,2413833,18947614209,18792574593,0⟩,⟨7,194,3,2413834,2611348,41063534264,40874561470,0⟩,⟨7,198,3,2611349,2863078,25863530464,25674557670,0⟩,⟨2,207,3,2863079,3122961,42675456695,42455529017,0⟩,⟨2,160,0,3122962,3970000,0,0,0⟩]
private def mask_Lo_6_3_10 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216528, 26013520, 9615312, 3691254944)
  | 5 => (149040, 16964784, 5493978, 2311458624)
  | 7 => (185687, 21481286, 7740680, 2942000584)
  | 9 => (114080, 11991234, 3808708, 1510845574)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_10 : checkProfileFor 2550 false 10 6 3 ivs_Lo_6_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_10) (mask := mask_Lo_6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_10_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_10_7.symm | inr hi => subst hi; exact hst_Lo_6_3_10_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_11_2 : statsWU 206 69 31 = (215280, 25755184, 9558368, 3637779392) := by decide +kernel
private theorem hst_Lo_6_3_11_5 : statsWU 199 57 26 = (148176, 16791984, 5461398, 2276898624) := by decide +kernel
private theorem hst_Lo_6_3_11_7 : statsWU 199 65 28 = (184585, 21260886, 7693497, 2897920584) := by decide +kernel
private theorem hst_Lo_6_3_11_9 : statsWU 184 52 22 = (113367, 11859329, 3784351, 1486443149) := by decide +kernel
private def ivs_Lo_6_3_11 : List AQInterval := [⟨5,189,4,1434125,1483769,0,0,0⟩,⟨7,190,4,1483770,1668964,7427366402,7175090767,0⟩,⟨9,171,3,1668965,1842086,17255697728,17133983086,0⟩,⟨9,174,3,1842087,2020202,5859697728,5739114139,0⟩,⟨2,205,4,2020203,2100220,0,0,0⟩,⟨5,189,3,2100221,2265075,34123611095,33965829003,0⟩,⟨5,192,3,2265076,2453682,20311611095,20155199844,0⟩,⟨7,195,3,2453683,2658501,43191530464,43000837866,0⟩,⟨7,198,3,2658502,2859869,25731530464,25542570771,0⟩,⟨2,207,3,2859870,3112120,42459456695,42239550455,0⟩,⟨2,159,0,3112121,3970000,0,0,0⟩]
private def mask_Lo_6_3_11 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215280, 25755184, 9558368, 3637779392)
  | 5 => (148176, 16791984, 5461398, 2276898624)
  | 7 => (184585, 21260886, 7693497, 2897920584)
  | 9 => (113367, 11859329, 3784351, 1486443149)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_11 : checkProfileFor 2550 false 11 6 3 ivs_Lo_6_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_11) (mask := mask_Lo_6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_11_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_11_7.symm | inr hi => subst hi; exact hst_Lo_6_3_11_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_12_2 : statsWU 205 69 31 = (214032, 25498096, 9501424, 3584819264) := by decide +kernel
private theorem hst_Lo_6_3_12_5 : statsWU 198 57 26 = (147312, 16620048, 5428818, 2242683360) := by decide +kernel
private theorem hst_Lo_6_3_12_7 : statsWU 198 65 28 = (183483, 21041588, 7646314, 2854280282) := by decide +kernel
private theorem hst_Lo_6_3_12_9 : statsWU 183 52 22 = (112654, 11728137, 3759994, 1462303821) := by decide +kernel
private def ivs_Lo_6_3_12 : List AQInterval := [⟨7,193,4,1565196,1712064,9895351460,9636898902,0⟩,⟨9,171,3,1712065,1838649,17231697728,17109985468,0⟩,⟨9,174,3,1838650,2017364,5847697728,5727115330,0⟩,⟨9,177,3,2017365,2159980,0,0,0⟩,⟨5,190,3,2159981,2357983,17611617331,17457949747,0⟩,⟨5,193,3,2357984,2539175,3787617331,3635321779,0⟩,⟨7,196,3,2539176,2758118,21063538080,20878065238,0⟩,⟨2,205,3,2758119,3018265,36575465154,36359501124,0⟩,⟨2,209,3,3018266,3259320,19619460915,19403496885,0⟩,⟨2,159,0,3259321,3970000,0,0,0⟩]
private def mask_Lo_6_3_12 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (214032, 25498096, 9501424, 3584819264)
  | 5 => (147312, 16620048, 5428818, 2242683360)
  | 7 => (183483, 21041588, 7646314, 2854280282)
  | 9 => (112654, 11728137, 3759994, 1462303821)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_12 : checkProfileFor 2550 false 12 6 3 ivs_Lo_6_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_12) (mask := mask_Lo_6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_12_7.symm | inr hi => subst hi; exact hst_Lo_6_3_12_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_13_2 : statsWU 204 69 31 = (212784, 25242256, 9444480, 3532372064) := by decide +kernel
private theorem hst_Lo_6_3_13_5 : statsWU 197 57 26 = (146448, 16448976, 5396238, 2208811104) := by decide +kernel
private theorem hst_Lo_6_3_13_7 : statsWU 197 65 28 = (182381, 20823392, 7599131, 2811077474) := by decide +kernel
private theorem hst_Lo_6_3_13_9 : statsWU 182 52 22 = (111941, 11597658, 3735637, 1438426164) := by decide +kernel
private def ivs_Lo_6_3_13 : List AQInterval := [⟨9,172,3,1696267,1881436,18031695104,17908861716,0⟩,⟨9,174,3,1881437,2014588,5823697728,5703117712,0⟩,⟨9,177,3,2014589,2156796,0,0,0⟩,⟨5,190,3,2156797,2354440,17607617331,17453950144,0⟩,⟨5,193,3,2354441,2535943,3787617331,3635321779,0⟩,⟨7,196,3,2535944,2754683,20931538080,20746078339,0⟩,⟨2,205,3,2754684,3015372,36359465154,36143522562,0⟩,⟨2,209,3,3015373,3256510,19403460915,19187518323,0⟩,⟨2,214,3,3256511,3529636,0,0,0⟩,⟨2,159,0,3529637,3970000,0,0,0⟩]
private def mask_Lo_6_3_13 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212784, 25242256, 9444480, 3532372064)
  | 5 => (146448, 16448976, 5396238, 2208811104)
  | 7 => (182381, 20823392, 7599131, 2811077474)
  | 9 => (111941, 11597658, 3735637, 1438426164)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_13 : checkProfileFor 2550 false 13 6 3 ivs_Lo_6_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_13) (mask := mask_Lo_6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_13_7.symm | inr hi => subst hi; exact hst_Lo_6_3_13_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_14_2 : statsWU 203 69 31 = (211536, 24987664, 9387536, 3480435296) := by decide +kernel
private theorem hst_Lo_6_3_14_5 : statsWU 196 57 26 = (145584, 16278768, 5363658, 2175280128) := by decide +kernel
private theorem hst_Lo_6_3_14_7 : statsWU 196 65 28 = (181279, 20606298, 7551948, 2768309956) := by decide +kernel
private theorem hst_Lo_6_3_14_9 : statsWU 181 52 22 = (111228, 11467892, 3711280, 1414808752) := by decide +kernel
private def ivs_Lo_6_3_14 : List AQInterval := [⟨2,204,4,1827338,2035655,0,0,0⟩,⟨9,177,3,2035656,2153609,0,0,0⟩,⟨5,190,3,2153610,2350960,17595617331,17441951335,0⟩,⟨5,193,3,2350961,2532401,3783617331,3631322176,0⟩,⟨7,196,3,2532402,2751258,20759538080,20574095410,0⟩,⟨2,205,3,2751259,3012321,36091465154,35875549161,0⟩,⟨2,209,3,3012322,3253739,19135460915,18919544922,0⟩,⟨2,213,3,3253740,3483511,0,0,0⟩,⟨2,198,2,3483512,3970000,147819642019,147662852427,0⟩]
private def mask_Lo_6_3_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 9))))
private def pSt_Lo_6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (211536, 24987664, 9387536, 3480435296)
  | 5 => (145584, 16278768, 5363658, 2175280128)
  | 7 => (181279, 20606298, 7551948, 2768309956)
  | 9 => (111228, 11467892, 3711280, 1414808752)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_14 : checkProfileFor 2550 false 14 6 3 ivs_Lo_6_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_14) (mask := mask_Lo_6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_14_7.symm | inr hi => subst hi; exact hst_Lo_6_3_14_9.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_15_2 : statsWU 202 69 31 = (210288, 24734320, 9330592, 3429006464) := by decide +kernel
private theorem hst_Lo_6_3_15_5 : statsWU 195 57 26 = (144720, 16109424, 5331078, 2142088704) := by decide +kernel
private theorem hst_Lo_6_3_15_7 : statsWU 195 65 28 = (180177, 20390306, 7504765, 2725975524) := by decide +kernel
private def ivs_Lo_6_3_15 : List AQInterval := [⟨2,208,4,1958409,2052664,0,0,0⟩,⟨5,188,3,2052665,2200398,32619614209,32463217647,0⟩,⟨5,190,3,2200399,2347542,17571617331,17417953717,0⟩,⟨5,193,3,2347543,2528920,3771617331,3619323367,0⟩,⟨7,196,3,2528921,2747820,20543538080,20358116848,0⟩,⟨2,205,3,2747821,3009028,35767465154,35551581318,0⟩,⟨2,209,3,3009029,3250988,18811460915,18595577079,0⟩,⟨2,213,3,3250989,3480641,0,0,0⟩,⟨2,218,3,3480642,3683332,0,0,0⟩,⟨2,200,2,3683333,3970000,132843642019,132688338795,0⟩]
private def mask_Lo_6_3_15 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (210288, 24734320, 9330592, 3429006464)
  | 5 => (144720, 16109424, 5331078, 2142088704)
  | 7 => (180177, 20390306, 7504765, 2725975524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_15 : checkProfileFor 2550 false 15 6 3 ivs_Lo_6_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_15) (mask := mask_Lo_6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Lo_6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_15_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_15_5.symm | inr hi => subst hi; exact hst_Lo_6_3_15_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_16_2 : statsWU 201 69 31 = (209040, 24482224, 9273648, 3378083072) := by decide +kernel
private theorem hst_Lo_6_3_16_5 : statsWU 194 57 26 = (143856, 15940944, 5298498, 2109235104) := by decide +kernel
private theorem hst_Lo_6_3_16_7 : statsWU 194 65 28 = (179075, 20175416, 7457582, 2684071974) := by decide +kernel
private def ivs_Lo_6_3_16 : List AQInterval := [⟨5,189,3,2089480,2246567,33759611095,33601865130,0⟩,⟨5,191,3,2246568,2393322,18795614209,18640589679,0⟩,⟨5,194,3,2393323,2571463,5039614209,4885954962,0⟩,⟨7,197,3,2571464,2796850,22319534264,22132421812,0⟩,⟨2,206,3,2796851,3054191,37943460915,37725678228,0⟩,⟨2,210,3,3054192,3329451,0,0,0⟩,⟨2,215,3,3329452,3562520,0,0,0⟩,⟨2,219,3,3562521,3715161,0,0,0⟩,⟨2,200,2,3715162,3970000,132731642019,132576349911,0⟩]
private def mask_Lo_6_3_16 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7)))
private def pSt_Lo_6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (209040, 24482224, 9273648, 3378083072)
  | 5 => (143856, 15940944, 5298498, 2109235104)
  | 7 => (179075, 20175416, 7457582, 2684071974)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_16 : checkProfileFor 2550 false 16 6 3 ivs_Lo_6_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_16) (mask := mask_Lo_6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Lo_6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_16_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_16_5.symm | inr hi => subst hi; exact hst_Lo_6_3_16_7.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_17_2 : statsWU 200 69 31 = (207792, 24231376, 9216704, 3327662624) := by decide +kernel
private theorem hst_Lo_6_3_17_5 : statsWU 193 57 26 = (142992, 15773328, 5265918, 2076717600) := by decide +kernel
private theorem hst_Lo_6_3_17_7 : statsWU 193 65 28 = (177973, 19961628, 7410399, 2642597102) := by decide +kernel
private theorem hst_Lo_6_3_17_11 : statsWU 163 52 22 = (98394, 9254027, 3272854, 1032571591) := by decide +kernel
private def ivs_Lo_6_3_17 : List AQInterval := [⟨5,191,3,2220551,2390137,18699614209,18544599207,0⟩,⟨5,194,3,2390138,2568216,4971614209,4817961711,0⟩,⟨7,197,3,2568217,2793459,21935534264,21748459924,0⟩,⟨2,206,3,2793460,3051075,37419460915,37201730235,0⟩,⟨2,210,3,3051076,3325868,0,0,0⟩,⟨2,215,3,3325869,3559071,0,0,0⟩,⟨2,219,3,3559072,3710253,0,0,0⟩,⟨11,173,2,3710254,3970000,4523817178,4450787837,0⟩]
private def mask_Lo_6_3_17 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 7) || ((i == 11))))
private def pSt_Lo_6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (207792, 24231376, 9216704, 3327662624)
  | 5 => (142992, 15773328, 5265918, 2076717600)
  | 7 => (177973, 19961628, 7410399, 2642597102)
  | 11 => (98394, 9254027, 3272854, 1032571591)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_17 : checkProfileFor 2550 false 17 6 3 ivs_Lo_6_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_17) (mask := mask_Lo_6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_17_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_17_7.symm | inr hi => subst hi; exact hst_Lo_6_3_17_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_18_2 : statsWU 199 69 31 = (206544, 23981776, 9159760, 3277742624) := by decide +kernel
private theorem hst_Lo_6_3_18_7 : statsWU 192 65 28 = (176871, 19748942, 7363216, 2601548704) := by decide +kernel
private theorem hst_Lo_6_3_18_11 : statsWU 162 52 22 = (97681, 9137808, 3248497, 1013627894) := by decide +kernel
private def ivs_Lo_6_3_18 : List AQInterval := [⟨7,194,3,2351622,2577839,38591534264,38402806816,0⟩,⟨7,197,3,2577840,2789965,21483534264,21296504785,0⟩,⟨2,206,3,2789966,3047899,36819460915,36601789785,0⟩,⟨2,210,3,3047900,3322128,0,0,0⟩,⟨2,215,3,3322129,3555104,0,0,0⟩,⟨2,219,3,3555105,3704851,0,0,0⟩,⟨11,173,2,3704852,3970000,4511817178,4438789028,0⟩]
private def mask_Lo_6_3_18 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (206544, 23981776, 9159760, 3277742624)
  | 7 => (176871, 19748942, 7363216, 2601548704)
  | 11 => (97681, 9137808, 3248497, 1013627894)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_18 : checkProfileFor 2550 false 18 6 3 ivs_Lo_6_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_18) (mask := mask_Lo_6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_18_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_18_7.symm | inr hi => subst hi; exact hst_Lo_6_3_18_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_19_2 : statsWU 198 69 31 = (205296, 23733424, 9102816, 3228320576) := by decide +kernel
private theorem hst_Lo_6_3_19_7 : statsWU 191 65 28 = (175769, 19537358, 7316033, 2560924576) := by decide +kernel
private theorem hst_Lo_6_3_19_11 : statsWU 161 52 22 = (96968, 9022302, 3224140, 994915922) := by decide +kernel
private def ivs_Lo_6_3_19 : List AQInterval := [⟨7,196,3,2482693,2676086,41467526681,41275503339,0⟩,⟨7,199,3,2676087,2878568,24607526681,24417176694,0⟩,⟨2,207,3,2878569,3143507,12023469411,11811632196,0⟩,⟨2,212,3,3143508,3419288,0,0,0⟩,⟨2,217,3,3419289,3627978,0,0,0⟩,⟨2,221,3,3627979,3759687,0,0,0⟩,⟨11,173,2,3759688,3970000,4487817178,4414791410,0⟩]
private def mask_Lo_6_3_19 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (205296, 23733424, 9102816, 3228320576)
  | 7 => (175769, 19537358, 7316033, 2560924576)
  | 11 => (96968, 9022302, 3224140, 994915922)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_19 : checkProfileFor 2550 false 19 6 3 ivs_Lo_6_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_19) (mask := mask_Lo_6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_19_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_19_7.symm | inr hi => subst hi; exact hst_Lo_6_3_19_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_20_2 : statsWU 197 69 31 = (204048, 23486320, 9045872, 3179393984) := by decide +kernel
private theorem hst_Lo_6_3_20_7 : statsWU 190 65 28 = (174667, 19326876, 7268850, 2520722514) := by decide +kernel
private theorem hst_Lo_6_3_20_11 : statsWU 160 52 22 = (96255, 8907509, 3199783, 976434249) := by decide +kernel
private def ivs_Lo_6_3_20 : List AQInterval := [⟨7,198,3,2613764,2831456,22107530464,21918930453,0⟩,⟨2,206,3,2831457,3041240,35363460915,35145934293,0⟩,⟨2,210,3,3041241,3280258,18483456695,18265930073,0⟩,⟨2,214,3,3280259,3506062,0,0,0⟩,⟨2,218,3,3506063,3658464,0,0,0⟩,⟨2,221,3,3658465,3749712,0,0,0⟩,⟨11,173,2,3749713,3970000,4447817178,4374795380,0⟩]
private def mask_Lo_6_3_20 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (204048, 23486320, 9045872, 3179393984)
  | 7 => (174667, 19326876, 7268850, 2520722514)
  | 11 => (96255, 8907509, 3199783, 976434249)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_20 : checkProfileFor 2550 false 20 6 3 ivs_Lo_6_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_20) (mask := mask_Lo_6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_20_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_20_7.symm | inr hi => subst hi; exact hst_Lo_6_3_20_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_21_2 : statsWU 196 69 31 = (202800, 23240464, 8988928, 3130960352) := by decide +kernel
private theorem hst_Lo_6_3_21_7 : statsWU 189 65 28 = (173565, 19117496, 7221667, 2480940314) := by decide +kernel
private theorem hst_Lo_6_3_21_11 : statsWU 159 52 22 = (95542, 8793429, 3175426, 958181449) := by decide +kernel
private def ivs_Lo_6_3_21 : List AQInterval := [⟨7,200,3,2744835,2971001,2727534264,2542366318,0⟩,⟨2,209,3,2971002,3233643,15395460915,15179916117,0⟩,⟨2,213,3,3233644,3456850,0,0,0⟩,⟨2,217,3,3456851,3617230,0,0,0⟩,⟨2,220,3,3617231,3713472,0,0,0⟩,⟨11,173,2,3713473,3970000,4387817178,4314801335,0⟩]
private def mask_Lo_6_3_21 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (202800, 23240464, 8988928, 3130960352)
  | 7 => (173565, 19117496, 7221667, 2480940314)
  | 11 => (95542, 8793429, 3175426, 958181449)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_21 : checkProfileFor 2550 false 21 6 3 ivs_Lo_6_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_21) (mask := mask_Lo_6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_21_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_21_7.symm | inr hi => subst hi; exact hst_Lo_6_3_21_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_22_2 : statsWU 195 69 31 = (201552, 22995856, 8931984, 3083017184) := by decide +kernel
private theorem hst_Lo_6_3_22_11 : statsWU 158 52 22 = (94829, 8680062, 3151069, 940156096) := by decide +kernel
private def ivs_Lo_6_3_22 : List AQInterval := [⟨2,207,3,2875906,3133068,10215469411,10003811640,0⟩,⟨2,211,3,3133069,3355180,0,0,0⟩,⟨2,215,3,3355181,3536598,0,0,0⟩,⟨2,219,3,3536599,3675360,0,0,0⟩,⟨11,173,2,3675361,3970000,4303817178,4230809672,0⟩]
private def mask_Lo_6_3_22 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (201552, 22995856, 8931984, 3083017184)
  | 11 => (94829, 8680062, 3151069, 940156096)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_22 : checkProfileFor 2550 false 22 6 3 ivs_Lo_6_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_22) (mask := mask_Lo_6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_22_2.symm | inr hi => subst hi; exact hst_Lo_6_3_22_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_23_2 : statsWU 194 69 31 = (200304, 22752496, 8875040, 3035561984) := by decide +kernel
private theorem hst_Lo_6_3_23_7 : statsWU 187 65 28 = (171361, 18702042, 7127301, 2402626684) := by decide +kernel
private theorem hst_Lo_6_3_23_11 : statsWU 157 52 22 = (94116, 8567408, 3126712, 922356764) := by decide +kernel
private def ivs_Lo_6_3_23 : List AQInterval := [⟨2,210,3,3006977,3270715,15587456695,15370217501,0⟩,⟨2,214,3,3270716,3489169,0,0,0⟩,⟨2,218,3,3489170,3635652,0,0,0⟩,⟨11,172,2,3635653,3931479,2659818906,2587660583,0⟩,⟨7,197,2,3931480,3970000,80823688239,80691897340,0⟩]
private def mask_Lo_6_3_23 (i : Nat) : Bool := (i == 2) || ((i == 7) || ((i == 11)))
private def pSt_Lo_6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (200304, 22752496, 8875040, 3035561984)
  | 7 => (171361, 18702042, 7127301, 2402626684)
  | 11 => (94116, 8567408, 3126712, 922356764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_23 : checkProfileFor 2550 false 23 6 3 ivs_Lo_6_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_23) (mask := mask_Lo_6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_23_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_Lo_6_3_23_7.symm | inr hi => subst hi; exact hst_Lo_6_3_23_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_24_2 : statsWU 193 69 31 = (199056, 22510384, 8818096, 2988592256) := by decide +kernel
private theorem hst_Lo_6_3_24_11 : statsWU 156 52 22 = (93403, 8455467, 3102355, 904782027) := by decide +kernel
private def ivs_Lo_6_3_24 : List AQInterval := [⟨2,213,3,3138048,3437310,0,0,0⟩,⟨2,217,3,3437311,3594845,0,0,0⟩,⟨11,172,2,3594846,3928311,2547818906,2475671699,0⟩,⟨11,176,2,3928312,3970000,0,0,0⟩]
private def mask_Lo_6_3_24 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (199056, 22510384, 8818096, 2988592256)
  | 11 => (93403, 8455467, 3102355, 904782027)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_24 : checkProfileFor 2550 false 24 6 3 ivs_Lo_6_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_24) (mask := mask_Lo_6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_24_2.symm | inr hi => subst hi; exact hst_Lo_6_3_24_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_25_2 : statsWU 192 69 31 = (197808, 22269520, 8761152, 2942105504) := by decide +kernel
private theorem hst_Lo_6_3_25_11 : statsWU 155 52 22 = (92690, 8344239, 3077998, 887430459) := by decide +kernel
private def ivs_Lo_6_3_25 : List AQInterval := [⟨2,216,3,3269119,3552301,0,0,0⟩,⟨2,219,3,3552302,3641131,0,0,0⟩,⟨11,172,2,3641132,3925145,2403818906,2331685991,0⟩,⟨11,176,2,3925146,3970000,0,0,0⟩]
private def mask_Lo_6_3_25 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (197808, 22269520, 8761152, 2942105504)
  | 11 => (92690, 8344239, 3077998, 887430459)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_25 : checkProfileFor 2550 false 25 6 3 ivs_Lo_6_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_25) (mask := mask_Lo_6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_25_2.symm | inr hi => subst hi; exact hst_Lo_6_3_25_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_26_2 : statsWU 191 69 31 = (196560, 22029904, 8704208, 2896099232) := by decide +kernel
private theorem hst_Lo_6_3_26_11 : statsWU 154 52 22 = (91977, 8233724, 3053641, 870300634) := by decide +kernel
private def ivs_Lo_6_3_26 : List AQInterval := [⟨2,218,3,3400190,3602662,0,0,0⟩,⟨11,172,2,3602663,3921947,2223818906,2151703856,0⟩,⟨11,176,2,3921948,3970000,0,0,0⟩]
private def mask_Lo_6_3_26 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (196560, 22029904, 8704208, 2896099232)
  | 11 => (91977, 8233724, 3053641, 870300634)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_26 : checkProfileFor 2550 false 26 6 3 ivs_Lo_6_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_26) (mask := mask_Lo_6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_26_2.symm | inr hi => subst hi; exact hst_Lo_6_3_26_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_27_2 : statsWU 190 69 31 = (195312, 21791536, 8647264, 2850570944) := by decide +kernel
private theorem hst_Lo_6_3_27_11 : statsWU 153 52 22 = (91264, 8123922, 3029284, 853391126) := by decide +kernel
private def ivs_Lo_6_3_27 : List AQInterval := [⟨2,221,3,3531261,3612113,0,0,0⟩,⟨11,172,2,3612114,3918659,2003818906,1931725691,0⟩,⟨11,176,2,3918660,3970000,0,0,0⟩]
private def mask_Lo_6_3_27 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_Lo_6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (195312, 21791536, 8647264, 2850570944)
  | 11 => (91264, 8123922, 3029284, 853391126)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_27 : checkProfileFor 2550 false 27 6 3 ivs_Lo_6_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_27) (mask := mask_Lo_6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_6_3_27_2.symm | inr hi => subst hi; exact hst_Lo_6_3_27_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_28_11 : statsWU 152 52 22 = (90551, 8014833, 3004927, 836700509) := by decide +kernel
private def ivs_Lo_6_3_28 : List AQInterval := [⟨11,172,2,3662332,3914926,1739818906,1667751893,0⟩,⟨11,175,2,3914927,3970000,0,0,0⟩]
private def mask_Lo_6_3_28 (i : Nat) : Bool := (i == 11)
private def pSt_Lo_6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (90551, 8014833, 3004927, 836700509)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_28 : checkProfileFor 2550 false 28 6 3 ivs_Lo_6_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_28) (mask := mask_Lo_6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_6_3_28_11.symm)
    (by decide +kernel)

private theorem hst_Lo_6_3_29_11 : statsWU 151 52 22 = (89838, 7906457, 2980570, 820227357) := by decide +kernel
private def ivs_Lo_6_3_29 : List AQInterval := [⟨11,174,2,3793403,3970000,0,0,0⟩]
private def mask_Lo_6_3_29 (i : Nat) : Bool := (i == 11)
private def pSt_Lo_6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (89838, 7906457, 2980570, 820227357)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_6_3_29 : checkProfileFor 2550 false 29 6 3 ivs_Lo_6_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_6_3) (ySt := yStLit) (pSt := pSt_Lo_6_3_29) (mask := mask_Lo_6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Lo_6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_6_3_29_11.symm)
    (by decide +kernel)

theorem groupLo_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Lo_6_3_3, hpr_Lo_6_3_3⟩
  | 4 => exact ⟨ivs_Lo_6_3_4, hpr_Lo_6_3_4⟩
  | 5 => exact ⟨ivs_Lo_6_3_5, hpr_Lo_6_3_5⟩
  | 6 => exact ⟨ivs_Lo_6_3_6, hpr_Lo_6_3_6⟩
  | 7 => exact ⟨ivs_Lo_6_3_7, hpr_Lo_6_3_7⟩
  | 8 => exact ⟨ivs_Lo_6_3_8, hpr_Lo_6_3_8⟩
  | 9 => exact ⟨ivs_Lo_6_3_9, hpr_Lo_6_3_9⟩
  | 10 => exact ⟨ivs_Lo_6_3_10, hpr_Lo_6_3_10⟩
  | 11 => exact ⟨ivs_Lo_6_3_11, hpr_Lo_6_3_11⟩
  | 12 => exact ⟨ivs_Lo_6_3_12, hpr_Lo_6_3_12⟩
  | 13 => exact ⟨ivs_Lo_6_3_13, hpr_Lo_6_3_13⟩
  | 14 => exact ⟨ivs_Lo_6_3_14, hpr_Lo_6_3_14⟩
  | 15 => exact ⟨ivs_Lo_6_3_15, hpr_Lo_6_3_15⟩
  | 16 => exact ⟨ivs_Lo_6_3_16, hpr_Lo_6_3_16⟩
  | 17 => exact ⟨ivs_Lo_6_3_17, hpr_Lo_6_3_17⟩
  | 18 => exact ⟨ivs_Lo_6_3_18, hpr_Lo_6_3_18⟩
  | 19 => exact ⟨ivs_Lo_6_3_19, hpr_Lo_6_3_19⟩
  | 20 => exact ⟨ivs_Lo_6_3_20, hpr_Lo_6_3_20⟩
  | 21 => exact ⟨ivs_Lo_6_3_21, hpr_Lo_6_3_21⟩
  | 22 => exact ⟨ivs_Lo_6_3_22, hpr_Lo_6_3_22⟩
  | 23 => exact ⟨ivs_Lo_6_3_23, hpr_Lo_6_3_23⟩
  | 24 => exact ⟨ivs_Lo_6_3_24, hpr_Lo_6_3_24⟩
  | 25 => exact ⟨ivs_Lo_6_3_25, hpr_Lo_6_3_25⟩
  | 26 => exact ⟨ivs_Lo_6_3_26, hpr_Lo_6_3_26⟩
  | 27 => exact ⟨ivs_Lo_6_3_27, hpr_Lo_6_3_27⟩
  | 28 => exact ⟨ivs_Lo_6_3_28, hpr_Lo_6_3_28⟩
  | 29 => exact ⟨ivs_Lo_6_3_29, hpr_Lo_6_3_29⟩
  | _ + 30 => omega

private def pTbl_Up_4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB157, yT157)
  | 1 => (yB165, yT165)
  | 3 => (yB184, yT184)
  | 4 => (yB226, yT226)
  | 6 => (yB118, yT118)
  | 8 => (yB253, yT253)
  | 12 => (yB175, yT175)
  | 13 => (yB128, yT128)
  | 16 => (yB164, yT164)
  | 17 => (yB148, yT148)
  | 56 => (yB227, yT227)
  | 64 => (yB200, yT200)
  | 98 => (yB170, yT170)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_4_1_3_0 : statsWU 227 71 32 = (254100, 33202840, 11638660, 5151569500) := by decide +kernel
private theorem hst_Up_4_1_3_3 : statsWU 213 65 32 = (203643, 24892318, 8580869, 3620713822) := by decide +kernel
private theorem hst_Up_4_1_3_4 : statsWU 207 59 28 = (165648, 19515840, 6336906, 2751900944) := by decide +kernel
private theorem hst_Up_4_1_3_8 : statsWU 192 54 24 = (128650, 14036025, 4483450, 1835247275) := by decide +kernel
private def ivs_Up_4_1_3 : List AQInterval := [⟨8,162,7,389609,510715,0,0,0⟩,⟨4,173,7,510716,551174,8648085349,8282679800,0⟩,⟨4,175,7,551175,607588,0,0,0⟩,⟨4,177,7,607589,653652,0,0,0⟩,⟨4,179,7,653653,694902,0,0,0⟩,⟨8,166,6,694903,751714,9294882388,9047230215,0⟩,⟨8,168,6,751715,834892,171903366,0,0⟩,⟨4,181,6,834893,901394,12101225321,11790474762,0⟩,⟨4,183,6,901395,975771,939750339,641886003,0⟩,⟨4,186,6,975772,1062823,1989731555,1684132071,0⟩,⟨4,189,6,1062824,1133595,3195712906,2882390581,0⟩,⟨3,195,6,1133596,1211966,3560079550,3193718422,0⟩,⟨3,198,6,1211967,1292751,5471057346,5095375452,0⟩,⟨0,168,0,1292752,4770000,0,0,0⟩]
private def mask_Up_4_1_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (254100, 33202840, 11638660, 5151569500)
  | 3 => (203643, 24892318, 8580869, 3620713822)
  | 4 => (165648, 19515840, 6336906, 2751900944)
  | 8 => (128650, 14036025, 4483450, 1835247275)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_3 : checkProfileFor 3301 true 3 4 1 ivs_Up_4_1_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_3) (mask := mask_Up_4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Up_4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_3_4.symm | inr hi => subst hi; exact hst_Up_4_1_3_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_4_0 : statsWU 226 71 32 = (252780, 32903200, 11576664, 5083551220) := by decide +kernel
private theorem hst_Up_4_1_4_3 : statsWU 212 65 32 = (202521, 24653332, 8532436, 3569809804) := by decide +kernel
private theorem hst_Up_4_1_4_4 : statsWU 206 59 28 = (164720, 19323744, 6300598, 2712137072) := by decide +kernel
private theorem hst_Up_4_1_4_8 : statsWU 191 54 24 = (127875, 13887225, 4455825, 1806677675) := by decide +kernel
private def ivs_Up_4_1_4 : List AQInterval := [⟨4,178,7,520680,606676,9444549540,9064717011,0⟩,⟨4,178,7,606677,665690,0,0,0⟩,⟨4,180,7,665691,701542,0,0,0⟩,⟨8,166,6,701543,741355,9236382388,8988745698,0⟩,⟨8,167,6,741356,794313,0,0,0⟩,⟨8,169,6,794314,854465,396898100,157838595,0⟩,⟨4,182,6,854466,917847,12452219104,12138907498,0⟩,⟨4,184,6,917848,998659,1272744066,972301215,0⟩,⟨4,187,6,998660,1080482,2357225321,2049053674,0⟩,⟨4,189,6,1080483,1130193,0,0,0⟩,⟨3,195,6,1130194,1203010,3533079550,3166725568,0⟩,⟨3,198,6,1203011,1285152,5391557346,5015896493,0⟩,⟨3,201,6,1285153,1367047,0,0,0⟩,⟨0,213,6,1367048,1454994,17059851912,16599545498,0⟩,⟨0,168,0,1454995,4770000,0,0,0⟩]
private def mask_Up_4_1_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (252780, 32903200, 11576664, 5083551220)
  | 3 => (202521, 24653332, 8532436, 3569809804)
  | 4 => (164720, 19323744, 6300598, 2712137072)
  | 8 => (127875, 13887225, 4455825, 1806677675)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_4 : checkProfileFor 3301 true 4 4 1 ivs_Up_4_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_4) (mask := mask_Up_4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Up_4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_4_4.symm | inr hi => subst hi; exact hst_Up_4_1_4_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_5_0 : statsWU 225 71 32 = (251460, 32604880, 11514668, 5016130900) := by decide +kernel
private theorem hst_Up_4_1_5_3 : statsWU 211 65 32 = (201399, 24415468, 8484003, 3519382636) := by decide +kernel
private theorem hst_Up_4_1_5_4 : statsWU 205 59 28 = (163792, 19132576, 6264290, 2672756464) := by decide +kernel
private theorem hst_Up_4_1_5_8 : statsWU 190 54 24 = (127100, 13739200, 4428200, 1778404900) := by decide +kernel
private def ivs_Up_4_1_5 : List AQInterval := [⟨4,183,7,651751,701498,0,0,0⟩,⟨8,167,6,701499,746995,9387877186,9138135205,0⟩,⟨8,168,6,746996,815813,158403366,0,0⟩,⟨8,170,6,815814,869640,611392847,370191130,0⟩,⟨4,182,6,869641,908024,12393719104,12080422981,0⟩,⟨4,184,6,908025,988861,1268244066,967802406,0⟩,⟨4,186,6,988862,1047301,1964231555,1658638820,0⟩,⟨4,188,6,1047302,1096021,2708219104,2397486410,0⟩,⟨4,190,6,1096022,1143157,0,0,0⟩,⟨3,196,6,1143158,1222643,4077572125,3708126307,0⟩,⟨3,198,6,1222644,1275914,5288057346,4912423886,0⟩,⟨3,200,6,1275915,1332972,0,0,0⟩,⟨0,212,6,1332973,1416179,16060860486,15604222352,0⟩,⟨0,215,6,1416180,1500720,18792334853,18324797481,0⟩,⟨0,218,6,1500721,1616220,2280360486,1827369591,0⟩,⟨0,167,0,1616221,4770000,0,0,0⟩]
private def mask_Up_4_1_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (251460, 32604880, 11514668, 5016130900)
  | 3 => (201399, 24415468, 8484003, 3519382636)
  | 4 => (163792, 19132576, 6264290, 2672756464)
  | 8 => (127100, 13739200, 4428200, 1778404900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_5 : checkProfileFor 3301 true 5 4 1 ivs_Up_4_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_5) (mask := mask_Up_4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Up_4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_5_4.symm | inr hi => subst hi; exact hst_Up_4_1_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_6_0 : statsWU 224 71 32 = (250140, 32307880, 11452672, 4949305900) := by decide +kernel
private theorem hst_Up_4_1_6_1 : statsWU 194 69 32 = (201267, 22862510, 8939062, 3050198668) := by decide +kernel
private theorem hst_Up_4_1_6_3 : statsWU 210 65 32 = (200277, 24178726, 8435570, 3469430074) := by decide +kernel
private theorem hst_Up_4_1_6_4 : statsWU 204 59 28 = (162864, 18942336, 6227982, 2633757264) := by decide +kernel
private theorem hst_Up_4_1_6_8 : statsWU 189 54 24 = (126325, 13591950, 4400575, 1750427400) := by decide +kernel
private def ivs_Up_4_1_6 : List AQInterval := [⟨8,171,6,782822,880291,792887609,549558369,0⟩,⟨4,183,6,880292,918166,12657712906,12341886305,0⟩,⟨4,184,6,918167,978444,1259244066,958804788,0⟩,⟨4,186,6,978445,1037148,1937231555,1631645966,0⟩,⟨4,188,6,1037149,1086245,2649719104,2339001893,0⟩,⟨4,190,6,1086246,1132395,0,0,0⟩,⟨3,195,6,1132396,1180668,3434079550,3067751770,0⟩,⟨3,197,6,1180669,1240548,4572564723,4200049301,0⟩,⟨3,199,6,1240549,1290104,5748549996,5369876707,0⟩,⟨3,201,6,1290105,1346776,0,0,0⟩,⟨0,213,6,1346777,1436344,16824351912,16364107827,0⟩,⟨0,216,6,1436345,1550351,459377713,13707895,0⟩,⟨0,219,6,1550352,1635158,3096351912,2639741171,0⟩,⟨0,222,6,1635159,1714299,0,0,0⟩,⟨1,194,5,1714300,1862654,9795732405,9488404383,0⟩,⟨0,168,0,1862655,4770000,0,0,0⟩]
private def mask_Up_4_1_6 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Up_4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (250140, 32307880, 11452672, 4949305900)
  | 1 => (201267, 22862510, 8939062, 3050198668)
  | 3 => (200277, 24178726, 8435570, 3469430074)
  | 4 => (162864, 18942336, 6227982, 2633757264)
  | 8 => (126325, 13591950, 4400575, 1750427400)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_6 : checkProfileFor 3301 true 6 4 1 ivs_Up_4_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_6) (mask := mask_Up_4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_226.symm | inr hi => subst hi; exact hyWU_253.symm)
    (by intro i hi; unfold mask_Up_4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_6_4.symm | inr hi => subst hi; exact hst_Up_4_1_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_7_0 : statsWU 223 71 32 = (248820, 32012200, 11390676, 4883073580) := by decide +kernel
private theorem hst_Up_4_1_7_1 : statsWU 193 69 32 = (200013, 22619234, 8881719, 3003003124) := by decide +kernel
private theorem hst_Up_4_1_7_3 : statsWU 209 65 32 = (199155, 23943106, 8387137, 3419949874) := by decide +kernel
private theorem hst_Up_4_1_7_4 : statsWU 203 59 28 = (161936, 18753024, 6191674, 2595137616) := by decide +kernel
private def ivs_Up_4_1_7 : List AQInterval := [⟨4,186,6,913893,1027097,1896731555,1591156685,0⟩,⟨4,188,6,1027098,1075557,2570219104,2259522934,0⟩,⟨4,189,6,1075558,1097767,0,0,0⟩,⟨4,190,6,1097768,1116984,0,0,0⟩,⟨3,195,6,1116985,1165229,3354579550,2988272811,0⟩,⟨3,197,6,1165230,1227777,4440564723,4068084237,0⟩,⟨3,199,6,1227778,1277372,5550549996,5171929111,0⟩,⟨3,200,6,1277373,1308988,0,0,0⟩,⟨3,201,6,1308989,1333310,0,0,0⟩,⟨0,212,6,1333311,1392202,15825360486,15368784681,0⟩,⟨0,214,6,1392203,1454865,17505343367,17041526679,0⟩,⟨0,216,6,1454866,1541726,400877713,0,0⟩,⟨0,219,6,1541727,1626993,2964351912,2507776107,0⟩,⟨0,222,6,1626994,1705595,0,0,0⟩,⟨1,193,5,1705596,1820151,8438239024,8133898030,0⟩,⟨1,197,5,1820152,1977146,0,0,0⟩,⟨0,167,0,1977147,4770000,0,0,0⟩]
private def mask_Up_4_1_7 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Up_4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (248820, 32012200, 11390676, 4883073580)
  | 1 => (200013, 22619234, 8881719, 3003003124)
  | 3 => (199155, 23943106, 8387137, 3419949874)
  | 4 => (161936, 18753024, 6191674, 2595137616)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_7 : checkProfileFor 3301 true 7 4 1 ivs_Up_4_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_7) (mask := mask_Up_4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_226.symm)
    (by intro i hi; unfold mask_Up_4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_7_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_7_3.symm | inr hi => subst hi; exact hst_Up_4_1_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_8_0 : statsWU 222 71 32 = (247500, 31717840, 11328680, 4817431300) := by decide +kernel
private theorem hst_Up_4_1_8_1 : statsWU 192 69 32 = (198759, 22377212, 8824376, 2956292878) := by decide +kernel
private theorem hst_Up_4_1_8_3 : statsWU 208 65 32 = (198033, 23708608, 8338704, 3370939792) := by decide +kernel
private theorem hst_Up_4_1_8_8 : statsWU 187 54 24 = (124775, 13299775, 4345325, 1695352025) := by decide +kernel
private theorem hst_Up_4_1_8_56 : statsWU 222 59 27 = (178794, 22411312, 6837026, 3380958658) := by decide +kernel
private def ivs_Up_4_1_8 : List AQInterval := [⟨56,204,6,1044964,1114238,8922623106,8572134435,0⟩,⟨56,205,6,1114239,1160506,0,0,0⟩,⟨56,207,6,1160507,1209837,0,0,0⟩,⟨56,208,6,1209838,1230361,0,0,0⟩,⟨3,199,6,1230362,1260461,5313549996,4934991837,0⟩,⟨3,200,6,1260462,1290136,0,0,0⟩,⟨3,201,6,1290137,1312554,0,0,0⟩,⟨8,179,5,1312555,1364149,704500605,506054200,0⟩,⟨0,213,6,1364150,1411060,16462851912,16002703504,0⟩,⟨0,215,6,1411061,1469721,18078334853,17610986453,0⟩,⟨0,217,6,1469722,1562357,1138869087,689594906,0⟩,⟨0,220,6,1562358,1644189,3645343367,3185194959,0⟩,⟨0,223,6,1644190,1721212,0,0,0⟩,⟨1,194,5,1721213,1844465,9158232405,8851073108,0⟩,⟨1,197,5,1844466,1967741,0,0,0⟩,⟨1,201,5,1967742,2103656,360719274,50675375,0⟩,⟨1,193,4,2103657,2347835,28359883276,28107537769,0⟩,⟨0,168,0,2347836,4770000,0,0,0⟩]
private def mask_Up_4_1_8 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8) || ((i == 56)))))
private def pSt_Up_4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247500, 31717840, 11328680, 4817431300)
  | 1 => (198759, 22377212, 8824376, 2956292878)
  | 3 => (198033, 23708608, 8338704, 3370939792)
  | 8 => (124775, 13299775, 4345325, 1695352025)
  | 56 => (178794, 22411312, 6837026, 3380958658)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_8 : checkProfileFor 3301 true 8 4 1 ivs_Up_4_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_8) (mask := mask_Up_4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_253.symm | inr hi => subst hi; exact hyWU_227.symm)
    (by intro i hi; unfold mask_Up_4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_8_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_8_8.symm | inr hi => subst hi; exact hst_Up_4_1_8_56.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_9_0 : statsWU 221 71 32 = (246180, 31424800, 11266684, 4752376420) := by decide +kernel
private theorem hst_Up_4_1_9_1 : statsWU 191 69 32 = (197505, 22136444, 8767033, 2910065422) := by decide +kernel
private theorem hst_Up_4_1_9_3 : statsWU 207 65 32 = (196911, 23475232, 8290271, 3322397584) := by decide +kernel
private theorem hst_Up_4_1_9_64 : statsWU 221 63 28 = (198882, 25015980, 8089956, 3765674418) := by decide +kernel
private def ivs_Up_4_1_9 : List AQInterval := [⟨64,209,6,1176035,1257792,9948538481,9564182137,0⟩,⟨64,210,6,1257793,1299356,0,0,0⟩,⟨64,211,6,1299357,1332055,0,0,0⟩,⟨64,212,6,1332056,1359689,0,0,0⟩,⟨64,213,6,1359690,1385404,0,0,0⟩,⟨64,214,6,1385405,1409215,0,0,0⟩,⟨0,215,6,1409216,1454846,17754334853,17287072205,0⟩,⟨0,216,6,1454847,1518315,217877713,0,0⟩,⟨0,218,6,1518316,1581181,1801860486,1348996234,0⟩,⟨0,220,6,1581182,1634268,3408343367,2948257685,0⟩,⟨0,222,6,1634269,1686422,0,0,0⟩,⟨3,204,5,1686423,1778044,5894229854,5586921682,0⟩,⟨1,195,5,1778045,1866503,9744725821,9434797449,0⟩,⟨1,198,5,1866504,1993007,0,0,0⟩,⟨1,202,5,1993008,2123649,0,0,0⟩,⟨0,227,5,2123650,2274491,9647032576,9260411744,0⟩,⟨1,196,4,2274492,2497447,17702388558,17454960690,0⟩,⟨0,168,0,2497448,4770000,0,0,0⟩]
private def mask_Up_4_1_9 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 64))))
private def pSt_Up_4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (246180, 31424800, 11266684, 4752376420)
  | 1 => (197505, 22136444, 8767033, 2910065422)
  | 3 => (196911, 23475232, 8290271, 3322397584)
  | 64 => (198882, 25015980, 8089956, 3765674418)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_9 : checkProfileFor 3301 true 9 4 1 ivs_Up_4_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_9) (mask := mask_Up_4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_200.symm)
    (by intro i hi; unfold mask_Up_4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_9_3.symm | inr hi => subst hi; exact hst_Up_4_1_9_64.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_10_0 : statsWU 220 71 32 = (244860, 31133080, 11204688, 4687906300) := by decide +kernel
private theorem hst_Up_4_1_10_1 : statsWU 190 69 32 = (196251, 21896930, 8709690, 2864318248) := by decide +kernel
private theorem hst_Up_4_1_10_3 : statsWU 206 65 32 = (195789, 23242978, 8241838, 3274321006) := by decide +kernel
private theorem hst_Up_4_1_10_64 : statsWU 220 63 28 = (197838, 24785256, 8046514, 3714684414) := by decide +kernel
private theorem hst_Up_4_1_10_98 : statsWU 220 68 31 = (227392, 28753840, 9985744, 4321854608) := by decide +kernel
private def ivs_Up_4_1_10 : List AQInterval := [⟨64,214,6,1307106,1372959,0,0,0⟩,⟨98,214,6,1372960,1416276,8851916922,8419591862,0⟩,⟨98,215,6,1416277,1441199,9462408975,9026767377,0⟩,⟨98,216,6,1441200,1482352,0,0,0⟩,⟨0,217,6,1482353,1538082,843369087,394173115,0⟩,⟨0,219,6,1538083,1598303,2365851912,1909434510,0⟩,⟨0,221,6,1598304,1647470,3894334853,3430740485,0⟩,⟨0,223,6,1647471,1698137,0,0,0⟩,⟨3,205,5,1698138,1801325,6548223675,6238289348,0⟩,⟨1,196,5,1801326,1909327,0,0,0⟩,⟨1,199,5,1909328,2016543,0,0,0⟩,⟨0,224,5,2016544,2176487,6330553976,5953306711,0⟩,⟨0,228,5,2176488,2317239,0,0,0⟩,⟨1,197,4,2317240,2523075,18690883276,18441096831,0⟩,⟨1,146,0,2523076,4770000,0,0,0⟩]
private def mask_Up_4_1_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 64) || ((i == 98)))))
private def pSt_Up_4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244860, 31133080, 11204688, 4687906300)
  | 1 => (196251, 21896930, 8709690, 2864318248)
  | 3 => (195789, 23242978, 8241838, 3274321006)
  | 64 => (197838, 24785256, 8046514, 3714684414)
  | 98 => (227392, 28753840, 9985744, 4321854608)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_10 : checkProfileFor 3301 true 10 4 1 ivs_Up_4_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_10) (mask := mask_Up_4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_200.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_10_64.symm | inr hi => subst hi; exact hst_Up_4_1_10_98.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_11_0 : statsWU 219 71 32 = (243540, 30842680, 11142692, 4624018300) := by decide +kernel
private theorem hst_Up_4_1_11_1 : statsWU 189 69 32 = (194997, 21658670, 8652347, 2819048848) := by decide +kernel
private theorem hst_Up_4_1_11_3 : statsWU 205 65 32 = (194667, 23011846, 8193405, 3226707814) := by decide +kernel
private theorem hst_Up_4_1_11_12 : statsWU 199 67 30 = (196137, 22682979, 8450910, 3095920059) := by decide +kernel
private theorem hst_Up_4_1_11_98 : statsWU 219 68 31 = (226176, 28486320, 9931008, 4263000208) := by decide +kernel
private def ivs_Up_4_1_11 : List AQInterval := [⟨98,218,6,1438177,1512711,0,0,0⟩,⟨0,218,6,1512712,1554661,1366860486,914111364,0⟩,⟨0,220,6,1554662,1609959,2805343367,2345417279,0⟩,⟨0,221,6,1609960,1633500,3520834853,3057339338,0⟩,⟨0,222,6,1633501,1659489,0,0,0⟩,⟨3,204,5,1659490,1754648,5718729854,5411468131,0⟩,⟨3,206,5,1754649,1822448,7130217516,6817684030,0⟩,⟨12,204,5,1822449,1937716,0,0,0⟩,⟨1,200,5,1937717,2037612,0,0,0⟩,⟨0,224,5,2037613,2168625,6231553976,5854332913,0⟩,⟨0,228,5,2168626,2309574,0,0,0⟩,⟨1,197,4,2309575,2515642,18389383276,18139676628,0⟩,⟨1,202,4,2515643,2784959,0,0,0⟩,⟨0,168,0,2784960,4770000,0,0,0⟩]
private def mask_Up_4_1_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12) || ((i == 98)))))
private def pSt_Up_4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243540, 30842680, 11142692, 4624018300)
  | 1 => (194997, 21658670, 8652347, 2819048848)
  | 3 => (194667, 23011846, 8193405, 3226707814)
  | 12 => (196137, 22682979, 8450910, 3095920059)
  | 98 => (226176, 28486320, 9931008, 4263000208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_11 : checkProfileFor 3301 true 11 4 1 ivs_Up_4_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_11) (mask := mask_Up_4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Up_4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_11_12.symm | inr hi => subst hi; exact hst_Up_4_1_11_98.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_12_6 : statsWU 243 78 37 = (327180, 45919181, 16512957, 7634033617) := by decide +kernel
private theorem hst_Up_4_1_12_13 : statsWU 218 76 33 = (270776, 34466718, 13187427, 5161166714) := by decide +kernel
private theorem hst_Up_4_1_12_16 : statsWU 234 69 33 = (252229, 33729496, 11286912, 5381897604) := by decide +kernel
private theorem hst_Up_4_1_12_17 : statsWU 234 72 33 = (270640, 36380340, 12594025, 5814445740) := by decide +kernel
private def ivs_Up_4_1_12 : List AQInterval := [⟨16,233,6,1569248,1626983,3027274006,2539752845,0⟩,⟨17,234,6,1626984,1688286,0,0,0⟩,⟨6,242,6,1688287,1763109,13664979261,13057628811,0⟩,⟨6,245,6,1763110,1847078,16601948354,15981550499,0⟩,⟨6,248,6,1847079,1955729,0,0,0⟩,⟨6,251,6,1955730,2038963,217448354,0,0⟩,⟨13,224,5,2038964,2178274,16042957060,15624663568,0⟩,⟨13,228,5,2178275,2348413,1621965029,1210651988,0⟩,⟨13,233,5,2348414,2513934,0,0,0⟩,⟨6,256,5,2513935,2708885,0,0,0⟩,⟨13,227,4,2708886,2984340,19140675211,18808167861,0⟩,⟨6,186,0,2984341,4770000,0,0,0⟩]
private def mask_Up_4_1_12 (i : Nat) : Bool := (i == 6) || ((i == 13) || ((i == 16) || ((i == 17))))
private def pSt_Up_4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (327180, 45919181, 16512957, 7634033617)
  | 13 => (270776, 34466718, 13187427, 5161166714)
  | 16 => (252229, 33729496, 11286912, 5381897604)
  | 17 => (270640, 36380340, 12594025, 5814445740)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_12 : checkProfileFor 3301 true 12 4 1 ivs_Up_4_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_12) (mask := mask_Up_4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_118.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_128.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => subst hi; exact hyWU_148.symm)
    (by intro i hi; unfold mask_Up_4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_12_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_12_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_12_16.symm | inr hi => subst hi; exact hst_Up_4_1_12_17.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_13_6 : statsWU 242 78 37 = (325584, 45531353, 16430326, 7539791413) := by decide +kernel
private theorem hst_Up_4_1_13_13 : statsWU 217 76 33 = (269280, 34140590, 13112440, 5090070810) := by decide +kernel
private def ivs_Up_4_1_13 : List AQInterval := [⟨6,244,6,1700319,1810352,15251958626,14635996055,0⟩,⟨6,246,6,1810353,1884634,0,0,0⟩,⟨6,249,6,1884635,1974603,0,0,0⟩,⟨6,252,6,1974604,2054581,0,0,0⟩,⟨13,225,5,2054582,2204456,16870949121,16449284702,0⟩,⟨13,229,5,2204457,2374035,2578957060,2164227040,0⟩,⟨13,234,5,2374036,2537646,0,0,0⟩,⟨6,256,5,2537647,2701822,0,0,0⟩,⟨13,227,4,2701823,2975282,19026675211,18694198033,0⟩,⟨13,233,4,2975283,3251631,10980662460,10645252643,0⟩,⟨6,186,0,3251632,4770000,0,0,0⟩]
private def mask_Up_4_1_13 (i : Nat) : Bool := (i == 6) || ((i == 13))
private def pSt_Up_4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (325584, 45531353, 16430326, 7539791413)
  | 13 => (269280, 34140590, 13112440, 5090070810)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_13 : checkProfileFor 3301 true 13 4 1 ivs_Up_4_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_13) (mask := mask_Up_4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_118.symm | inr hi => subst hi; exact hyWU_128.symm)
    (by intro i hi; unfold mask_Up_4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_13_6.symm | inr hi => subst hi; exact hst_Up_4_1_13_13.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_14_0 : statsWU 216 71 32 = (239580, 29979400, 10956704, 4435820620) := by decide +kernel
private theorem hst_Up_4_1_14_1 : statsWU 186 69 32 = (191235, 20951414, 8480318, 2686082212) := by decide +kernel
private theorem hst_Up_4_1_14_12 : statsWU 196 67 30 = (192603, 21983247, 8294391, 2957370767) := by decide +kernel
private def ivs_Up_4_1_14 : List AQInterval := [⟨12,206,5,1831390,1972531,0,0,0⟩,⟨12,208,5,1972532,2034026,0,0,0⟩,⟨0,224,5,2034027,2139866,5769553976,5392455189,0⟩,⟨0,227,5,2139867,2234522,8537032576,8150705524,0⟩,⟨1,195,4,2234523,2411983,15123893867,14879256115,0⟩,⟨1,199,4,2411984,2620098,6060893867,5818654789,0⟩,⟨1,204,4,2620099,2843772,0,0,0⟩,⟨1,209,4,2843773,3026283,0,0,0⟩,⟨1,196,3,3026284,3417006,30427039429,30236139597,0⟩,⟨0,168,0,3417007,4770000,0,0,0⟩]
private def mask_Up_4_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239580, 29979400, 10956704, 4435820620)
  | 1 => (191235, 20951414, 8480318, 2686082212)
  | 12 => (192603, 21983247, 8294391, 2957370767)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_14 : checkProfileFor 3301 true 14 4 1 ivs_Up_4_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_14) (mask := mask_Up_4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_14_1.symm | inr hi => subst hi; exact hst_Up_4_1_14_12.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_15_0 : statsWU 215 71 32 = (238260, 29694280, 10894708, 4374234700) := by decide +kernel
private theorem hst_Up_4_1_15_1 : statsWU 185 69 32 = (189981, 20718170, 8422975, 2642698828) := by decide +kernel
private theorem hst_Up_4_1_15_12 : statsWU 195 67 30 = (191425, 21752359, 8242218, 2912116719) := by decide +kernel
private def ivs_Up_4_1_15 : List AQInterval := [⟨12,209,5,1962461,2036344,1583204881,1267123406,0⟩,⟨0,224,5,2036345,2128214,5550553976,5173513151,0⟩,⟨0,227,5,2128215,2223804,8196532576,7810295643,0⟩,⟨1,195,4,2223805,2402280,14739893867,14495357747,0⟩,⟨1,199,4,2402281,2611848,5718893867,5476745305,0⟩,⟨1,204,4,2611849,2835114,0,0,0⟩,⟨1,209,4,2835115,3017625,0,0,0⟩,⟨1,195,3,3017626,3353686,28861043401,28672134921,0⟩,⟨1,201,3,3353687,3767483,14179043401,13994020757,0⟩,⟨0,169,0,3767484,4770000,0,0,0⟩]
private def mask_Up_4_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238260, 29694280, 10894708, 4374234700)
  | 1 => (189981, 20718170, 8422975, 2642698828)
  | 12 => (191425, 21752359, 8242218, 2912116719)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_15 : checkProfileFor 3301 true 15 4 1 ivs_Up_4_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_15) (mask := mask_Up_4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_165.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_4_1_15_1.symm | inr hi => subst hi; exact hst_Up_4_1_15_12.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_16_0 : statsWU 214 71 32 = (236940, 29410480, 10832712, 4313217700) := by decide +kernel
private theorem hst_Up_4_1_16_1 : statsWU 184 69 32 = (188727, 20486180, 8365632, 2599780678) := by decide +kernel
private def ivs_Up_4_1_16 : List AQInterval := [⟨0,226,5,2093532,2183298,6980039685,6596946992,0⟩,⟨0,228,5,2183299,2260017,0,0,0⟩,⟨1,196,4,2260018,2434085,15275388558,15028603036,0⟩,⟨1,200,4,2434086,2642653,6347388558,6102965980,0⟩,⟨1,205,4,2642654,2865699,0,0,0⟩,⟨1,210,4,2865700,3040738,0,0,0⟩,⟨1,196,3,3040739,3393548,29945539429,29754767034,0⟩,⟨1,202,3,3393549,3801863,15379039429,15192122301,0⟩,⟨0,168,0,3801864,4770000,0,0,0⟩]
private def mask_Up_4_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236940, 29410480, 10832712, 4313217700)
  | 1 => (188727, 20486180, 8365632, 2599780678)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_16 : checkProfileFor 3301 true 16 4 1 ivs_Up_4_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_16) (mask := mask_Up_4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_16_0.symm | inr hi => subst hi; exact hst_Up_4_1_16_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_17_0 : statsWU 213 71 32 = (235620, 29128000, 10770716, 4252766980) := by decide +kernel
private theorem hst_Up_4_1_17_1 : statsWU 183 69 32 = (187473, 20255444, 8308289, 2557325254) := by decide +kernel
private def ivs_Up_4_1_17 : List AQInterval := [⟨1,195,4,2224603,2378167,13833893867,13589597535,0⟩,⟨1,198,4,2378168,2551859,3932399202,3692841462,0⟩,⟨1,203,4,2551860,2774865,0,0,0⟩,⟨1,208,4,2774866,2965878,0,0,0⟩,⟨0,233,4,2965879,3176653,3483740309,3181220751,0⟩,⟨1,198,3,3176654,3550615,21112043401,20925185823,0⟩,⟨1,205,3,3550616,3989575,7855039429,7670113653,0⟩,⟨0,168,0,3989576,4770000,0,0,0⟩]
private def mask_Up_4_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235620, 29128000, 10770716, 4252766980)
  | 1 => (187473, 20255444, 8308289, 2557325254)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_17 : checkProfileFor 3301 true 17 4 1 ivs_Up_4_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_17) (mask := mask_Up_4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_17_0.symm | inr hi => subst hi; exact hst_Up_4_1_17_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_18_0 : statsWU 212 71 32 = (234300, 28846840, 10708720, 4192879900) := by decide +kernel
private theorem hst_Up_4_1_18_1 : statsWU 182 69 32 = (186219, 20025962, 8250946, 2515330048) := by decide +kernel
private def ivs_Up_4_1_18 : List AQInterval := [⟨1,198,4,2355674,2541143,3503399202,3263955004,0⟩,⟨1,202,4,2541144,2722705,0,0,0⟩,⟨1,207,4,2722706,2918968,0,0,0⟩,⟨0,232,4,2918969,3132242,2186246044,1886346686,0⟩,⟨1,197,3,3132243,3495041,19576047393,19391181167,0⟩,⟨1,204,3,3495042,3940879,6289043401,6106108977,0⟩,⟨1,189,2,3940880,4770000,51553194272,51418175763,0⟩]
private def mask_Up_4_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234300, 28846840, 10708720, 4192879900)
  | 1 => (186219, 20025962, 8250946, 2515330048)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_18 : checkProfileFor 3301 true 18 4 1 ivs_Up_4_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_18) (mask := mask_Up_4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_18_0.symm | inr hi => subst hi; exact hst_Up_4_1_18_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_19_0 : statsWU 211 71 32 = (232980, 28567000, 10646724, 4133553820) := by decide +kernel
private theorem hst_Up_4_1_19_1 : statsWU 181 69 32 = (184965, 19797734, 8193603, 2473792552) := by decide +kernel
private def ivs_Up_4_1_19 : List AQInterval := [⟨1,201,4,2486745,2652234,5612383276,5366058274,0⟩,⟨1,205,4,2652235,2830784,0,0,0⟩,⟨0,230,4,2830785,3004508,13976234592,13668668370,0⟩,⟨1,195,3,3004509,3322149,27766043401,27577424731,0⟩,⟨1,200,3,3322150,3693781,12052047393,11869172519,0⟩,⟨1,207,3,3693782,4116366,0,0,0⟩,⟨1,191,2,4116367,4770000,45910194272,45776669277,0⟩]
private def mask_Up_4_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232980, 28567000, 10646724, 4133553820)
  | 1 => (184965, 19797734, 8193603, 2473792552)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_19 : checkProfileFor 3301 true 19 4 1 ivs_Up_4_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_19) (mask := mask_Up_4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_19_0.symm | inr hi => subst hi; exact hst_Up_4_1_19_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_20_0 : statsWU 210 71 32 = (231660, 28288480, 10584728, 4074786100) := by decide +kernel
private theorem hst_Up_4_1_20_1 : statsWU 180 69 32 = (183711, 19570760, 8136260, 2432710258) := by decide +kernel
private def ivs_Up_4_1_20 : List AQInterval := [⟨1,206,4,2617816,2853559,0,0,0⟩,⟨0,231,4,2853560,3031557,14763728894,14453692141,0⟩,⟨1,196,3,3031558,3363200,28570039429,28379631083,0⟩,⟨1,201,3,3363201,3733514,13042043401,12857321683,0⟩,⟨1,208,3,3733515,4159411,0,0,0⟩,⟨1,191,2,4159412,4770000,37181699595,37052597974,0⟩]
private def mask_Up_4_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231660, 28288480, 10584728, 4074786100)
  | 1 => (183711, 19570760, 8136260, 2432710258)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_20 : checkProfileFor 3301 true 20 4 1 ivs_Up_4_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_20) (mask := mask_Up_4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_20_0.symm | inr hi => subst hi; exact hst_Up_4_1_20_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_21_0 : statsWU 209 71 32 = (230340, 28011280, 10522732, 4016574100) := by decide +kernel
private theorem hst_Up_4_1_21_1 : statsWU 179 69 32 = (182457, 19345040, 8078917, 2392080658) := by decide +kernel
private def ivs_Up_4_1_21 : List AQInterval := [⟨1,210,4,2748887,2967250,0,0,0⟩,⟨0,233,4,2967251,3145897,2751740309,2449414487,0⟩,⟨1,198,3,3145898,3522194,19880543401,19694011760,0⟩,⟨1,204,3,3522195,3922136,5518043401,5335313035,0⟩,⟨1,211,3,3922137,4289375,0,0,0⟩,⟨1,192,2,4289376,4770000,38606696927,38476158960,0⟩]
private def mask_Up_4_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230340, 28011280, 10522732, 4016574100)
  | 1 => (182457, 19345040, 8078917, 2392080658)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_21 : checkProfileFor 3301 true 21 4 1 ivs_Up_4_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_21) (mask := mask_Up_4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_21_0.symm | inr hi => subst hi; exact hst_Up_4_1_21_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_22_0 : statsWU 208 71 32 = (229020, 27735400, 10460736, 3958915180) := by decide +kernel
private theorem hst_Up_4_1_22_1 : statsWU 178 69 32 = (181203, 19120574, 8021574, 2351901244) := by decide +kernel
private def ivs_Up_4_1_22 : List AQInterval := [⟨0,231,4,2879958,3058234,411751796,114605633,0⟩,⟨1,196,3,3058235,3410586,17198551404,17015906790,0⟩,⟨1,202,3,3410587,3822195,2764051404,2585227121,0⟩,⟨1,209,3,3822196,4192051,0,0,0⟩,⟨1,191,2,4192052,4770000,36965699595,36836655142,0⟩]
private def mask_Up_4_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229020, 27735400, 10460736, 3958915180)
  | 1 => (181203, 19120574, 8021574, 2351901244)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_22 : checkProfileFor 3301 true 22 4 1 ivs_Up_4_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_22) (mask := mask_Up_4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_22_0.symm | inr hi => subst hi; exact hst_Up_4_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_23_1 : statsWU 177 69 32 = (179949, 18897362, 7964231, 2312169508) := by decide +kernel
private def ivs_Up_4_1_23 : List AQInterval := [⟨1,195,3,3011029,3285867,26078543401,25890371356,0⟩,⟨1,200,3,3285868,3665772,10820547393,10637998456,0⟩,⟨1,207,3,3665773,4084428,0,0,0⟩,⟨1,214,3,4084429,4401927,0,0,0⟩,⟨1,193,2,4401928,4770000,31322699595,31195148656,0⟩]
private def mask_Up_4_1_23 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (179949, 18897362, 7964231, 2312169508)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_23 : checkProfileFor 3301 true 23 4 1 ivs_Up_4_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_23) (mask := mask_Up_4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_24_0 : statsWU 206 71 32 = (226380, 27187600, 10336744, 3845246020) := by decide +kernel
private theorem hst_Up_4_1_24_1 : statsWU 176 69 32 = (178695, 18675404, 7906888, 2272882942) := by decide +kernel
private def ivs_Up_4_1_24 : List AQInterval := [⟨1,197,3,3142100,3446856,17503047393,17318729821,0⟩,⟨1,203,3,3446857,3856800,3296547393,3115989808,0⟩,⟨1,210,3,3856801,4220418,0,0,0⟩,⟨0,237,3,4220419,4600695,3636932377,3410623321,0⟩,⟨1,195,2,4600696,4770000,25679699595,25553642170,0⟩]
private def mask_Up_4_1_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226380, 27187600, 10336744, 3845246020)
  | 1 => (178695, 18675404, 7906888, 2272882942)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_24 : checkProfileFor 3301 true 24 4 1 ivs_Up_4_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_24) (mask := mask_Up_4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_24_0.symm | inr hi => subst hi; exact hst_Up_4_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_25_1 : statsWU 175 69 32 = (177441, 18454700, 7849545, 2234039038) := by decide +kernel
private def ivs_Up_4_1_25 : List AQInterval := [⟨1,200,3,3273171,3650296,9979047393,9796721173,0⟩,⟨1,206,3,3650297,4015990,0,0,0⟩,⟨1,213,3,4015991,4340010,0,0,0⟩,⟨1,192,2,4340011,4770000,29563202275,29437180977,0⟩]
private def mask_Up_4_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177441, 18454700, 7849545, 2234039038)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_25 : checkProfileFor 3301 true 25 4 1 ivs_Up_4_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_25) (mask := mask_Up_4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_26_1 : statsWU 174 69 32 = (176187, 18235250, 7792202, 2195635288) := by decide +kernel
private def ivs_Up_4_1_26 : List AQInterval := [⟨1,202,3,3404242,3737604,11491039429,11305151325,0⟩,⟨1,208,3,3737605,4105227,0,0,0⟩,⟨1,215,3,4105228,4409176,0,0,0⟩,⟨1,193,2,4409177,4770000,30848699595,30721274108,0⟩]
private def mask_Up_4_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176187, 18235250, 7792202, 2195635288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_26 : checkProfileFor 3301 true 26 4 1 ivs_Up_4_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_26) (mask := mask_Up_4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_27_0 : statsWU 203 71 32 = (222420, 26375800, 10150756, 3678824380) := by decide +kernel
private theorem hst_Up_4_1_27_1 : statsWU 173 69 32 = (174933, 18017054, 7734859, 2157669184) := by decide +kernel
private def ivs_Up_4_1_27 : List AQInterval := [⟨1,204,3,3535313,3881181,2977043401,2794985553,0⟩,⟨1,211,3,3881182,4234402,0,0,0⟩,⟨0,237,3,4234403,4579736,3270932377,3044720189,0⟩,⟨1,195,2,4579737,4770000,25205699595,25079767622,0⟩]
private def mask_Up_4_1_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222420, 26375800, 10150756, 3678824380)
  | 1 => (174933, 18017054, 7734859, 2157669184)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_27 : checkProfileFor 3301 true 27 4 1 ivs_Up_4_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_27) (mask := mask_Up_4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_27_0.symm | inr hi => subst hi; exact hst_Up_4_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_28_1 : statsWU 172 69 32 = (173679, 17800112, 7677516, 2120138218) := by decide +kernel
private def ivs_Up_4_1_28 : List AQInterval := [⟨1,206,3,3666384,3985055,0,0,0⟩,⟨1,212,3,3985056,4264701,0,0,0⟩,⟨1,191,2,4264702,4770000,35801699595,35672963214,0⟩]
private def mask_Up_4_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173679, 17800112, 7677516, 2120138218)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_28 : checkProfileFor 3301 true 28 4 1 ivs_Up_4_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_28) (mask := mask_Up_4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_29_0 : statsWU 201 71 32 = (219780, 25841200, 10026764, 3570567220) := by decide +kernel
private theorem hst_Up_4_1_29_1 : statsWU 171 69 32 = (172425, 17584424, 7620173, 2083039882) := by decide +kernel
private def ivs_Up_4_1_29 : List AQInterval := [⟨1,209,3,3797455,4115796,0,0,0⟩,⟨0,235,3,4115797,4418722,11820928082,11590747879,0⟩,⟨1,193,2,4418723,4770000,30158699595,30031456728,0⟩]
private def mask_Up_4_1_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219780, 25841200, 10026764, 3570567220)
  | 1 => (172425, 17584424, 7620173, 2083039882)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_29 : checkProfileFor 3301 true 29 4 1 ivs_Up_4_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_29) (mask := mask_Up_4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_29_0.symm | inr hi => subst hi; exact hst_Up_4_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_30_0 : statsWU 200 71 32 = (218460, 25575880, 9964768, 3517237900) := by decide +kernel
private theorem hst_Up_4_1_30_1 : statsWU 170 69 32 = (171171, 17369990, 7562830, 2046371668) := by decide +kernel
private def ivs_Up_4_1_30 : List AQInterval := [⟨1,212,3,3928526,4230963,0,0,0⟩,⟨0,237,3,4230964,4558917,2679932377,2453876607,0⟩,⟨1,195,2,4558918,4770000,24515699595,24389950242,0⟩]
private def mask_Up_4_1_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218460, 25575880, 9964768, 3517237900)
  | 1 => (171171, 17369990, 7562830, 2046371668)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_30 : checkProfileFor 3301 true 30 4 1 ivs_Up_4_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_30) (mask := mask_Up_4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_30_0.symm | inr hi => subst hi; exact hst_Up_4_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_31_0 : statsWU 199 71 32 = (217140, 25311880, 9902772, 3464437900) := by decide +kernel
private theorem hst_Up_4_1_31_1 : statsWU 169 69 32 = (169917, 17156810, 7505487, 2010131068) := by decide +kernel
private def ivs_Up_4_1_31 : List AQInterval := [⟨0,234,3,4059597,4357728,10053932377,9825924955,0⟩,⟨1,192,2,4357729,4770000,28250702275,28125028352,0⟩]
private def mask_Up_4_1_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217140, 25311880, 9902772, 3464437900)
  | 1 => (169917, 17156810, 7505487, 2010131068)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_31 : checkProfileFor 3301 true 31 4 1 ivs_Up_4_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_31) (mask := mask_Up_4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_31_0.symm | inr hi => subst hi; exact hst_Up_4_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_32_0 : statsWU 198 71 32 = (215820, 25049200, 9840776, 3412164580) := by decide +kernel
private theorem hst_Up_4_1_32_1 : statsWU 168 69 32 = (168663, 16944884, 7448144, 1974315574) := by decide +kernel
private def ivs_Up_4_1_32 : List AQInterval := [⟨0,237,3,4190668,4543696,2133932377,1908021115,0⟩,⟨1,195,2,4543697,4770000,23915699595,23790109042,0⟩]
private def mask_Up_4_1_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_4_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215820, 25049200, 9840776, 3412164580)
  | 1 => (168663, 16944884, 7448144, 1974315574)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_32 : checkProfileFor 3301 true 32 4 1 ivs_Up_4_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_32) (mask := mask_Up_4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_157.symm | inr hi => subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_4_1_32_0.symm | inr hi => subst hi; exact hst_Up_4_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_33_1 : statsWU 167 69 32 = (167409, 16734212, 7390801, 1938922678) := by decide +kernel
private def ivs_Up_4_1_33 : List AQInterval := [⟨1,192,2,4321739,4770000,27589202275,27463703429,0⟩]
private def mask_Up_4_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (167409, 16734212, 7390801, 1938922678)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_33 : checkProfileFor 3301 true 33 4 1 ivs_Up_4_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_33) (mask := mask_Up_4_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_4_1_34_1 : statsWU 166 69 32 = (166155, 16524794, 7333458, 1903949872) := by decide +kernel
private def ivs_Up_4_1_34 : List AQInterval := [⟨1,193,2,4452810,4770000,28418699595,28291917248,0⟩]
private def mask_Up_4_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_4_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166155, 16524794, 7333458, 1903949872)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_4_1_34 : checkProfileFor 3301 true 34 4 1 ivs_Up_4_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_4_1) (ySt := yStLit) (pSt := pSt_Up_4_1_34) (mask := mask_Up_4_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_165.symm)
    (by intro i hi; unfold mask_Up_4_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_4_1_34_1.symm)
    (by decide +kernel)

theorem groupUp_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Up_4_1_3, hpr_Up_4_1_3⟩
  | 4 => exact ⟨ivs_Up_4_1_4, hpr_Up_4_1_4⟩
  | 5 => exact ⟨ivs_Up_4_1_5, hpr_Up_4_1_5⟩
  | 6 => exact ⟨ivs_Up_4_1_6, hpr_Up_4_1_6⟩
  | 7 => exact ⟨ivs_Up_4_1_7, hpr_Up_4_1_7⟩
  | 8 => exact ⟨ivs_Up_4_1_8, hpr_Up_4_1_8⟩
  | 9 => exact ⟨ivs_Up_4_1_9, hpr_Up_4_1_9⟩
  | 10 => exact ⟨ivs_Up_4_1_10, hpr_Up_4_1_10⟩
  | 11 => exact ⟨ivs_Up_4_1_11, hpr_Up_4_1_11⟩
  | 12 => exact ⟨ivs_Up_4_1_12, hpr_Up_4_1_12⟩
  | 13 => exact ⟨ivs_Up_4_1_13, hpr_Up_4_1_13⟩
  | 14 => exact ⟨ivs_Up_4_1_14, hpr_Up_4_1_14⟩
  | 15 => exact ⟨ivs_Up_4_1_15, hpr_Up_4_1_15⟩
  | 16 => exact ⟨ivs_Up_4_1_16, hpr_Up_4_1_16⟩
  | 17 => exact ⟨ivs_Up_4_1_17, hpr_Up_4_1_17⟩
  | 18 => exact ⟨ivs_Up_4_1_18, hpr_Up_4_1_18⟩
  | 19 => exact ⟨ivs_Up_4_1_19, hpr_Up_4_1_19⟩
  | 20 => exact ⟨ivs_Up_4_1_20, hpr_Up_4_1_20⟩
  | 21 => exact ⟨ivs_Up_4_1_21, hpr_Up_4_1_21⟩
  | 22 => exact ⟨ivs_Up_4_1_22, hpr_Up_4_1_22⟩
  | 23 => exact ⟨ivs_Up_4_1_23, hpr_Up_4_1_23⟩
  | 24 => exact ⟨ivs_Up_4_1_24, hpr_Up_4_1_24⟩
  | 25 => exact ⟨ivs_Up_4_1_25, hpr_Up_4_1_25⟩
  | 26 => exact ⟨ivs_Up_4_1_26, hpr_Up_4_1_26⟩
  | 27 => exact ⟨ivs_Up_4_1_27, hpr_Up_4_1_27⟩
  | 28 => exact ⟨ivs_Up_4_1_28, hpr_Up_4_1_28⟩
  | 29 => exact ⟨ivs_Up_4_1_29, hpr_Up_4_1_29⟩
  | 30 => exact ⟨ivs_Up_4_1_30, hpr_Up_4_1_30⟩
  | 31 => exact ⟨ivs_Up_4_1_31, hpr_Up_4_1_31⟩
  | 32 => exact ⟨ivs_Up_4_1_32, hpr_Up_4_1_32⟩
  | 33 => exact ⟨ivs_Up_4_1_33, hpr_Up_4_1_33⟩
  | 34 => exact ⟨ivs_Up_4_1_34, hpr_Up_4_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
