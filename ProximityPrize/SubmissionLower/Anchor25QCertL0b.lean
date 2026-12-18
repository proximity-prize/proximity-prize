import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Lo_2_1_b (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 2 => (yB142, yT142)
  | 7 => (yB167, yT167)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Lo_2_1_b_8_2 : statsWU 209 73 33 = (241859, 29523526, 11353637, 4239057814) := by decide +kernel
private theorem hst_Lo_2_1_b_8_7 : statsWU 202 69 30 = (208940, 24574940, 9242340, 3406969440) := by decide +kernel
private def ivs_Lo_2_1_b_8 : List AQInterval := [⟨2,217,10,1049624,1064341,36630168281,35899340112,0⟩,⟨2,218,10,1064342,1077658,38662154400,37925613798,0⟩,⟨2,219,10,1077659,1099646,0,0,0⟩,⟨7,209,9,1099647,1147436,594637385,53620077,0⟩,⟨7,211,9,1147437,1189450,5222614375,4672002768,0⟩,⟨2,218,9,1189451,1228932,40618382916,39972369033,0⟩,⟨2,220,9,1228933,1265271,45998357674,45341788752,0⟩,⟨2,222,9,1265272,1312363,0,0,0⟩,⟨2,225,9,1312364,1372732,0,0,0⟩,⟨2,220,8,1372733,1443702,61862556926,61283516546,0⟩,⟨2,223,8,1443703,1528568,0,0,0⟩,⟨2,227,8,1528569,1616705,10126568199,9557137998,0⟩,⟨2,231,8,1616706,1696166,0,0,0⟩,⟨2,225,7,1696167,1811412,43338752096,42839032713,0⟩,⟨2,159,0,1811413,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_8 (i : Nat) : Bool := (i == 2) || ((i == 7))
private def pSt_Lo_2_1_b_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (241859, 29523526, 11353637, 4239057814)
  | 7 => (208940, 24574940, 9242340, 3406969440)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_8 : checkProfileFor 2550 false 8 2 1 ivs_Lo_2_1_b_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_8) (mask := mask_Lo_2_1_b_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_142.symm | inr hi => subst hi; exact hyWU_167.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Lo_2_1_b_8_2.symm | inr hi => subst hi; exact hst_Lo_2_1_b_8_7.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_9_2 : statsWU 208 73 33 = (240465, 29232180, 11286300, 4178166500) := by decide +kernel
private def ivs_Lo_2_1_b_9 : List AQInterval := [⟨2,218,9,1180695,1224770,38162382916,37516612791,0⟩,⟨2,220,9,1224771,1261563,43010357674,42354085311,0⟩,⟨2,222,9,1261564,1307611,0,0,0⟩,⟨2,224,9,1307612,1348877,0,0,0⟩,⟨2,219,8,1348878,1419134,56770568199,56196508581,0⟩,⟨2,222,8,1419135,1481148,65722534539,65134223415,0⟩,⟨2,225,8,1481149,1573658,1998590890,1438975720,0⟩,⟨2,229,8,1573659,1652170,14890545705,14311712559,0⟩,⟨2,223,7,1652171,1760267,34782771994,34291801300,0⟩,⟨2,227,7,1760268,1854793,49458732366,48950572763,0⟩,⟨2,231,7,1854794,1973318,0,0,0⟩,⟨2,158,0,1973319,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_9 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (240465, 29232180, 11286300, 4178166500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_9 : checkProfileFor 2550 false 9 2 1 ivs_Lo_2_1_b_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_9) (mask := mask_Lo_2_1_b_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_9_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_10_2 : statsWU 207 73 33 = (239071, 28942228, 11218963, 4117856484) := by decide +kernel
private def ivs_Lo_2_1_b_10 : List AQInterval := [⟨2,225,9,1311766,1362344,0,0,0⟩,⟨2,219,8,1362345,1415944,54682568199,54108715815,0⟩,⟨2,222,8,1415945,1478286,62914534539,62326502109,0⟩,⟨2,225,8,1478287,1571274,522590890,0,0⟩,⟨2,229,8,1571275,1650026,12574545705,11995942422,0⟩,⟨2,223,7,1650027,1757786,33714771994,33223907299,0⟩,⟨2,227,7,1757787,1852982,47706732366,47198746649,0⟩,⟨2,231,7,1852983,1970399,0,0,0⟩,⟨2,235,7,1970400,2060313,8522722570,8014736853,0⟩,⟨2,227,6,2060314,2200604,46970934600,46543308829,0⟩,⟨2,159,0,2200605,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_10 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (239071, 28942228, 11218963, 4117856484)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_10 : checkProfileFor 2550 false 10 2 1 ivs_Lo_2_1_b_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_10) (mask := mask_Lo_2_1_b_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_10_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_11_2 : statsWU 206 73 33 = (237677, 28653670, 11151626, 4058124978) := by decide +kernel
private def ivs_Lo_2_1_b_11 : List AQInterval := [⟨2,223,8,1442837,1517834,0,0,0⟩,⟨2,226,8,1517835,1589708,1690579521,1126481427,0⟩,⟨2,229,8,1589709,1647729,10018545705,9440196105,0⟩,⟨2,223,7,1647730,1755192,32490771994,32000028781,0⟩,⟨2,227,7,1755193,1850909,45758732366,45250939988,0⟩,⟨2,231,7,1850910,1967282,0,0,0⟩,⟨2,235,7,1967283,2058622,6574722570,6066930192,0⟩,⟨2,227,6,2058623,2198766,45974934600,45547407682,0⟩,⟨2,232,6,2198767,2363081,3886943129,3466979458,0⟩,⟨2,159,0,2363082,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_11 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (237677, 28653670, 11151626, 4058124978)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_11 : checkProfileFor 2550 false 11 2 1 ivs_Lo_2_1_b_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_11) (mask := mask_Lo_2_1_b_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_11_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_12_2 : statsWU 205 73 33 = (236283, 28366506, 11084289, 3998969194) := by decide +kernel
private def ivs_Lo_2_1_b_12 : List AQInterval := [⟨2,229,8,1573908,1645247,7210545705,6632474799,0⟩,⟨2,223,7,1645248,1752456,31102771994,30612166540,0⟩,⟨2,227,7,1752457,1848509,43602732366,43095153971,0⟩,⟨2,231,7,1848510,1963942,0,0,0⟩,⟨2,235,7,1963943,2056841,4418722570,3911144175,0⟩,⟨2,227,6,2056842,2196873,44838934600,44411520430,0⟩,⟨2,232,6,2196874,2361429,3022943129,2603065210,0⟩,⟨2,237,6,2361430,2493131,0,0,0⟩,⟨2,228,5,2493132,2697577,85555094514,85187125139,0⟩,⟨2,159,0,2697578,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_12 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (236283, 28366506, 11084289, 3998969194)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_12 : checkProfileFor 2550 false 12 2 1 ivs_Lo_2_1_b_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_12) (mask := mask_Lo_2_1_b_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_12_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_13_2 : statsWU 204 73 33 = (234889, 28080736, 11016952, 3940386344) := by decide +kernel
private def ivs_Lo_2_1_b_13 : List AQInterval := [⟨2,225,7,1704979,1799844,35462752096,34963814406,0⟩,⟨2,229,7,1799845,1909573,0,0,0⟩,⟨2,233,7,1909574,2009281,0,0,0⟩,⟨2,225,6,2009282,2137809,36274951691,35855172625,0⟩,⟨2,230,6,2137810,2272346,54330909231,53892481487,0⟩,⟨2,234,6,2272347,2410483,9578926106,9151639373,0⟩,⟨2,239,6,2410484,2541547,0,0,0⟩,⟨2,229,5,2541548,2759874,34939122826,34587416953,0⟩,⟨2,159,0,2759875,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_13 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (234889, 28080736, 11016952, 3940386344)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_13 : checkProfileFor 2550 false 13 2 1 ivs_Lo_2_1_b_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_13) (mask := mask_Lo_2_1_b_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_13_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_14_2 : statsWU 203 73 33 = (233495, 27796360, 10949615, 3882373640) := by decide +kernel
private def ivs_Lo_2_1_b_14 : List AQInterval := [⟨2,230,7,1836050,1931163,0,0,0⟩,⟨2,234,7,1931164,2028323,0,0,0⟩,⟨2,226,6,2028324,2164807,38638943129,38215530322,0⟩,⟨2,231,6,2164808,2327963,0,0,0⟩,⟨2,236,6,2327964,2455995,15298909231,14864355413,0⟩,⟨2,226,5,2455996,2625540,75027108610,74665780251,0⟩,⟨2,231,5,2625541,2820336,42603108610,42244998333,0⟩,⟨2,237,5,2820337,3035200,14347101546,13988991269,0⟩,⟨2,159,0,3035201,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_14 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (233495, 27796360, 10949615, 3882373640)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_14 : checkProfileFor 2550 false 14 2 1 ivs_Lo_2_1_b_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_14) (mask := mask_Lo_2_1_b_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_14_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_15_2 : statsWU 202 73 33 = (232101, 27513378, 10882278, 3824928294) := by decide +kernel
private def ivs_Lo_2_1_b_15 : List AQInterval := [⟨2,236,7,1967121,2067879,0,0,0⟩,⟨2,227,6,2067880,2190558,40498934600,40071951175,0⟩,⟨2,232,6,2190559,2355125,0,0,0⟩,⟨2,237,6,2355126,2485671,0,0,0⟩,⟨2,227,5,2485672,2654032,77759101546,77394697628,0⟩,⟨2,232,5,2654033,2848187,45607101546,45245888714,0⟩,⟨2,237,5,2848188,3033815,13315101546,12957093695,0⟩,⟨2,226,4,3033816,3340914,106139278411,105842273183,0⟩,⟨2,160,0,3340915,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_15 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (232101, 27513378, 10882278, 3824928294)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_15 : checkProfileFor 2550 false 15 2 1 ivs_Lo_2_1_b_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_15) (mask := mask_Lo_2_1_b_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_15_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_16_2 : statsWU 201 73 33 = (230707, 27231790, 10814941, 3768047518) := by decide +kernel
private def ivs_Lo_2_1_b_16 : List AQInterval := [⟨2,228,6,2098192,2215130,41790926106,41360442332,0⟩,⟨2,232,6,2215131,2351371,0,0,0⟩,⟨2,237,6,2351372,2482528,0,0,0⟩,⟨2,227,5,2482529,2652305,76307101546,75942841739,0⟩,⟨2,232,5,2652306,2846574,44303101546,43942018136,0⟩,⟨2,237,5,2846575,3032410,12151101546,11793209222,0⟩,⟨2,243,5,3032411,3219530,0,0,0⟩,⟨2,230,4,3219531,3521964,78259278411,77965040273,0⟩,⟨2,159,0,3521965,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_16 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (230707, 27231790, 10814941, 3768047518)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_16 : checkProfileFor 2550 false 16 2 1 ivs_Lo_2_1_b_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_16) (mask := mask_Lo_2_1_b_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_16_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_17_2 : statsWU 200 73 33 = (229313, 26951596, 10747604, 3711728524) := by decide +kernel
private def ivs_Lo_2_1_b_17 : List AQInterval := [⟨2,233,6,2229263,2376748,0,0,0⟩,⟨2,238,6,2376749,2503582,0,0,0⟩,⟨2,228,5,2503583,2679915,78255094514,77887849664,0⟩,⟨2,233,5,2679916,2873563,46571094514,46206994301,0⟩,⟨2,238,5,2873564,3067123,0,0,0⟩,⟨2,244,5,3067124,3245322,0,0,0⟩,⟨2,230,4,3245323,3561418,32299301110,32018636005,0⟩,⟨2,159,0,3561419,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_17 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (229313, 26951596, 10747604, 3711728524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_17 : checkProfileFor 2550 false 17 2 1 ivs_Lo_2_1_b_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_17) (mask := mask_Lo_2_1_b_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_17_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_18_2 : statsWU 199 73 33 = (227919, 26672796, 10680267, 3655968524) := by decide +kernel
private def ivs_Lo_2_1_b_18 : List AQInterval := [⟨2,237,6,2360334,2475368,0,0,0⟩,⟨2,227,5,2475369,2648642,72927101546,72563177204,0⟩,⟨2,232,5,2648643,2843147,41243101546,40882321841,0⟩,⟨2,237,5,2843148,3029302,9395101546,9037482755,0⟩,⟨2,243,5,3029303,3212659,0,0,0⟩,⟨2,229,4,3212660,3475590,72023284050,71731903518,0⟩,⟨2,235,4,3475591,3784665,8939295401,8658682303,0⟩,⟨2,159,0,3784666,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_18 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (227919, 26672796, 10680267, 3655968524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_18 : checkProfileFor 2550 false 18 2 1 ivs_Lo_2_1_b_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_18) (mask := mask_Lo_2_1_b_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_18_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_19_2 : statsWU 198 73 33 = (226525, 26395390, 10612930, 3600764730) := by decide +kernel
private def ivs_Lo_2_1_b_19 : List AQInterval := [⟨2,227,5,2491405,2646658,70983101546,70619370146,0⟩,⟨2,232,5,2646659,2841293,39471101546,39110497712,0⟩,⟨2,237,5,2841294,3027580,7787101546,7429642349,0⟩,⟨2,243,5,3027581,3208689,0,0,0⟩,⟨2,229,4,3208690,3474116,70999284050,70708005150,0⟩,⟨2,235,4,3474117,3783160,8327295401,8046743044,0⟩,⟨2,158,0,3783161,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_19 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (226525, 26395390, 10612930, 3600764730)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_19 : checkProfileFor 2550 false 19 2 1 ivs_Lo_2_1_b_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_19) (mask := mask_Lo_2_1_b_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_19_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_20_2 : statsWU 197 73 33 = (225131, 26119378, 10545593, 3546114354) := by decide +kernel
private def ivs_Lo_2_1_b_20 : List AQInterval := [⟨2,231,5,2622476,2809320,34271108610,33913825284,0⟩,⟨2,236,5,2809321,2997611,2587108610,2232969921,0⟩,⟨2,242,5,2997612,3175778,0,0,0⟩,⟨2,228,4,3175779,3436999,65775289714,65486777904,0⟩,⟨2,234,4,3437000,3745855,3283301110,3005515843,0⟩,⟨2,242,4,3745856,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_20 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (225131, 26119378, 10545593, 3546114354)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_20 : checkProfileFor 2550 false 20 2 1 ivs_Lo_2_1_b_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_20) (mask := mask_Lo_2_1_b_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_20_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_21_2 : statsWU 196 73 33 = (223737, 25844760, 10478256, 3492014608) := by decide +kernel
private def ivs_Lo_2_1_b_21 : List AQInterval := [⟨2,235,5,2753547,2962550,0,0,0⟩,⟨2,241,5,2962551,3142892,0,0,0⟩,⟨2,228,4,3142893,3435343,64631289714,64342891446,0⟩,⟨2,234,4,3435344,3744255,2579301110,2301585715,0⟩,⟨2,242,4,3744256,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_21 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (223737, 25844760, 10478256, 3492014608)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_21 : checkProfileFor 2550 false 21 2 1 ivs_Lo_2_1_b_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_21) (mask := mask_Lo_2_1_b_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_21_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_22_2 : statsWU 195 73 33 = (222343, 25571536, 10410919, 3438462704) := by decide +kernel
private def ivs_Lo_2_1_b_22 : List AQInterval := [⟨2,238,5,2884618,3052150,0,0,0⟩,⟨2,225,4,3052151,3316837,51663306840,51382994668,0⟩,⟨2,232,4,3316838,3626896,36751289714,36465658536,0⟩,⟨2,239,4,3626897,3934791,0,0,0⟩,⟨2,246,4,3934792,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_22 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222343, 25571536, 10410919, 3438462704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_22 : checkProfileFor 2550 false 22 2 1 ivs_Lo_2_1_b_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_22) (mask := mask_Lo_2_1_b_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_22_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_23_2 : statsWU 194 73 33 = (220949, 25299706, 10343582, 3385455854) := by decide +kernel
private def ivs_Lo_2_1_b_23 : List AQInterval := [⟨2,225,4,3015689,3269591,91823284050,91529938368,0⟩,⟨2,231,4,3269592,3588585,31619295401,31336431313,0⟩,⟨2,238,4,3588586,3894305,0,0,0⟩,⟨2,245,4,3894306,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_23 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220949, 25299706, 10343582, 3385455854)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_23 : checkProfileFor 2550 false 23 2 1 ivs_Lo_2_1_b_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_23) (mask := mask_Lo_2_1_b_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_23_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_24_2 : statsWU 193 73 33 = (219555, 25029270, 10276245, 3332991270) := by decide +kernel
private def ivs_Lo_2_1_b_24 : List AQInterval := [⟨2,228,4,3146760,3430027,60411289714,60123310281,0⟩,⟨2,234,4,3430028,3738527,0,0,0⟩,⟨2,242,4,3738528,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_24 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (219555, 25029270, 10276245, 3332991270)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_24 : checkProfileFor 2550 false 24 2 1 ivs_Lo_2_1_b_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_24) (mask := mask_Lo_2_1_b_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_24_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_25_2 : statsWU 192 73 33 = (218161, 24760228, 10208908, 3281066164) := by decide +kernel
private def ivs_Lo_2_1_b_25 : List AQInterval := [⟨2,231,4,3277831,3584697,28943295401,28660696906,0⟩,⟨2,238,4,3584698,3888261,0,0,0⟩,⟨2,245,4,3888262,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_25 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (218161, 24760228, 10208908, 3281066164)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_25 : checkProfileFor 2550 false 25 2 1 ivs_Lo_2_1_b_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_25) (mask := mask_Lo_2_1_b_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_25_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_26_2 : statsWU 191 73 33 = (216767, 24492580, 10141571, 3229677748) := by decide +kernel
private def ivs_Lo_2_1_b_26 : List AQInterval := [⟨2,234,4,3408902,3730877,0,0,0⟩,⟨2,241,4,3730878,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_26 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (216767, 24492580, 10141571, 3229677748)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_26 : checkProfileFor 2550 false 26 2 1 ivs_Lo_2_1_b_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_26) (mask := mask_Lo_2_1_b_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_26_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_27_2 : statsWU 190 73 33 = (215373, 24226326, 10074234, 3178823234) := by decide +kernel
private def ivs_Lo_2_1_b_27 : List AQInterval := [⟨2,236,4,3539973,3804607,2959289714,2677012392,0⟩,⟨2,243,4,3804608,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_27 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (215373, 24226326, 10074234, 3178823234)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_27 : checkProfileFor 2550 false 27 2 1 ivs_Lo_2_1_b_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_27) (mask := mask_Lo_2_1_b_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_27_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_28_2 : statsWU 189 73 33 = (213979, 23961466, 10006897, 3128499834) := by decide +kernel
private def ivs_Lo_2_1_b_28 : List AQInterval := [⟨2,240,4,3671044,3948972,0,0,0⟩,⟨2,223,3,3948973,3970000,69747477975,69533311561,0⟩]
private def mask_Lo_2_1_b_28 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (213979, 23961466, 10006897, 3128499834)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_28 : checkProfileFor 2550 false 28 2 1 ivs_Lo_2_1_b_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_28) (mask := mask_Lo_2_1_b_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_28_2.symm)
    (by decide +kernel)

private theorem hst_Lo_2_1_b_29_2 : statsWU 188 73 33 = (212585, 23698000, 9939560, 3078704760) := by decide +kernel
private def ivs_Lo_2_1_b_29 : List AQInterval := [⟨2,243,4,3802115,3970000,0,0,0⟩]
private def mask_Lo_2_1_b_29 (i : Nat) : Bool := (i == 2)
private def pSt_Lo_2_1_b_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (212585, 23698000, 9939560, 3078704760)
  | _ => (0, 0, 0, 0)
private theorem hpr_Lo_2_1_b_29 : checkProfileFor 2550 false 29 2 1 ivs_Lo_2_1_b_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Lo_2_1_b) (ySt := yStLit) (pSt := pSt_Lo_2_1_b_29) (mask := mask_Lo_2_1_b_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Lo_2_1_b_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_142.symm)
    (by intro i hi; unfold mask_Lo_2_1_b_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Lo_2_1_b_29_2.symm)
    (by decide +kernel)

theorem groupLo_2_1_b_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 29) :
    ∃ ivs : List AQInterval, checkProfileFor 2550 false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_Lo_2_1_b_8, hpr_Lo_2_1_b_8⟩
  | 9 => exact ⟨ivs_Lo_2_1_b_9, hpr_Lo_2_1_b_9⟩
  | 10 => exact ⟨ivs_Lo_2_1_b_10, hpr_Lo_2_1_b_10⟩
  | 11 => exact ⟨ivs_Lo_2_1_b_11, hpr_Lo_2_1_b_11⟩
  | 12 => exact ⟨ivs_Lo_2_1_b_12, hpr_Lo_2_1_b_12⟩
  | 13 => exact ⟨ivs_Lo_2_1_b_13, hpr_Lo_2_1_b_13⟩
  | 14 => exact ⟨ivs_Lo_2_1_b_14, hpr_Lo_2_1_b_14⟩
  | 15 => exact ⟨ivs_Lo_2_1_b_15, hpr_Lo_2_1_b_15⟩
  | 16 => exact ⟨ivs_Lo_2_1_b_16, hpr_Lo_2_1_b_16⟩
  | 17 => exact ⟨ivs_Lo_2_1_b_17, hpr_Lo_2_1_b_17⟩
  | 18 => exact ⟨ivs_Lo_2_1_b_18, hpr_Lo_2_1_b_18⟩
  | 19 => exact ⟨ivs_Lo_2_1_b_19, hpr_Lo_2_1_b_19⟩
  | 20 => exact ⟨ivs_Lo_2_1_b_20, hpr_Lo_2_1_b_20⟩
  | 21 => exact ⟨ivs_Lo_2_1_b_21, hpr_Lo_2_1_b_21⟩
  | 22 => exact ⟨ivs_Lo_2_1_b_22, hpr_Lo_2_1_b_22⟩
  | 23 => exact ⟨ivs_Lo_2_1_b_23, hpr_Lo_2_1_b_23⟩
  | 24 => exact ⟨ivs_Lo_2_1_b_24, hpr_Lo_2_1_b_24⟩
  | 25 => exact ⟨ivs_Lo_2_1_b_25, hpr_Lo_2_1_b_25⟩
  | 26 => exact ⟨ivs_Lo_2_1_b_26, hpr_Lo_2_1_b_26⟩
  | 27 => exact ⟨ivs_Lo_2_1_b_27, hpr_Lo_2_1_b_27⟩
  | 28 => exact ⟨ivs_Lo_2_1_b_28, hpr_Lo_2_1_b_28⟩
  | 29 => exact ⟨ivs_Lo_2_1_b_29, hpr_Lo_2_1_b_29⟩
  | _ + 30 => omega


end Koala7000.Anchor25QCert
