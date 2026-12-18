import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB161, yT161)
  | 1 => (yB170, yT170)
  | 3 => (yB191, yT191)
  | 4 => (yB234, yT234)
  | 8 => (yB260, yT260)
  | 12 => (yB181, yT181)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_5_2_3_0 : statsWU 227 70 31 = (247040, 32222400, 11142832, 4996616640) := by decide +kernel
private theorem hst_Hi_5_2_3_3 : statsWU 213 64 31 = (198016, 24158224, 8215296, 3511830896) := by decide +kernel
private theorem hst_Hi_5_2_3_4 : statsWU 207 58 27 = (160384, 18857888, 6027406, 2657568928) := by decide +kernel
private theorem hst_Hi_5_2_3_8 : statsWU 192 53 23 = (123876, 13485868, 4229168, 1762221784) := by decide +kernel
private def ivs_Hi_5_2_3 : List AQInterval := [⟨4,171,6,386608,559740,0,0,0⟩,⟨8,158,5,559741,661404,754004999,557289911,0⟩,⟨8,161,5,661405,754467,1101991849,899964107,0⟩,⟨4,175,5,754468,886839,6984862226,6729817119,0⟩,⟨4,178,5,886840,979139,7799346661,7537906678,0⟩,⟨4,181,5,979140,1092970,0,0,0⟩,⟨4,184,5,1092971,1177463,0,0,0⟩,⟨3,191,5,1177464,1292510,6150717516,5838443271,0⟩,⟨3,194,5,1292511,1396748,0,0,0⟩,⟨0,207,5,1396749,1516101,17507032576,17118331464,0⟩,⟨0,169,0,1516102,4770000,0,0,0⟩]
private def mask_Hi_5_2_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247040, 32222400, 11142832, 4996616640)
  | 3 => (198016, 24158224, 8215296, 3511830896)
  | 4 => (160384, 18857888, 6027406, 2657568928)
  | 8 => (123876, 13485868, 4229168, 1762221784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_3 : checkProfileFor 0 true 3 5 2 ivs_Hi_5_2_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_3) (mask := mask_Hi_5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Hi_5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_3_4.symm | inr hi => subst hi; exact hst_Hi_5_2_3_8.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_4_0 : statsWU 226 70 31 = (245760, 31931840, 11083648, 4930659520) := by decide +kernel
private theorem hst_Hi_5_2_4_3 : statsWU 212 64 31 = (196928, 23926480, 8169072, 3462469424) := by decide +kernel
private theorem hst_Hi_5_2_4_4 : statsWU 206 58 27 = (159488, 18672416, 5992980, 2619176224) := by decide +kernel
private theorem hst_Hi_5_2_4_8 : statsWU 191 53 23 = (123132, 13343020, 4203196, 1734794968) := by decide +kernel
private def ivs_Hi_5_2_4 : List AQInterval := [⟨8,161,5,517679,698691,8394970221,8182425949,0⟩,⟨8,162,5,698692,777117,1215987490,1012199053,0⟩,⟨4,175,5,777118,880959,6980362226,6725318310,0⟩,⟨4,178,5,880960,974110,7772346661,7510913824,0⟩,⟨4,181,5,974111,1087992,0,0,0⟩,⟨4,184,5,1087993,1171421,0,0,0⟩,⟨3,191,5,1171422,1285989,6110217516,5797953990,0⟩,⟨3,194,5,1285990,1390476,0,0,0⟩,⟨0,207,5,1390477,1506025,17430532576,17041851711,0⟩,⟨0,210,5,1506026,1636979,4409046819,4029466782,0⟩,⟨0,168,0,1636980,4770000,0,0,0⟩]
private def mask_Hi_5_2_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (245760, 31931840, 11083648, 4930659520)
  | 3 => (196928, 23926480, 8169072, 3462469424)
  | 4 => (159488, 18672416, 5992980, 2619176224)
  | 8 => (123132, 13343020, 4203196, 1734794968)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_4 : checkProfileFor 0 true 4 5 2 ivs_Hi_5_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_4) (mask := mask_Hi_5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Hi_5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_4_4.symm | inr hi => subst hi; exact hst_Hi_5_2_4_8.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_5_0 : statsWU 225 70 31 = (244480, 31642560, 11024464, 4865282240) := by decide +kernel
private theorem hst_Hi_5_2_5_3 : statsWU 211 64 31 = (195840, 23695824, 8122848, 3413570352) := by decide +kernel
private theorem hst_Hi_5_2_5_4 : statsWU 205 58 27 = (158592, 18487840, 5958554, 2581153568) := by decide +kernel
private theorem hst_Hi_5_2_5_8 : statsWU 190 53 23 = (122388, 13200916, 4177224, 1707653104) := by decide +kernel
private def ivs_Hi_5_2_5 : List AQInterval := [⟨8,164,5,648750,818883,1427478819,1220192018,0⟩,⟨4,177,5,818884,939377,7469351835,7210053270,0⟩,⟨4,180,5,939378,1051530,0,0,0⟩,⟨4,183,5,1051531,1139135,0,0,0⟩,⟨3,190,5,1139136,1247512,5556723675,5247051765,0⟩,⟨3,193,5,1247513,1336159,7085205265,6767820042,0⟩,⟨0,205,5,1336160,1433133,15831546819,15448943627,0⟩,⟨0,208,5,1433134,1528570,18104025494,17712354822,0⟩,⟨0,211,5,1528571,1662006,5130539685,4747936493,0⟩,⟨0,214,5,1662007,1760691,0,0,0⟩,⟨0,207,4,1760692,1949883,43242728894,42925154699,0⟩,⟨0,169,0,1949884,4770000,0,0,0⟩]
private def mask_Hi_5_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244480, 31642560, 11024464, 4865282240)
  | 3 => (195840, 23695824, 8122848, 3413570352)
  | 4 => (158592, 18487840, 5958554, 2581153568)
  | 8 => (122388, 13200916, 4177224, 1707653104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_5 : checkProfileFor 0 true 5 5 2 ivs_Hi_5_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_5) (mask := mask_Hi_5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Hi_5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_5_4.symm | inr hi => subst hi; exact hst_Hi_5_2_5_8.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_6_0 : statsWU 224 70 31 = (243200, 31354560, 10965280, 4800482240) := by decide +kernel
private theorem hst_Hi_5_2_6_3 : statsWU 210 64 31 = (194752, 23466256, 8076624, 3365131504) := by decide +kernel
private theorem hst_Hi_5_2_6_4 : statsWU 204 58 27 = (157696, 18304160, 5924128, 2543499168) := by decide +kernel
private def ivs_Hi_5_2_6 : List AQInterval := [⟨4,179,5,779821,989535,7926841504,7663320447,0⟩,⟨4,181,5,989536,1076391,0,0,0⟩,⟨4,184,5,1076392,1158987,0,0,0⟩,⟨3,190,5,1158988,1239233,5499723675,5190066851,0⟩,⟨3,193,5,1239234,1328449,6960705265,6643352993,0⟩,⟨3,195,5,1328450,1405435,0,0,0⟩,⟨0,207,5,1405436,1491087,17207032576,16818410864,0⟩,⟨0,210,5,1491088,1623710,4311546819,3931992587,0⟩,⟨0,213,5,1623711,1723738,0,0,0⟩,⟨0,216,5,1723739,1812457,0,0,0⟩,⟨3,198,4,1812458,1982073,9770386355,9524183232,0⟩,⟨0,168,0,1982074,4770000,0,0,0⟩]
private def mask_Hi_5_2_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243200, 31354560, 10965280, 4800482240)
  | 3 => (194752, 23466256, 8076624, 3365131504)
  | 4 => (157696, 18304160, 5924128, 2543499168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_6 : checkProfileFor 0 true 6 5 2 ivs_Hi_5_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_6) (mask := mask_Hi_5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Hi_5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_6_3.symm | inr hi => subst hi; exact hst_Hi_5_2_6_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_7_0 : statsWU 223 70 31 = (241920, 31067840, 10906096, 4736256960) := by decide +kernel
private theorem hst_Hi_5_2_7_3 : statsWU 209 64 31 = (193664, 23237776, 8030400, 3317150704) := by decide +kernel
private theorem hst_Hi_5_2_7_4 : statsWU 203 58 27 = (156800, 18121376, 5889702, 2506211232) := by decide +kernel
private def ivs_Hi_5_2_7 : List AQInterval := [⟨4,182,5,910892,1099505,0,0,0⟩,⟨4,184,5,1099506,1152637,0,0,0⟩,⟨3,190,5,1152638,1231014,5423223675,5113587098,0⟩,⟨3,192,5,1231015,1293499,6339711379,6024950723,0⟩,⟨3,194,5,1293500,1367891,0,0,0⟩,⟨0,206,5,1367892,1450374,16350539685,15964966933,0⟩,⟨0,209,5,1450375,1582973,3527053976,3150548704,0⟩,⟨0,212,5,1582974,1677653,5687032576,5301459824,0⟩,⟨0,215,5,1677654,1776660,0,0,0⟩,⟨0,218,5,1776661,1857568,0,0,0⟩,⟨3,199,4,1857569,2017324,10490381404,10242022174,0⟩,⟨0,213,4,2017325,2226381,22031240309,21723811846,0⟩,⟨0,168,0,2226382,4770000,0,0,0⟩]
private def mask_Hi_5_2_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (241920, 31067840, 10906096, 4736256960)
  | 3 => (193664, 23237776, 8030400, 3317150704)
  | 4 => (156800, 18121376, 5889702, 2506211232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_7 : checkProfileFor 0 true 7 5 2 ivs_Hi_5_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_7) (mask := mask_Hi_5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Hi_5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_7_3.symm | inr hi => subst hi; exact hst_Hi_5_2_7_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_8_0 : statsWU 222 70 31 = (240640, 30782400, 10846912, 4672603840) := by decide +kernel
private theorem hst_Hi_5_2_8_3 : statsWU 208 64 31 = (192576, 23010384, 7984176, 3269625776) := by decide +kernel
private theorem hst_Hi_5_2_8_4 : statsWU 202 58 27 = (155904, 17939488, 5855276, 2469287968) := by decide +kernel
private def ivs_Hi_5_2_8 : List AQInterval := [⟨4,186,5,1041963,1185254,227331246,0,0⟩,⟨3,191,5,1185255,1255604,5753217516,5441048476,0⟩,⟨3,193,5,1255605,1326162,0,0,0⟩,⟨3,195,5,1326163,1387763,0,0,0⟩,⟨0,207,5,1387764,1474250,16869532576,16481000189,0⟩,⟨0,209,5,1474251,1575051,3450553976,3074068951,0⟩,⟨0,212,5,1575052,1670957,5534032576,5148500318,0⟩,⟨0,215,5,1670958,1768762,0,0,0⟩,⟨0,218,5,1768763,1849137,0,0,0⟩,⟨3,199,4,1849138,2010138,10473881404,10225526541,0⟩,⟨3,202,4,2010139,2163448,1605886355,1361844103,0⟩,⟨0,216,4,2163449,2370190,11450246044,11147894814,0⟩,⟨0,168,0,2370191,4770000,0,0,0⟩]
private def mask_Hi_5_2_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240640, 30782400, 10846912, 4672603840)
  | 3 => (192576, 23010384, 7984176, 3269625776)
  | 4 => (155904, 17939488, 5855276, 2469287968)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_8 : checkProfileFor 0 true 8 5 2 ivs_Hi_5_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_8) (mask := mask_Hi_5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Hi_5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_8_3.symm | inr hi => subst hi; exact hst_Hi_5_2_8_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_9_0 : statsWU 221 70 31 = (239360, 30498240, 10787728, 4609520320) := by decide +kernel
private theorem hst_Hi_5_2_9_3 : statsWU 207 64 31 = (191488, 22784080, 7937952, 3222554544) := by decide +kernel
private theorem hst_Hi_5_2_9_4 : statsWU 201 58 27 = (155008, 17758496, 5820850, 2432727584) := by decide +kernel
private def ivs_Hi_5_2_9 : List AQInterval := [⟨3,194,5,1173034,1325169,6806199176,6486470462,0⟩,⟨3,195,5,1325170,1377480,0,0,0⟩,⟨0,206,5,1377481,1428860,16013039685,15627556258,0⟩,⟨0,208,5,1428861,1493221,17291025494,16899569996,0⟩,⟨0,210,5,1493222,1601183,4011546819,3632071987,0⟩,⟨0,213,5,1601184,1690567,6027525494,5639051069,0⟩,⟨0,215,5,1690568,1760820,0,0,0⟩,⟨4,193,4,1760821,1880107,5295979392,5087896209,0⟩,⟨3,200,4,1880108,2042877,11163876468,10913379393,0⟩,⟨3,203,4,2042878,2195534,2313881404,2067686221,0⟩,⟨0,217,4,2195535,2405071,12404240309,12099359792,0⟩,⟨0,221,4,2405072,2597364,2831240309,2528893446,0⟩,⟨0,168,0,2597365,4770000,0,0,0⟩]
private def mask_Hi_5_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Hi_5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239360, 30498240, 10787728, 4609520320)
  | 3 => (191488, 22784080, 7937952, 3222554544)
  | 4 => (155008, 17758496, 5820850, 2432727584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_9 : checkProfileFor 0 true 9 5 2 ivs_Hi_5_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_9) (mask := mask_Hi_5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Hi_5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_9_3.symm | inr hi => subst hi; exact hst_Hi_5_2_9_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_10_0 : statsWU 220 70 31 = (238080, 30215360, 10728544, 4547003840) := by decide +kernel
private theorem hst_Hi_5_2_10_1 : statsWU 190 68 31 = (190912, 21257200, 8343664, 2778562128) := by decide +kernel
private theorem hst_Hi_5_2_10_3 : statsWU 206 64 31 = (190400, 22558864, 7891728, 3175934832) := by decide +kernel
private theorem hst_Hi_5_2_10_4 : statsWU 200 58 27 = (154112, 17578400, 5786424, 2396528288) := by decide +kernel
private theorem hst_Hi_5_2_10_8 : statsWU 185 53 23 = (118668, 12501556, 4047364, 1576165984) := by decide +kernel
private def ivs_Hi_5_2_10 : List AQInterval := [⟨3,198,5,1304105,1416085,0,0,0⟩,⟨8,174,4,1416086,1476757,4087091730,3923926715,0⟩,⟨0,209,5,1476758,1557045,3227053976,2850628104,0⟩,⟨0,212,5,1557046,1654879,5130532576,4745107111,0⟩,⟨0,214,5,1654880,1722810,0,0,0⟩,⟨0,216,5,1722811,1778430,0,0,0⟩,⟨4,193,4,1778431,1872543,5268979392,5060903355,0⟩,⟨3,199,4,1872544,1993683,10407881404,10159544009,0⟩,⟨3,202,4,1993684,2148860,1580386355,1336350852,0⟩,⟨0,216,4,2148861,2307698,24795723217,24480777559,0⟩,⟨0,219,4,2307699,2474098,14316728894,14006810447,0⟩,⟨0,223,4,2474099,2662426,4788728894,4481332191,0⟩,⟨1,191,3,2662427,3014231,28514535478,28322573274,0⟩,⟨0,169,0,3014232,4770000,0,0,0⟩]
private def mask_Hi_5_2_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8)))))
private def pSt_Hi_5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238080, 30215360, 10728544, 4547003840)
  | 1 => (190912, 21257200, 8343664, 2778562128)
  | 3 => (190400, 22558864, 7891728, 3175934832)
  | 4 => (154112, 17578400, 5786424, 2396528288)
  | 8 => (118668, 12501556, 4047364, 1576165984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_10 : checkProfileFor 0 true 10 5 2 ivs_Hi_5_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_10) (mask := mask_Hi_5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_260.symm)
    (by intro i hi; unfold mask_Hi_5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_10_4.symm | inr hi => subst hi; exact hst_Hi_5_2_10_8.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_11_0 : statsWU 219 70 31 = (236800, 29933760, 10669360, 4485051840) := by decide +kernel
private theorem hst_Hi_5_2_11_1 : statsWU 189 68 31 = (189696, 21026160, 8288928, 2734664528) := by decide +kernel
private theorem hst_Hi_5_2_11_3 : statsWU 205 64 31 = (189312, 22334736, 7845504, 3129764464) := by decide +kernel
private theorem hst_Hi_5_2_11_4 : statsWU 199 58 27 = (153216, 17399200, 5751998, 2360688288) := by decide +kernel
private theorem hst_Hi_5_2_11_12 : statsWU 199 66 29 = (190380, 21972835, 8069895, 2996965475) := by decide +kernel
private def ivs_Hi_5_2_11 : List AQInterval := [⟨0,211,5,1435176,1616233,4274039685,3891663180,0⟩,⟨0,213,5,1616234,1682389,0,0,0⟩,⟨0,215,5,1682390,1740968,0,0,0⟩,⟨4,192,4,1740969,1831780,4767983538,4561686061,0⟩,⟨3,199,4,1831781,1985193,10353881404,10105558301,0⟩,⟨3,202,4,1985194,2141703,1553386355,1309357998,0⟩,⟨12,201,4,2141704,2266420,5465371434,5214384064,0⟩,⟨0,218,4,2266421,2431462,13263734592,12956356945,0⟩,⟨0,222,4,2431463,2621657,3735734592,3430878689,0⟩,⟨0,227,4,2621658,2812069,0,0,0⟩,⟨1,193,3,2812070,3150788,19993039429,19804901129,0⟩,⟨0,169,0,3150789,4770000,0,0,0⟩]
private def mask_Hi_5_2_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Hi_5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236800, 29933760, 10669360, 4485051840)
  | 1 => (189696, 21026160, 8288928, 2734664528)
  | 3 => (189312, 22334736, 7845504, 3129764464)
  | 4 => (153216, 17399200, 5751998, 2360688288)
  | 12 => (190380, 21972835, 8069895, 2996965475)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_11 : checkProfileFor 0 true 11 5 2 ivs_Hi_5_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_11) (mask := mask_Hi_5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_11_4.symm | inr hi => subst hi; exact hst_Hi_5_2_11_12.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_12_0 : statsWU 218 70 31 = (235520, 29653440, 10610176, 4423661760) := by decide +kernel
private theorem hst_Hi_5_2_12_1 : statsWU 188 68 31 = (188480, 20796336, 8234192, 2691227792) := by decide +kernel
private theorem hst_Hi_5_2_12_3 : statsWU 204 64 31 = (188224, 22111696, 7799280, 3084041264) := by decide +kernel
private theorem hst_Hi_5_2_12_4 : statsWU 198 58 27 = (152320, 17220896, 5717572, 2325205792) := by decide +kernel
private theorem hst_Hi_5_2_12_12 : statsWU 198 66 29 = (189240, 21745975, 8020240, 2951820335) := by decide +kernel
private def ivs_Hi_5_2_12 : List AQInterval := [⟨0,215,5,1566247,1704576,6233011416,5838893636,0⟩,⟨4,191,4,1704577,1785739,4283487695,4078968778,0⟩,⟨4,193,4,1785740,1855829,5175979392,4967927969,0⟩,⟨3,199,4,1855830,1976308,10281881404,10033577357,0⟩,⟨3,202,4,1976309,2133521,1514386355,1270368320,0⟩,⟨12,201,4,2133522,2259013,5268871434,5017936071,0⟩,⟨0,218,4,2259014,2424409,13172234592,12864881162,0⟩,⟨0,222,4,2424410,2615246,3663734592,3358897745,0⟩,⟨0,226,4,2615247,2770906,0,0,0⟩,⟨1,192,3,2770907,3082938,18655043401,18468836109,0⟩,⟨0,168,0,3082939,4770000,0,0,0⟩]
private def mask_Hi_5_2_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Hi_5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235520, 29653440, 10610176, 4423661760)
  | 1 => (188480, 20796336, 8234192, 2691227792)
  | 3 => (188224, 22111696, 7799280, 3084041264)
  | 4 => (152320, 17220896, 5717572, 2325205792)
  | 12 => (189240, 21745975, 8020240, 2951820335)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_12 : checkProfileFor 0 true 12 5 2 ivs_Hi_5_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_12) (mask := mask_Hi_5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_234.symm | inr hi => subst hi; exact hyWU_181.symm)
    (by intro i hi; unfold mask_Hi_5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_12_4.symm | inr hi => subst hi; exact hst_Hi_5_2_12_12.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_13_0 : statsWU 217 70 31 = (234240, 29374400, 10550992, 4362831040) := by decide +kernel
private theorem hst_Hi_5_2_13_1 : statsWU 187 68 31 = (187264, 20567728, 8179456, 2648249488) := by decide +kernel
private theorem hst_Hi_5_2_13_3 : statsWU 203 64 31 = (187136, 21889744, 7753056, 3038763056) := by decide +kernel
private theorem hst_Hi_5_2_13_4 : statsWU 197 58 27 = (151424, 17043488, 5683146, 2290079008) := by decide +kernel
private def ivs_Hi_5_2_13 : List AQInterval := [⟨0,219,5,1697318,1761947,0,0,0⟩,⟨4,193,4,1761948,1846390,5103979392,4895947025,0⟩,⟨3,199,4,1846391,1965293,10190381404,9942101574,0⟩,⟨3,201,4,1965294,2046651,11474371549,11221839452,0⟩,⟨3,203,4,2046652,2166068,2121881404,1875737037,0⟩,⟨0,216,4,2166069,2332567,11241746044,10939449997,0⟩,⟨0,220,4,2332568,2532642,1713746044,1413971741,0⟩,⟨0,224,4,2532643,2691609,0,0,0⟩,⟨0,228,4,2691610,2832150,0,0,0⟩,⟨1,193,3,2832151,3125557,19679539429,19491484102,0⟩,⟨1,198,3,3125558,3479133,4184543401,4002165968,0⟩,⟨0,169,0,3479134,4770000,0,0,0⟩]
private def mask_Hi_5_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234240, 29374400, 10550992, 4362831040)
  | 1 => (187264, 20567728, 8179456, 2648249488)
  | 3 => (187136, 21889744, 7753056, 3038763056)
  | 4 => (151424, 17043488, 5683146, 2290079008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_13 : checkProfileFor 0 true 13 5 2 ivs_Hi_5_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_13) (mask := mask_Hi_5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Hi_5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_13_3.symm | inr hi => subst hi; exact hst_Hi_5_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_14_0 : statsWU 216 70 31 = (232960, 29096640, 10491808, 4302557120) := by decide +kernel
private theorem hst_Hi_5_2_14_1 : statsWU 186 68 31 = (186048, 20340336, 8124720, 2605727184) := by decide +kernel
private theorem hst_Hi_5_2_14_3 : statsWU 202 64 31 = (186048, 21668880, 7706832, 2993927664) := by decide +kernel
private theorem hst_Hi_5_2_14_4 : statsWU 196 58 27 = (150528, 16866976, 5648720, 2255306144) := by decide +kernel
private def ivs_Hi_5_2_14 : List AQInterval := [⟨4,196,4,1828389,1959499,0,0,0⟩,⟨3,201,4,1959500,2036480,11307871549,11055383519,0⟩,⟨3,203,4,2036481,2157675,2030381404,1784261254,0⟩,⟨0,216,4,2157676,2323620,11150246044,10847974214,0⟩,⟨0,219,4,2323621,2446849,13805228894,13495445824,0⟩,⟨0,222,4,2446850,2602609,3458234592,3153452134,0⟩,⟨0,226,4,2602610,2756827,0,0,0⟩,⟨1,192,3,2756828,3068752,18341543401,18155419082,0⟩,⟨1,197,3,3068753,3426110,2876547393,2696100968,0⟩,⟨1,146,0,3426111,4770000,0,0,0⟩]
private def mask_Hi_5_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4))))
private def pSt_Hi_5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232960, 29096640, 10491808, 4302557120)
  | 1 => (186048, 20340336, 8124720, 2605727184)
  | 3 => (186048, 21668880, 7706832, 2993927664)
  | 4 => (150528, 16866976, 5648720, 2255306144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_14 : checkProfileFor 0 true 14 5 2 ivs_Hi_5_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_14) (mask := mask_Hi_5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => subst hi; exact hyWU_234.symm)
    (by intro i hi; unfold mask_Hi_5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_14_3.symm | inr hi => subst hi; exact hst_Hi_5_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_15_0 : statsWU 215 70 31 = (231680, 28820160, 10432624, 4242837440) := by decide +kernel
private theorem hst_Hi_5_2_15_1 : statsWU 185 68 31 = (184832, 20114160, 8069984, 2563658448) := by decide +kernel
private theorem hst_Hi_5_2_15_3 : statsWU 201 64 31 = (184960, 21449104, 7660608, 2949532912) := by decide +kernel
private def ivs_Hi_5_2_15 : List AQInterval := [⟨3,203,4,1959460,2089897,12263361766,12006736996,0⟩,⟨3,204,4,2089898,2187364,2532876468,2284663731,0⟩,⟨0,217,4,2187365,2360204,11894240309,11589494772,0⟩,⟨0,220,4,2360205,2518295,1550246044,1250515014,0⟩,⟨0,224,4,2518296,2677602,0,0,0⟩,⟨0,228,4,2677603,2816905,0,0,0⟩,⟨1,193,3,2816906,3112053,19258039429,19070095659,0⟩,⟨1,198,3,3112054,3467724,3919043401,3736736237,0⟩,⟨1,204,3,3467725,3784245,0,0,0⟩,⟨0,168,0,3784246,4770000,0,0,0⟩]
private def mask_Hi_5_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231680, 28820160, 10432624, 4242837440)
  | 1 => (184832, 20114160, 8069984, 2563658448)
  | 3 => (184960, 21449104, 7660608, 2949532912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_15 : checkProfileFor 0 true 15 5 2 ivs_Hi_5_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_15) (mask := mask_Hi_5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_15_1.symm | inr hi => subst hi; exact hst_Hi_5_2_15_3.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_16_0 : statsWU 214 70 31 = (230400, 28544960, 10373440, 4183669440) := by decide +kernel
private theorem hst_Hi_5_2_16_1 : statsWU 184 68 31 = (183616, 19889200, 8015248, 2522040848) := by decide +kernel
private theorem hst_Hi_5_2_16_3 : statsWU 200 64 31 = (183872, 21230416, 7614384, 2905576624) := by decide +kernel
private def ivs_Hi_5_2_16 : List AQInterval := [⟨3,206,4,2090531,2243793,3530366648,3277991366,0⟩,⟨0,218,4,2243794,2393552,12555734592,12248544329,0⟩,⟨0,221,4,2393553,2551074,2294240309,1992035572,0⟩,⟨0,225,4,2551075,2706938,0,0,0⟩,⟨1,191,3,2706939,2999529,16837047393,16652906089,0⟩,⟨1,196,3,2999530,3311967,11962039429,11776026667,0⟩,⟨1,202,3,3311968,3680567,0,0,0⟩,⟨1,187,2,3680568,4447423,44501694272,44368542060,0⟩,⟨0,171,0,4447424,4770000,0,0,0⟩]
private def mask_Hi_5_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3)))
private def pSt_Hi_5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230400, 28544960, 10373440, 4183669440)
  | 1 => (183616, 19889200, 8015248, 2522040848)
  | 3 => (183872, 21230416, 7614384, 2905576624)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_16 : checkProfileFor 0 true 16 5 2 ivs_Hi_5_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_16) (mask := mask_Hi_5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_170.symm | inr hi => subst hi; exact hyWU_191.symm)
    (by intro i hi; unfold mask_Hi_5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_5_2_16_1.symm | inr hi => subst hi; exact hst_Hi_5_2_16_3.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_17_0 : statsWU 213 70 31 = (229120, 28271040, 10314256, 4125050560) := by decide +kernel
private theorem hst_Hi_5_2_17_1 : statsWU 183 68 31 = (182400, 19665456, 7960512, 2480871952) := by decide +kernel
private def ivs_Hi_5_2_17 : List AQInterval := [⟨0,218,4,2221602,2384370,12326234592,12019105070,0⟩,⟨0,221,4,2384371,2543506,2127740309,1825579639,0⟩,⟨0,225,4,2543507,2698775,0,0,0⟩,⟨1,191,3,2698776,2990849,16612047393,16427965639,0⟩,⟨1,196,3,2990850,3306055,11705539429,11519594554,0⟩,⟨1,201,3,3306056,3624231,0,0,0⟩,⟨1,207,3,3624232,3897805,0,0,0⟩,⟨1,189,2,3897806,4626878,39029694272,38897990316,0⟩,⟨0,171,0,4626879,4770000,0,0,0⟩]
private def mask_Hi_5_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (229120, 28271040, 10314256, 4125050560)
  | 1 => (182400, 19665456, 7960512, 2480871952)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_17 : checkProfileFor 0 true 17 5 2 ivs_Hi_5_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_17) (mask := mask_Hi_5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_17_0.symm | inr hi => subst hi; exact hst_Hi_5_2_17_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_18_0 : statsWU 212 70 31 = (227840, 27998400, 10255072, 4066978240) := by decide +kernel
private theorem hst_Hi_5_2_18_1 : statsWU 182 68 31 = (181184, 19442928, 7905776, 2440149328) := by decide +kernel
private def ivs_Hi_5_2_18 : List AQInterval := [⟨0,221,4,2352673,2535882,1931240309,1629131646,0⟩,⟨0,224,4,2535883,2653903,0,0,0⟩,⟨0,227,4,2653904,2757497,0,0,0⟩,⟨1,192,3,2757498,3038631,17374043401,17188175147,0⟩,⟨1,197,3,3038632,3344625,12461535478,12273821968,0⟩,⟨1,202,3,3344626,3666756,0,0,0⟩,⟨0,229,3,3666757,4025268,6029428082,5800780696,0⟩,⟨1,190,2,4025269,4741307,32150696927,32021867648,0⟩,⟨0,170,0,4741308,4770000,0,0,0⟩]
private def mask_Hi_5_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227840, 27998400, 10255072, 4066978240)
  | 1 => (181184, 19442928, 7905776, 2440149328)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_18 : checkProfileFor 0 true 18 5 2 ivs_Hi_5_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_18) (mask := mask_Hi_5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_18_0.symm | inr hi => subst hi; exact hst_Hi_5_2_18_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_19_0 : statsWU 211 70 31 = (226560, 27727040, 10195888, 4009449920) := by decide +kernel
private theorem hst_Hi_5_2_19_1 : statsWU 181 68 31 = (179968, 19221616, 7851040, 2399870544) := by decide +kernel
private def ivs_Hi_5_2_19 : List AQInterval := [⟨0,224,4,2483744,2634114,3956223217,3646793080,0⟩,⟨0,227,4,2634115,2747737,0,0,0⟩,⟨1,192,3,2747738,3030060,17050043401,16864260899,0⟩,⟨1,196,3,3030061,3294010,11092039429,10906256927,0⟩,⟨1,201,3,3294011,3609552,0,0,0⟩,⟨1,207,3,3609553,3882390,0,0,0⟩,⟨0,233,3,3882391,4242092,0,0,0⟩,⟨1,193,2,4242093,4770000,28085694272,27956886828,0⟩]
private def mask_Hi_5_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226560, 27727040, 10195888, 4009449920)
  | 1 => (179968, 19221616, 7851040, 2399870544)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_19 : checkProfileFor 0 true 19 5 2 ivs_Hi_5_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_19) (mask := mask_Hi_5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_19_0.symm | inr hi => subst hi; exact hst_Hi_5_2_19_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_20_0 : statsWU 210 70 31 = (225280, 27456960, 10136704, 3952463040) := by decide +kernel
private theorem hst_Hi_5_2_20_1 : statsWU 180 68 31 = (178752, 19001520, 7796304, 2360033168) := by decide +kernel
private def ivs_Hi_5_2_20 : List AQInterval := [⟨0,228,4,2614815,2764469,0,0,0⟩,⟨1,192,3,2764470,3021238,16688543401,16502856576,0⟩,⟨1,196,3,3021239,3287120,10730539429,10544852604,0⟩,⟨1,201,3,3287121,3601627,0,0,0⟩,⟨1,207,3,3601628,3873702,0,0,0⟩,⟨0,232,3,3873703,4187264,0,0,0⟩,⟨1,192,2,4187265,4770000,26596196927,26468837739,0⟩]
private def mask_Hi_5_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225280, 27456960, 10136704, 3952463040)
  | 1 => (178752, 19001520, 7796304, 2360033168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_20 : checkProfileFor 0 true 20 5 2 ivs_Hi_5_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_20) (mask := mask_Hi_5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_20_0.symm | inr hi => subst hi; exact hst_Hi_5_2_20_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_21_0 : statsWU 209 70 31 = (224000, 27188160, 10077520, 3896015040) := by decide +kernel
private theorem hst_Hi_5_2_21_1 : statsWU 179 68 31 = (177536, 18782640, 7741568, 2320634768) := by decide +kernel
private def ivs_Hi_5_2_21 : List AQInterval := [⟨1,192,3,2745886,3011649,16288043401,16102462575,0⟩,⟨1,196,3,3011650,3280056,10330039429,10144458603,0⟩,⟨1,201,3,3280057,3593415,0,0,0⟩,⟨1,206,3,3593416,3825265,0,0,0⟩,⟨0,232,3,3825266,4180853,0,0,0⟩,⟨1,191,2,4180854,4770000,25126199595,25000288663,0⟩]
private def mask_Hi_5_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (224000, 27188160, 10077520, 3896015040)
  | 1 => (177536, 18782640, 7741568, 2320634768)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_21 : checkProfileFor 0 true 21 5 2 ivs_Hi_5_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_21) (mask := mask_Hi_5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_21_0.symm | inr hi => subst hi; exact hst_Hi_5_2_21_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_22_0 : statsWU 208 70 31 = (222720, 26920640, 10018336, 3840103360) := by decide +kernel
private theorem hst_Hi_5_2_22_1 : statsWU 178 68 31 = (176320, 18564976, 7686832, 2281672912) := by decide +kernel
private def ivs_Hi_5_2_22 : List AQInterval := [⟨1,194,3,2876957,3168340,8084547393,7902722584,0⟩,⟨1,199,3,3168341,3471051,3034039429,2850389611,0⟩,⟨1,204,3,3471052,3726404,0,0,0⟩,⟨0,230,3,3726405,4044077,6870923801,6640354141,0⟩,⟨1,190,2,4044078,4651859,31715696927,31586982778,0⟩,⟨1,197,2,4651860,4770000,17042694272,16916809542,0⟩]
private def mask_Hi_5_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222720, 26920640, 10018336, 3840103360)
  | 1 => (176320, 18564976, 7686832, 2281672912)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_22 : checkProfileFor 0 true 22 5 2 ivs_Hi_5_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_22) (mask := mask_Hi_5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_22_0.symm | inr hi => subst hi; exact hst_Hi_5_2_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_23_0 : statsWU 207 70 31 = (221440, 26654400, 9959152, 3784725440) := by decide +kernel
private theorem hst_Hi_5_2_23_1 : statsWU 177 68 31 = (175104, 18348528, 7632096, 2243145168) := by decide +kernel
private def ivs_Hi_5_2_23 : List AQInterval := [⟨1,196,3,3008028,3264659,9404539429,9219203552,0⟩,⟨1,200,3,3264660,3525561,0,0,0⟩,⟨1,205,3,3525562,3759983,0,0,0⟩,⟨0,230,3,3759984,4038381,6726923801,6496392253,0⟩,⟨1,190,2,4038382,4645125,31558196927,31429524463,0⟩,⟨1,197,2,4645126,4770000,16925694272,16799840508,0⟩]
private def mask_Hi_5_2_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221440, 26654400, 9959152, 3784725440)
  | 1 => (175104, 18348528, 7632096, 2243145168)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_23 : checkProfileFor 0 true 23 5 2 ivs_Hi_5_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_23) (mask := mask_Hi_5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_23_0.symm | inr hi => subst hi; exact hst_Hi_5_2_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_24_0 : statsWU 206 70 31 = (220160, 26389440, 9899968, 3729878720) := by decide +kernel
private theorem hst_Hi_5_2_24_1 : statsWU 176 68 31 = (173888, 18133296, 7577360, 2205049104) := by decide +kernel
private def ivs_Hi_5_2_24 : List AQInterval := [⟨1,198,3,3139099,3409517,1255043401,1073441309,0⟩,⟨1,203,3,3409518,3658320,0,0,0⟩,⟨0,228,3,3658321,3943271,4374932377,4148427997,0⟩,⟨0,234,3,3943272,4256826,0,0,0⟩,⟨1,192,2,4256827,4770000,26086196927,25958972719,0⟩]
private def mask_Hi_5_2_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220160, 26389440, 9899968, 3729878720)
  | 1 => (173888, 18133296, 7577360, 2205049104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_24 : checkProfileFor 0 true 24 5 2 ivs_Hi_5_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_24) (mask := mask_Hi_5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_24_0.symm | inr hi => subst hi; exact hst_Hi_5_2_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_25_0 : statsWU 205 70 31 = (218880, 26125760, 9840784, 3675560640) := by decide +kernel
private theorem hst_Hi_5_2_25_1 : statsWU 175 68 31 = (172672, 17919280, 7522624, 2167382288) := by decide +kernel
private def ivs_Hi_5_2_25 : List AQInterval := [⟨1,201,3,3270170,3553529,0,0,0⟩,⟨0,227,3,3553530,3834604,13815923801,13583516031,0⟩,⟨0,232,3,3834605,4154482,0,0,0⟩,⟨1,191,2,4154483,4770000,24616199595,24490423643,0⟩]
private def mask_Hi_5_2_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218880, 26125760, 9840784, 3675560640)
  | 1 => (172672, 17919280, 7522624, 2167382288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_25 : checkProfileFor 0 true 25 5 2 ivs_Hi_5_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_25) (mask := mask_Hi_5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_25_0.symm | inr hi => subst hi; exact hst_Hi_5_2_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_26_0 : statsWU 204 70 31 = (217600, 25863360, 9781600, 3621768640) := by decide +kernel
private theorem hst_Hi_5_2_26_1 : statsWU 174 68 31 = (171456, 17706480, 7467888, 2130142288) := by decide +kernel
private def ivs_Hi_5_2_26 : List AQInterval := [⟨1,204,3,3401241,3675162,0,0,0⟩,⟨0,229,3,3675163,3976364,5102428082,4874026042,0⟩,⟨0,234,3,3976365,4242078,0,0,0⟩,⟨1,192,2,4242079,4770000,25702196927,25575074351,0⟩]
private def mask_Hi_5_2_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217600, 25863360, 9781600, 3621768640)
  | 1 => (171456, 17706480, 7467888, 2130142288)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_26 : checkProfileFor 0 true 26 5 2 ivs_Hi_5_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_26) (mask := mask_Hi_5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_26_0.symm | inr hi => subst hi; exact hst_Hi_5_2_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_27_0 : statsWU 203 70 31 = (216320, 25602240, 9722416, 3568500160) := by decide +kernel
private theorem hst_Hi_5_2_27_1 : statsWU 173 68 31 = (170240, 17494896, 7413152, 2093326672) := by decide +kernel
private def ivs_Hi_5_2_27 : List AQInterval := [⟨0,226,3,3532312,3775364,12300928082,12070620839,0⟩,⟨0,231,3,3775365,4089967,0,0,0⟩,⟨1,190,2,4089968,4619050,30688196927,30559754723,0⟩,⟨1,197,2,4619051,4770000,16247694272,16122019952,0⟩]
private def mask_Hi_5_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216320, 25602240, 9722416, 3568500160)
  | 1 => (170240, 17494896, 7413152, 2093326672)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_27 : checkProfileFor 0 true 27 5 2 ivs_Hi_5_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_27) (mask := mask_Hi_5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_27_0.symm | inr hi => subst hi; exact hst_Hi_5_2_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_28_0 : statsWU 202 70 31 = (215040, 25342400, 9663232, 3515752640) := by decide +kernel
private theorem hst_Hi_5_2_28_1 : statsWU 172 68 31 = (169024, 17284528, 7358416, 2056933008) := by decide +kernel
private def ivs_Hi_5_2_28 : List AQInterval := [⟨0,228,3,3663383,3916262,3639932377,3413622527,0⟩,⟨0,233,3,3916263,4178669,0,0,0⟩,⟨1,191,2,4178670,4765881,24002699595,23877086016,0⟩,⟨1,198,2,4765882,4770000,9490196927,9367365127,0⟩]
private def mask_Hi_5_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215040, 25342400, 9663232, 3515752640)
  | 1 => (169024, 17284528, 7358416, 2056933008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_28 : checkProfileFor 0 true 28 5 2 ivs_Hi_5_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_28) (mask := mask_Hi_5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_28_0.symm | inr hi => subst hi; exact hst_Hi_5_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_29_0 : statsWU 201 70 31 = (213760, 25083840, 9604048, 3463523520) := by decide +kernel
private theorem hst_Hi_5_2_29_1 : statsWU 171 68 31 = (167808, 17075376, 7303680, 2020958864) := by decide +kernel
private def ivs_Hi_5_2_29 : List AQInterval := [⟨0,231,3,3794454,4074223,0,0,0⟩,⟨1,190,2,4074224,4606145,30088196927,29959913523,0⟩,⟨1,196,2,4606146,4770000,14528696927,14404531604,0⟩]
private def mask_Hi_5_2_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213760, 25083840, 9604048, 3463523520)
  | 1 => (167808, 17075376, 7303680, 2020958864)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_29 : checkProfileFor 0 true 29 5 2 ivs_Hi_5_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_29) (mask := mask_Hi_5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_29_0.symm | inr hi => subst hi; exact hst_Hi_5_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_30_0 : statsWU 200 70 31 = (212480, 24826560, 9544864, 3411810240) := by decide +kernel
private theorem hst_Hi_5_2_30_1 : statsWU 170 68 31 = (166592, 16867440, 7248944, 1985401808) := by decide +kernel
private def ivs_Hi_5_2_30 : List AQInterval := [⟨0,233,3,3925525,4160636,0,0,0⟩,⟨1,191,2,4160637,4753564,23461199595,23335729333,0⟩,⟨1,198,2,4753565,4770000,9056696927,8933979860,0⟩]
private def mask_Hi_5_2_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212480, 24826560, 9544864, 3411810240)
  | 1 => (166592, 16867440, 7248944, 1985401808)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_30 : checkProfileFor 0 true 30 5 2 ivs_Hi_5_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_30) (mask := mask_Hi_5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_161.symm | inr hi => subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_5_2_30_0.symm | inr hi => subst hi; exact hst_Hi_5_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_31_1 : statsWU 169 68 31 = (165376, 16660720, 7194208, 1950259408) := by decide +kernel
private def ivs_Hi_5_2_31 : List AQInterval := [⟨1,190,2,4056596,4591649,29362196927,29234105671,0⟩,⟨1,196,2,4591650,4770000,13987196927,13863174921,0⟩]
private def mask_Hi_5_2_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165376, 16660720, 7194208, 1950259408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_31 : checkProfileFor 0 true 31 5 2 ivs_Hi_5_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_31) (mask := mask_Hi_5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_5_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_32_1 : statsWU 168 68 31 = (164160, 16455216, 7139472, 1915529232) := by decide +kernel
private def ivs_Hi_5_2_32 : List AQInterval := [⟨1,191,2,4187667,4739736,22799699595,22674404410,0⟩,⟨1,198,2,4739737,4770000,8515196927,8392623177,0⟩]
private def mask_Hi_5_2_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164160, 16455216, 7139472, 1915529232)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_32 : checkProfileFor 0 true 32 5 2 ivs_Hi_5_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_32) (mask := mask_Hi_5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_5_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_33_1 : statsWU 167 68 31 = (162944, 16250928, 7084736, 1881208848) := by decide +kernel
private def ivs_Hi_5_2_33 : List AQInterval := [⟨1,193,2,4318738,4770000,17327699595,17203852666,0⟩]
private def mask_Hi_5_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_5_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162944, 16250928, 7084736, 1881208848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_33 : checkProfileFor 0 true 33 5 2 ivs_Hi_5_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_33) (mask := mask_Hi_5_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_5_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_5_2_34_1 : statsWU 166 68 31 = (161728, 16047856, 7030000, 1847295824) := by decide +kernel
private def ivs_Hi_5_2_34 : List AQInterval := [⟨1,194,2,4449809,4770000,18004196927,17879111755,0⟩]
private def mask_Hi_5_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_5_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161728, 16047856, 7030000, 1847295824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_5_2_34 : checkProfileFor 0 true 34 5 2 ivs_Hi_5_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_5_2) (ySt := yStLit) (pSt := pSt_Hi_5_2_34) (mask := mask_Hi_5_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_170.symm)
    (by intro i hi; unfold mask_Hi_5_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_5_2_34_1.symm)
    (by decide +kernel)

theorem groupHi_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Hi_5_2_3, hpr_Hi_5_2_3⟩
  | 4 => exact ⟨ivs_Hi_5_2_4, hpr_Hi_5_2_4⟩
  | 5 => exact ⟨ivs_Hi_5_2_5, hpr_Hi_5_2_5⟩
  | 6 => exact ⟨ivs_Hi_5_2_6, hpr_Hi_5_2_6⟩
  | 7 => exact ⟨ivs_Hi_5_2_7, hpr_Hi_5_2_7⟩
  | 8 => exact ⟨ivs_Hi_5_2_8, hpr_Hi_5_2_8⟩
  | 9 => exact ⟨ivs_Hi_5_2_9, hpr_Hi_5_2_9⟩
  | 10 => exact ⟨ivs_Hi_5_2_10, hpr_Hi_5_2_10⟩
  | 11 => exact ⟨ivs_Hi_5_2_11, hpr_Hi_5_2_11⟩
  | 12 => exact ⟨ivs_Hi_5_2_12, hpr_Hi_5_2_12⟩
  | 13 => exact ⟨ivs_Hi_5_2_13, hpr_Hi_5_2_13⟩
  | 14 => exact ⟨ivs_Hi_5_2_14, hpr_Hi_5_2_14⟩
  | 15 => exact ⟨ivs_Hi_5_2_15, hpr_Hi_5_2_15⟩
  | 16 => exact ⟨ivs_Hi_5_2_16, hpr_Hi_5_2_16⟩
  | 17 => exact ⟨ivs_Hi_5_2_17, hpr_Hi_5_2_17⟩
  | 18 => exact ⟨ivs_Hi_5_2_18, hpr_Hi_5_2_18⟩
  | 19 => exact ⟨ivs_Hi_5_2_19, hpr_Hi_5_2_19⟩
  | 20 => exact ⟨ivs_Hi_5_2_20, hpr_Hi_5_2_20⟩
  | 21 => exact ⟨ivs_Hi_5_2_21, hpr_Hi_5_2_21⟩
  | 22 => exact ⟨ivs_Hi_5_2_22, hpr_Hi_5_2_22⟩
  | 23 => exact ⟨ivs_Hi_5_2_23, hpr_Hi_5_2_23⟩
  | 24 => exact ⟨ivs_Hi_5_2_24, hpr_Hi_5_2_24⟩
  | 25 => exact ⟨ivs_Hi_5_2_25, hpr_Hi_5_2_25⟩
  | 26 => exact ⟨ivs_Hi_5_2_26, hpr_Hi_5_2_26⟩
  | 27 => exact ⟨ivs_Hi_5_2_27, hpr_Hi_5_2_27⟩
  | 28 => exact ⟨ivs_Hi_5_2_28, hpr_Hi_5_2_28⟩
  | 29 => exact ⟨ivs_Hi_5_2_29, hpr_Hi_5_2_29⟩
  | 30 => exact ⟨ivs_Hi_5_2_30, hpr_Hi_5_2_30⟩
  | 31 => exact ⟨ivs_Hi_5_2_31, hpr_Hi_5_2_31⟩
  | 32 => exact ⟨ivs_Hi_5_2_32, hpr_Hi_5_2_32⟩
  | 33 => exact ⟨ivs_Hi_5_2_33, hpr_Hi_5_2_33⟩
  | 34 => exact ⟨ivs_Hi_5_2_34, hpr_Hi_5_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB167, yT167)
  | 1 => (yB175, yT175)
  | 3 => (yB198, yT198)
  | 4 => (yB238, yT238)
  | 6 => (yB126, yT126)
  | 8 => (yB267, yT267)
  | 12 => (yB188, yT188)
  | 13 => (yB140, yT140)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_6_3_3_0 : statsWU 227 69 30 = (239940, 31239940, 10652840, 4841556440) := by decide +kernel
private theorem hst_Up_6_3_3_3 : statsWU 213 63 30 = (192355, 23422515, 7853540, 3402867985) := by decide +kernel
private theorem hst_Up_6_3_3_4 : statsWU 207 57 26 = (155088, 18198576, 5722038, 2563176384) := by decide +kernel
private theorem hst_Up_6_3_3_8 : statsWU 192 52 22 = (119071, 12934533, 3979207, 1689149049) := by decide +kernel
private def ivs_Up_6_3_3 : List AQInterval := [⟨4,169,5,382407,572913,0,0,0⟩,⟨8,156,4,572914,759933,2356098726,2196169261,0⟩,⟨8,160,4,759934,909415,0,0,0⟩,⟨4,174,4,909416,1101317,5672491862,5469259622,0⟩,⟨4,178,4,1101318,1277325,0,0,0⟩,⟨4,182,4,1277326,1419285,0,0,0⟩,⟨3,189,4,1419286,1560684,9860371549,9608266624,0⟩,⟨0,203,4,1560685,1763585,19758728894,19447370131,0⟩,⟨0,169,0,1763586,4770000,0,0,0⟩]
private def mask_Up_6_3_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239940, 31239940, 10652840, 4841556440)
  | 3 => (192355, 23422515, 7853540, 3402867985)
  | 4 => (155088, 18198576, 5722038, 2563176384)
  | 8 => (119071, 12934533, 3979207, 1689149049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_3 : checkProfileFor 3301 true 3 6 3 ivs_Up_6_3_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_3) (mask := mask_Up_6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Up_6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_3_4.symm | inr hi => subst hi; exact hst_Up_6_3_3_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_4_0 : statsWU 226 69 30 = (238700, 30958460, 10596420, 4777660480) := by decide +kernel
private theorem hst_Up_6_3_4_3 : statsWU 212 63 30 = (191301, 23198013, 7809489, 3355049059) := by decide +kernel
private theorem hst_Up_6_3_4_4 : statsWU 206 57 26 = (154224, 18019728, 5689458, 2526154848) := by decide +kernel
private theorem hst_Up_6_3_4_8 : statsWU 191 52 22 = (118358, 12797637, 3954850, 1662865017) := by decide +kernel
private def ivs_Up_6_3_4 : List AQInterval := [⟨8,158,4,513478,771491,8302077884,8132300437,0⟩,⟨8,160,4,771492,903056,0,0,0⟩,⟨4,174,4,903057,1094298,5672491862,5469259622,0⟩,⟨4,178,4,1094299,1270377,0,0,0⟩,⟨4,182,4,1270378,1412307,0,0,0⟩,⟨3,189,4,1412308,1552601,9843871549,9591770991,0⟩,⟨3,192,4,1552602,1701862,1437876468,1189953541,0⟩,⟨0,206,4,1701863,1904813,9722234592,9415794262,0⟩,⟨0,168,0,1904814,4770000,0,0,0⟩]
private def mask_Up_6_3_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238700, 30958460, 10596420, 4777660480)
  | 3 => (191301, 23198013, 7809489, 3355049059)
  | 4 => (154224, 18019728, 5689458, 2526154848)
  | 8 => (118358, 12797637, 3954850, 1662865017)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_4 : checkProfileFor 3301 true 4 6 3 ivs_Up_6_3_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_4) (mask := mask_Up_6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Up_6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_4_4.symm | inr hi => subst hi; exact hst_Up_6_3_4_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_5_0 : statsWU 225 69 30 = (237460, 30678220, 10540000, 4714326240) := by decide +kernel
private theorem hst_Up_6_3_5_3 : statsWU 211 63 30 = (190247, 22974565, 7765438, 3307678083) := by decide +kernel
private theorem hst_Up_6_3_5_4 : statsWU 205 57 26 = (153360, 17841744, 5656878, 2489490144) := by decide +kernel
private theorem hst_Up_6_3_5_8 : statsWU 190 52 22 = (117645, 12661454, 3930493, 1636854064) := by decide +kernel
private def ivs_Up_6_3_5 : List AQInterval := [⟨8,161,4,644549,907037,2839081324,2672115431,0⟩,⟨4,174,4,907038,1087161,5672491862,5469259622,0⟩,⟨4,178,4,1087162,1263539,0,0,0⟩,⟨4,182,4,1263540,1405409,0,0,0⟩,⟨3,189,4,1405410,1543496,9816871549,9564778137,0⟩,⟨3,192,4,1543497,1693920,1428876468,1180955923,0⟩,⟨0,206,4,1693921,1896173,9705734592,9399298629,0⟩,⟨0,210,4,1896174,2085738,422234592,118255662,0⟩,⟨0,168,0,2085739,4770000,0,0,0⟩]
private def mask_Up_6_3_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (237460, 30678220, 10540000, 4714326240)
  | 3 => (190247, 22974565, 7765438, 3307678083)
  | 4 => (153360, 17841744, 5656878, 2489490144)
  | 8 => (117645, 12661454, 3930493, 1636854064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_5 : checkProfileFor 3301 true 5 6 3 ivs_Up_6_3_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_5) (mask := mask_Up_6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Up_6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_5_4.symm | inr hi => subst hi; exact hst_Up_6_3_5_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_6_0 : statsWU 224 69 30 = (236220, 30399220, 10483580, 4651551240) := by decide +kernel
private theorem hst_Up_6_3_6_3 : statsWU 210 63 30 = (189193, 22752171, 7721387, 3260752949) := by decide +kernel
private theorem hst_Up_6_3_6_4 : statsWU 204 57 26 = (152496, 17664624, 5624298, 2453180544) := by decide +kernel
private theorem hst_Up_6_3_6_8 : statsWU 189 52 22 = (116932, 12525984, 3906136, 1611114764) := by decide +kernel
private def ivs_Up_6_3_6 : List AQInterval := [⟨8,163,4,775620,972158,0,0,0⟩,⟨4,175,4,972159,1119992,5895987695,5691042003,0⟩,⟨4,179,4,1119993,1294832,0,0,0⟩,⟨4,182,4,1294833,1397994,0,0,0⟩,⟨3,189,4,1397995,1534531,9777871549,9525788459,0⟩,⟨3,192,4,1534532,1685873,1412376468,1164460290,0⟩,⟨0,206,4,1685874,1887656,9678734592,9372305775,0⟩,⟨0,210,4,1887657,2078228,405734592,101760029,0⟩,⟨0,214,4,2078229,2216596,0,0,0⟩,⟨0,168,0,2216597,4770000,0,0,0⟩]
private def mask_Up_6_3_6 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236220, 30399220, 10483580, 4651551240)
  | 3 => (189193, 22752171, 7721387, 3260752949)
  | 4 => (152496, 17664624, 5624298, 2453180544)
  | 8 => (116932, 12525984, 3906136, 1611114764)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_6 : checkProfileFor 3301 true 6 6 3 ivs_Up_6_3_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_6) (mask := mask_Up_6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_267.symm)
    (by intro i hi; unfold mask_Up_6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_6_4.symm | inr hi => subst hi; exact hst_Up_6_3_6_8.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_7_0 : statsWU 223 69 30 = (234980, 30121460, 10427160, 4589333000) := by decide +kernel
private theorem hst_Up_6_3_7_3 : statsWU 209 63 30 = (188139, 22530831, 7677336, 3214271549) := by decide +kernel
private theorem hst_Up_6_3_7_4 : statsWU 203 57 26 = (151632, 17488368, 5591718, 2417224320) := by decide +kernel
private def ivs_Up_6_3_7 : List AQInterval := [⟨4,177,4,906691,1185734,6348979392,6140617515,0⟩,⟨4,180,4,1185735,1323511,0,0,0⟩,⟨4,183,4,1323512,1418543,0,0,0⟩,⟨3,189,4,1418544,1525695,9723871549,9471802751,0⟩,⟨3,192,4,1525696,1676748,1385376468,1137467436,0⟩,⟨0,205,4,1676749,1838474,8954240309,8650272892,0⟩,⟨0,209,4,1838475,2029334,0,0,0⟩,⟨0,213,4,2029335,2175456,0,0,0⟩,⟨0,217,4,2175457,2297305,0,0,0⟩,⟨0,206,3,2297306,2637090,43365923801,43125695131,0⟩,⟨0,169,0,2637091,4770000,0,0,0⟩]
private def mask_Up_6_3_7 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234980, 30121460, 10427160, 4589333000)
  | 3 => (188139, 22530831, 7677336, 3214271549)
  | 4 => (151632, 17488368, 5591718, 2417224320)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_7 : checkProfileFor 3301 true 7 6 3 ivs_Up_6_3_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_7) (mask := mask_Up_6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_238.symm)
    (by intro i hi; unfold mask_Up_6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_7_3.symm | inr hi => subst hi; exact hst_Up_6_3_7_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_8_0 : statsWU 222 69 30 = (233740, 29844940, 10370740, 4527669040) := by decide +kernel
private theorem hst_Up_6_3_8_3 : statsWU 208 63 30 = (187085, 22310545, 7633285, 3168231775) := by decide +kernel
private theorem hst_Up_6_3_8_4 : statsWU 202 57 26 = (150768, 17312976, 5559138, 2381619744) := by decide +kernel
private def ivs_Up_6_3_8 : List AQInterval := [⟨4,180,4,1037762,1267823,6998467036,6785027926,0⟩,⟨4,182,4,1267824,1381989,0,0,0⟩,⟨3,189,4,1381990,1515063,9651871549,9399821807,0⟩,⟨3,192,4,1515064,1667750,1346376468,1098477758,0⟩,⟨0,205,4,1667751,1828477,8915240309,8611283214,0⟩,⟨0,209,4,1828478,2020739,0,0,0⟩,⟨0,213,4,2020740,2166909,0,0,0⟩,⟨0,217,4,2166910,2286842,0,0,0⟩,⟨4,191,3,2286843,2492669,7105114209,6950074593,0⟩,⟨0,209,3,2492670,2812072,35925923801,35687664251,0⟩,⟨0,169,0,2812073,4770000,0,0,0⟩]
private def mask_Up_6_3_8 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (233740, 29844940, 10370740, 4527669040)
  | 3 => (187085, 22310545, 7633285, 3168231775)
  | 4 => (150768, 17312976, 5559138, 2381619744)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_8 : checkProfileFor 3301 true 8 6 3 ivs_Up_6_3_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_8) (mask := mask_Up_6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => subst hi; exact hyWU_238.symm)
    (by intro i hi; unfold mask_Up_6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_8_3.symm | inr hi => subst hi; exact hst_Up_6_3_8_4.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_9_0 : statsWU 221 69 30 = (232500, 29569660, 10314320, 4466556880) := by decide +kernel
private theorem hst_Up_6_3_9_3 : statsWU 207 63 30 = (186031, 22091313, 7589234, 3122631519) := by decide +kernel
private theorem hst_Up_6_3_9_4 : statsWU 201 57 26 = (149904, 17138448, 5526558, 2346365088) := by decide +kernel
private theorem hst_Up_6_3_9_12 : statsWU 201 65 28 = (186789, 21702788, 7787863, 2986522486) := by decide +kernel
private def ivs_Up_6_3_9 : List AQInterval := [⟨4,183,4,1168833,1401516,285971140,75937893,0⟩,⟨3,189,4,1401517,1504424,9560371549,9308346024,0⟩,⟨3,191,4,1504425,1620653,845381404,599574884,0⟩,⟨3,194,4,1620654,1732168,0,0,0⟩,⟨0,207,4,1732169,1898156,10175228894,9866406564,0⟩,⟨0,210,4,1898157,2053127,285734592,0,0⟩,⟨0,214,4,2053128,2190685,0,0,0⟩,⟨4,190,3,2190686,2436208,6604117331,6450449747,0⟩,⟨12,194,3,2436209,2707165,15434534264,15245551942,0⟩,⟨0,168,0,2707166,4770000,0,0,0⟩]
private def mask_Up_6_3_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 12))))
private def pSt_Up_6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232500, 29569660, 10314320, 4466556880)
  | 3 => (186031, 22091313, 7589234, 3122631519)
  | 4 => (149904, 17138448, 5526558, 2346365088)
  | 12 => (186789, 21702788, 7787863, 2986522486)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_9 : checkProfileFor 3301 true 9 6 3 ivs_Up_6_3_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_9) (mask := mask_Up_6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_9_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_9_4.symm | inr hi => subst hi; exact hst_Up_6_3_9_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_10_0 : statsWU 220 69 30 = (231260, 29295620, 10257900, 4405994040) := by decide +kernel
private theorem hst_Up_6_3_10_1 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) := by decide +kernel
private theorem hst_Up_6_3_10_3 : statsWU 206 63 30 = (184977, 21873135, 7545183, 3077468673) := by decide +kernel
private theorem hst_Up_6_3_10_4 : statsWU 200 57 26 = (149040, 16964784, 5493978, 2311458624) := by decide +kernel
private theorem hst_Up_6_3_10_12 : statsWU 200 65 28 = (185687, 21481286, 7740680, 2942000584) := by decide +kernel
private def ivs_Up_6_3_10 : List AQInterval := [⟨4,186,4,1299904,1435328,0,0,0⟩,⟨3,190,4,1435329,1567278,366886355,123172025,0⟩,⟨3,193,4,1567279,1683217,1655371549,1405438214,0⟩,⟨0,205,4,1683218,1807378,8789240309,8485316562,0⟩,⟨0,208,4,1807379,1958654,0,0,0⟩,⟨0,212,4,1958655,2112110,1545723217,1236931059,0⟩,⟨0,215,4,2112111,2210588,0,0,0⟩,⟨4,190,3,2210589,2425994,6604117331,6450449747,0⟩,⟨12,194,3,2425995,2697513,15398534264,15209561470,0⟩,⟨1,191,3,2697514,3007720,0,0,0⟩,⟨0,168,0,3007721,4770000,0,0,0⟩]
private def mask_Up_6_3_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Up_6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231260, 29295620, 10257900, 4405994040)
  | 1 => (185535, 20615589, 7981353, 2692708329)
  | 3 => (184977, 21873135, 7545183, 3077468673)
  | 4 => (149040, 16964784, 5493978, 2311458624)
  | 12 => (185687, 21481286, 7740680, 2942000584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_10 : checkProfileFor 3301 true 10 6 3 ivs_Up_6_3_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_10) (mask := mask_Up_6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_10_4.symm | inr hi => subst hi; exact hst_Up_6_3_10_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_11_0 : statsWU 219 69 30 = (230020, 29022820, 10201480, 4345978040) := by decide +kernel
private theorem hst_Up_6_3_11_1 : statsWU 189 67 30 = (184357, 20391769, 7929180, 2650182529) := by decide +kernel
private theorem hst_Up_6_3_11_3 : statsWU 205 63 30 = (183923, 21656011, 7501132, 3032741129) := by decide +kernel
private theorem hst_Up_6_3_11_4 : statsWU 199 57 26 = (148176, 16791984, 5461398, 2276898624) := by decide +kernel
private theorem hst_Up_6_3_11_12 : statsWU 199 65 28 = (184585, 21260886, 7693497, 2897920584) := by decide +kernel
private def ivs_Up_6_3_11 : List AQInterval := [⟨3,193,4,1430975,1588079,10845852066,10585751561,0⟩,⟨3,193,4,1588080,1672635,1541371549,1291468386,0⟩,⟨0,205,4,1672636,1795300,8697740309,8393840779,0⟩,⟨0,208,4,1795301,1948707,0,0,0⟩,⟨0,211,4,1948708,2070231,761228894,454898136,0⟩,⟨0,214,4,2070232,2170535,0,0,0⟩,⟨4,189,3,2170536,2363328,6113620460,5961324908,0⟩,⟨4,192,3,2363329,2553596,929620460,778696940,0⟩,⟨12,196,3,2553597,2843963,7934538080,7749055710,0⟩,⟨1,194,3,2843964,3141893,2438535478,2253474722,0⟩,⟨0,168,0,3141894,4770000,0,0,0⟩]
private def mask_Up_6_3_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Up_6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230020, 29022820, 10201480, 4345978040)
  | 1 => (184357, 20391769, 7929180, 2650182529)
  | 3 => (183923, 21656011, 7501132, 3032741129)
  | 4 => (148176, 16791984, 5461398, 2276898624)
  | 12 => (184585, 21260886, 7693497, 2897920584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_11 : checkProfileFor 3301 true 11 6 3 ivs_Up_6_3_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_11) (mask := mask_Up_6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_11_4.symm | inr hi => subst hi; exact hst_Up_6_3_11_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_12_0 : statsWU 218 69 30 = (228780, 28751260, 10145060, 4286506400) := by decide +kernel
private theorem hst_Up_6_3_12_1 : statsWU 188 67 30 = (183179, 20169127, 7877007, 2608103191) := by decide +kernel
private theorem hst_Up_6_3_12_3 : statsWU 204 63 30 = (182869, 21439941, 7457081, 2988446779) := by decide +kernel
private theorem hst_Up_6_3_12_4 : statsWU 198 57 26 = (147312, 16620048, 5428818, 2242683360) := by decide +kernel
private theorem hst_Up_6_3_12_12 : statsWU 198 65 28 = (183483, 21041588, 7646314, 2854280282) := by decide +kernel
private def ivs_Up_6_3_12 : List AQInterval := [⟨3,196,4,1562046,1739743,2558356905,2302370908,0⟩,⟨0,207,4,1739744,1866410,9755228894,9446517724,0⟩,⟨0,210,4,1866411,2023441,8234592,0,0⟩,⟨0,213,4,2023442,2129131,0,0,0⟩,⟨0,216,4,2129132,2214125,0,0,0⟩,⟨4,190,3,2214126,2405652,6604117331,6450449747,0⟩,⟨12,193,3,2405653,2622830,14461038080,14273828363,0⟩,⟨1,190,3,2622831,2890776,8221039429,8036016785,0⟩,⟨0,216,3,2890777,3236596,11598932377,11370516045,0⟩,⟨0,167,0,3236597,4770000,0,0,0⟩]
private def mask_Up_6_3_12 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 12)))))
private def pSt_Up_6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228780, 28751260, 10145060, 4286506400)
  | 1 => (183179, 20169127, 7877007, 2608103191)
  | 3 => (182869, 21439941, 7457081, 2988446779)
  | 4 => (147312, 16620048, 5428818, 2242683360)
  | 12 => (183483, 21041588, 7646314, 2854280282)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_12 : checkProfileFor 3301 true 12 6 3 ivs_Up_6_3_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_12) (mask := mask_Up_6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_198.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_12_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_12_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_12_4.symm | inr hi => subst hi; exact hst_Up_6_3_12_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_13_0 : statsWU 217 69 30 = (227540, 28480940, 10088640, 4227576640) := by decide +kernel
private theorem hst_Up_6_3_13_1 : statsWU 187 67 30 = (182001, 19947663, 7824834, 2566467959) := by decide +kernel
private theorem hst_Up_6_3_13_4 : statsWU 197 57 26 = (146448, 16448976, 5396238, 2208811104) := by decide +kernel
private theorem hst_Up_6_3_13_12 : statsWU 197 65 28 = (182381, 20823392, 7599131, 2811077474) := by decide +kernel
private def ivs_Up_6_3_13 : List AQInterval := [⟨0,209,4,1693117,1923986,10667217562,10353766212,0⟩,⟨0,211,4,1923987,2050848,455228894,148979124,0⟩,⟨0,214,4,2050849,2147456,0,0,0⟩,⟨4,189,3,2147457,2286609,12770611095,12612835752,0⟩,⟨4,191,3,2286610,2441990,7099114209,6944076181,0⟩,⟨12,194,3,2441991,2664951,15203534264,15014613080,0⟩,⟨1,191,3,2664952,2928143,8996535478,8809739038,0⟩,⟨0,216,3,2928144,3227986,11589932377,11361518427,0⟩,⟨0,221,3,3227987,3538282,0,0,0⟩,⟨0,168,0,3538283,4770000,0,0,0⟩]
private def mask_Up_6_3_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Up_6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227540, 28480940, 10088640, 4227576640)
  | 1 => (182001, 19947663, 7824834, 2566467959)
  | 4 => (146448, 16448976, 5396238, 2208811104)
  | 12 => (182381, 20823392, 7599131, 2811077474)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_13 : checkProfileFor 3301 true 13 6 3 ivs_Up_6_3_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_13) (mask := mask_Up_6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_13_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_13_4.symm | inr hi => subst hi; exact hst_Up_6_3_13_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_14_0 : statsWU 216 69 30 = (226300, 28211860, 10032220, 4169186280) := by decide +kernel
private theorem hst_Up_6_3_14_1 : statsWU 186 67 30 = (180823, 19727377, 7772661, 2525274477) := by decide +kernel
private theorem hst_Up_6_3_14_4 : statsWU 196 57 26 = (145584, 16278768, 5363658, 2175280128) := by decide +kernel
private theorem hst_Up_6_3_14_12 : statsWU 196 65 28 = (181279, 20606298, 7551948, 2768309956) := by decide +kernel
private def ivs_Up_6_3_14 : List AQInterval := [⟨0,212,4,1824188,2071960,813723217,505124795,0⟩,⟨0,214,4,2071961,2134868,0,0,0⟩,⟨4,189,3,2134869,2272949,12745111095,12587342501,0⟩,⟨4,191,3,2272950,2430642,7090114209,6935078563,0⟩,⟨12,194,3,2430643,2653174,15103034264,14914139679,0⟩,⟨12,197,3,2653175,2864826,8591534264,8404363056,0⟩,⟨1,194,3,2864827,3116721,1928535478,1743609702,0⟩,⟨0,220,3,3116722,3459165,5130928082,4902518499,0⟩,⟨0,226,3,3459166,3767699,0,0,0⟩,⟨0,168,0,3767700,4770000,0,0,0⟩]
private def mask_Up_6_3_14 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Up_6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (226300, 28211860, 10032220, 4169186280)
  | 1 => (180823, 19727377, 7772661, 2525274477)
  | 4 => (145584, 16278768, 5363658, 2175280128)
  | 12 => (181279, 20606298, 7551948, 2768309956)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_14 : checkProfileFor 3301 true 14 6 3 ivs_Up_6_3_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_14) (mask := mask_Up_6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_14_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_14_4.symm | inr hi => subst hi; exact hst_Up_6_3_14_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_15_0 : statsWU 215 69 30 = (225060, 27944020, 9975800, 4111332840) := by decide +kernel
private theorem hst_Up_6_3_15_1 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) := by decide +kernel
private theorem hst_Up_6_3_15_4 : statsWU 195 57 26 = (144720, 16109424, 5331078, 2142088704) := by decide +kernel
private theorem hst_Up_6_3_15_12 : statsWU 195 65 28 = (180177, 20390306, 7504765, 2725975524) := by decide +kernel
private def ivs_Up_6_3_15 : List AQInterval := [⟨0,215,4,1955259,2128310,2081206323,1765565518,0⟩,⟨4,189,3,2128311,2259479,12709111095,12551352029,0⟩,⟨4,191,3,2259480,2419498,7073614209,6918582930,0⟩,⟨4,194,3,2419499,2605522,1906114209,1752450595,0⟩,⟨12,197,3,2605523,2854879,8491034264,8303889655,0⟩,⟨1,194,3,2854880,3107524,1703535478,1518669252,0⟩,⟨0,219,3,3107525,3404326,4133432377,3906991914,0⟩,⟨0,225,3,3404327,3715875,0,0,0⟩,⟨1,187,2,3715876,4384896,31570194272,31440464597,0⟩,⟨0,170,0,4384897,4770000,0,0,0⟩]
private def mask_Up_6_3_15 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Up_6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (225060, 27944020, 9975800, 4111332840)
  | 1 => (179645, 19508269, 7720488, 2484520389)
  | 4 => (144720, 16109424, 5331078, 2142088704)
  | 12 => (180177, 20390306, 7504765, 2725975524)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_15 : checkProfileFor 3301 true 15 6 3 ivs_Up_6_3_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_15) (mask := mask_Up_6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_15_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_15_4.symm | inr hi => subst hi; exact hst_Up_6_3_15_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_16_0 : statsWU 214 69 30 = (223820, 27677420, 9919380, 4054013840) := by decide +kernel
private theorem hst_Up_6_3_16_1 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) := by decide +kernel
private theorem hst_Up_6_3_16_4 : statsWU 194 57 26 = (143856, 15940944, 5298498, 2109235104) := by decide +kernel
private theorem hst_Up_6_3_16_12 : statsWU 194 65 28 = (179075, 20175416, 7457582, 2684071974) := by decide +kernel
private def ivs_Up_6_3_16 : List AQInterval := [⟨0,219,4,2086330,2144560,0,0,0⟩,⟨4,189,3,2144561,2241387,12659611095,12501865130,0⟩,⟨4,191,3,2241388,2406514,7048114209,6893089679,0⟩,⟨4,193,3,2406515,2549019,1405117331,1252825749,0⟩,⟨12,196,3,2549020,2792812,7603038080,7417643447,0⟩,⟨1,193,3,2792813,3054091,562039429,379043867,0⟩,⟨0,218,3,3054092,3345992,3155436685,2930965342,0⟩,⟨0,224,3,3345993,3660975,0,0,0⟩,⟨1,186,2,3660976,4271874,30251696927,30123370250,0⟩,⟨0,169,0,4271875,4770000,0,0,0⟩]
private def mask_Up_6_3_16 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Up_6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (223820, 27677420, 9919380, 4054013840)
  | 1 => (178467, 19290339, 7668315, 2444203339)
  | 4 => (143856, 15940944, 5298498, 2109235104)
  | 12 => (179075, 20175416, 7457582, 2684071974)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_16 : checkProfileFor 3301 true 16 6 3 ivs_Up_6_3_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_16) (mask := mask_Up_6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_16_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_16_4.symm | inr hi => subst hi; exact hst_Up_6_3_16_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_17_1 : statsWU 183 67 30 = (177289, 19073587, 7616142, 2404320971) := by decide +kernel
private theorem hst_Up_6_3_17_6 : statsWU 238 76 35 = (303912, 41747202, 14920038, 6796421478) := by decide +kernel
private theorem hst_Up_6_3_17_13 : statsWU 213 74 31 = (249216, 30978464, 11771056, 4531951776) := by decide +kernel
private def ivs_Up_6_3_17 : List AQInterval := [⟨6,238,4,2217401,2477452,11820465551,11406660541,0⟩,⟨6,241,4,2477453,2629644,0,0,0⟩,⟨6,245,4,2629645,2760540,0,0,0⟩,⟨1,192,3,2760541,2989330,0,0,0⟩,⟨13,217,3,2989331,3270238,20661869460,20406076405,0⟩,⟨13,222,3,3270239,3624691,2898874224,2649673751,0⟩,⟨13,229,3,3624692,3977985,0,0,0⟩,⟨6,252,3,3977986,4354919,0,0,0⟩,⟨6,186,0,4354920,4770000,0,0,0⟩]
private def mask_Up_6_3_17 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Up_6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177289, 19073587, 7616142, 2404320971)
  | 6 => (303912, 41747202, 14920038, 6796421478)
  | 13 => (249216, 30978464, 11771056, 4531951776)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_17 : checkProfileFor 3301 true 17 6 3 ivs_Up_6_3_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_17) (mask := mask_Up_6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_126.symm | inr hi => subst hi; exact hyWU_140.symm)
    (by intro i hi; unfold mask_Up_6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_17_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_17_6.symm | inr hi => subst hi; exact hst_Up_6_3_17_13.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_18_6 : statsWU 237 76 35 = (302400, 41387346, 14843892, 6710775750) := by decide +kernel
private theorem hst_Up_6_3_18_12 : statsWU 192 65 28 = (176871, 19748942, 7363216, 2601548704) := by decide +kernel
private theorem hst_Up_6_3_18_13 : statsWU 212 74 31 = (247808, 30678560, 11702592, 4468072224) := by decide +kernel
private def ivs_Up_6_3_18 : List AQInterval := [⟨6,241,4,2348472,2619142,0,0,0⟩,⟨6,245,4,2619143,2749635,0,0,0⟩,⟨12,199,3,2749636,2974401,869538080,685925580,0⟩,⟨13,217,3,2974402,3260338,20465369460,20209628412,0⟩,⟨13,222,3,3260339,3616525,2777374224,2528205908,0⟩,⟨13,229,3,3616526,3969084,0,0,0⟩,⟨6,252,3,3969085,4347167,0,0,0⟩,⟨6,185,0,4347168,4770000,0,0,0⟩]
private def mask_Up_6_3_18 (i : Nat) : Bool := (i == 6) || ((i == 12) || ((i == 13)))
private def pSt_Up_6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (302400, 41387346, 14843892, 6710775750)
  | 12 => (176871, 19748942, 7363216, 2601548704)
  | 13 => (247808, 30678560, 11702592, 4468072224)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_18 : checkProfileFor 3301 true 18 6 3 ivs_Up_6_3_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_18) (mask := mask_Up_6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_126.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_188.symm | inr hi => subst hi; exact hyWU_140.symm)
    (by intro i hi; unfold mask_Up_6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_18_12.symm | inr hi => subst hi; exact hst_Up_6_3_18_13.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_19_0 : statsWU 211 69 30 = (220100, 26885060, 9750120, 3885238680) := by decide +kernel
private theorem hst_Up_6_3_19_1 : statsWU 181 67 30 = (174933, 18643617, 7511796, 2325850857) := by decide +kernel
private theorem hst_Up_6_3_19_4 : statsWU 191 57 26 = (141264, 15440688, 5200758, 2012683968) := by decide +kernel
private theorem hst_Up_6_3_19_12 : statsWU 191 65 28 = (175769, 19537358, 7316033, 2560924576) := by decide +kernel
private def ivs_Up_6_3_19 : List AQInterval := [⟨4,196,3,2479543,2629950,2672607990,2516272566,0⟩,⟨12,197,3,2629951,2809655,7859534264,7672556792,0⟩,⟨12,200,3,2809656,3011434,1444034264,1258754761,0⟩,⟨0,218,3,3011435,3267354,13110923801,12878702621,0⟩,⟨0,222,3,3267355,3537697,0,0,0⟩,⟨0,227,3,3537698,3765607,0,0,0⟩,⟨1,187,2,3765608,4362034,23584199595,23458696779,0⟩,⟨1,194,2,4362035,4770000,9101696927,8978967950,0⟩]
private def mask_Up_6_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Up_6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (220100, 26885060, 9750120, 3885238680)
  | 1 => (174933, 18643617, 7511796, 2325850857)
  | 4 => (141264, 15440688, 5200758, 2012683968)
  | 12 => (175769, 19537358, 7316033, 2560924576)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_19 : checkProfileFor 3301 true 19 6 3 ivs_Up_6_3_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_19) (mask := mask_Up_6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_238.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_19_4.symm | inr hi => subst hi; exact hst_Up_6_3_19_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_20_0 : statsWU 210 69 30 = (218860, 26623420, 9693700, 3830032640) := by decide +kernel
private theorem hst_Up_6_3_20_1 : statsWU 180 67 30 = (173755, 18430399, 7459623, 2287258399) := by decide +kernel
private theorem hst_Up_6_3_20_12 : statsWU 190 65 28 = (174667, 19326876, 7268850, 2520722514) := by decide +kernel
private def ivs_Up_6_3_20 : List AQInterval := [⟨12,198,3,2610614,2845913,8290030464,8101430453,0⟩,⟨12,201,3,2845914,3045029,1934530464,1747612542,0⟩,⟨0,218,3,3045030,3257865,12966923801,12734740733,0⟩,⟨0,222,3,3257866,3528829,0,0,0⟩,⟨0,227,3,3528830,3756615,0,0,0⟩,⟨1,187,2,3756616,4261559,31067694272,30938097592,0⟩,⟨1,193,2,4261560,4770000,15517194272,15391713291,0⟩]
private def mask_Up_6_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218860, 26623420, 9693700, 3830032640)
  | 1 => (173755, 18430399, 7459623, 2287258399)
  | 12 => (174667, 19326876, 7268850, 2520722514)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_20 : checkProfileFor 3301 true 20 6 3 ivs_Up_6_3_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_20) (mask := mask_Up_6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_20_1.symm | inr hi => subst hi; exact hst_Up_6_3_20_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_21_0 : statsWU 209 69 30 = (217620, 26363020, 9637280, 3775348640) := by decide +kernel
private theorem hst_Up_6_3_21_1 : statsWU 179 67 30 = (172577, 18218359, 7407450, 2249091199) := by decide +kernel
private theorem hst_Up_6_3_21_12 : statsWU 189 65 28 = (173565, 19117496, 7221667, 2480940314) := by decide +kernel
private def ivs_Up_6_3_21 : List AQInterval := [⟨12,201,3,2741685,3034444,1678030464,1491180429,0⟩,⟨0,218,3,3034445,3248432,12797423801,12565285594,0⟩,⟨0,222,3,3248433,3519270,0,0,0⟩,⟨0,227,3,3519271,3747446,0,0,0⟩,⟨1,187,2,3747447,4251401,30910194272,30780639277,0⟩,⟨1,193,2,4251402,4770000,15418194272,15292739493,0⟩]
private def mask_Up_6_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217620, 26363020, 9637280, 3775348640)
  | 1 => (172577, 18218359, 7407450, 2249091199)
  | 12 => (173565, 19117496, 7221667, 2480940314)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_21 : checkProfileFor 3301 true 21 6 3 ivs_Up_6_3_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_21) (mask := mask_Up_6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_21_1.symm | inr hi => subst hi; exact hst_Up_6_3_21_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_22_0 : statsWU 208 69 30 = (216380, 26103860, 9580860, 3721184200) := by decide +kernel
private theorem hst_Up_6_3_22_1 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) := by decide +kernel
private theorem hst_Up_6_3_22_12 : statsWU 188 65 28 = (172463, 18909218, 7174484, 2441575772) := by decide +kernel
private def ivs_Up_6_3_22 : List AQInterval := [⟨12,203,3,2872756,3117838,0,0,0⟩,⟨0,220,3,3117839,3389329,4508428082,4280183254,0⟩,⟨0,225,3,3389330,3652405,0,0,0⟩,⟨0,229,3,3652406,3808454,0,0,0⟩,⟨1,187,2,3808455,4331515,23285699595,23160275782,0⟩,⟨1,193,2,4331516,4770000,7681199595,7559905773,0⟩]
private def mask_Up_6_3_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Up_6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (216380, 26103860, 9580860, 3721184200)
  | 1 => (171399, 18007497, 7355277, 2211346901)
  | 12 => (172463, 18909218, 7174484, 2441575772)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_22 : checkProfileFor 3301 true 22 6 3 ivs_Up_6_3_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_22) (mask := mask_Up_6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_175.symm | inr hi => subst hi; exact hyWU_188.symm)
    (by intro i hi; unfold mask_Up_6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_6_3_22_1.symm | inr hi => subst hi; exact hst_Up_6_3_22_12.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_23_0 : statsWU 207 69 30 = (215140, 25845940, 9524440, 3667536840) := by decide +kernel
private theorem hst_Up_6_3_23_1 : statsWU 177 67 30 = (170221, 17797813, 7303104, 2174023149) := by decide +kernel
private def ivs_Up_6_3_23 : List AQInterval := [⟨0,218,3,3003827,3227050,12375923801,12143897151,0⟩,⟨0,221,3,3227051,3447958,0,0,0⟩,⟨0,226,3,3447959,3685379,0,0,0⟩,⟨1,186,2,3685380,4159279,29411696927,29283592570,0⟩,⟨1,192,2,4159280,4770000,13982696927,13858676112,0⟩]
private def mask_Up_6_3_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215140, 25845940, 9524440, 3667536840)
  | 1 => (170221, 17797813, 7303104, 2174023149)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_23 : checkProfileFor 3301 true 23 6 3 ivs_Up_6_3_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_23) (mask := mask_Up_6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_23_0.symm | inr hi => subst hi; exact hst_Up_6_3_23_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_24_0 : statsWU 206 69 30 = (213900, 25589260, 9468020, 3614404080) := by decide +kernel
private theorem hst_Up_6_3_24_1 : statsWU 176 67 30 = (169043, 17589307, 7250931, 2137117587) := by decide +kernel
private def ivs_Up_6_3_24 : List AQInterval := [⟨0,221,3,3134898,3415606,4935923801,4705866271,0⟩,⟨0,225,3,3415607,3630046,0,0,0⟩,⟨0,229,3,3630047,3783282,0,0,0⟩,⟨1,187,2,3783283,4311073,22991699595,22866353594,0⟩,⟨1,193,2,4311074,4770000,7499699595,7378453810,0⟩]
private def mask_Up_6_3_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (213900, 25589260, 9468020, 3614404080)
  | 1 => (169043, 17589307, 7250931, 2137117587)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_24 : checkProfileFor 3301 true 24 6 3 ivs_Up_6_3_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_24) (mask := mask_Up_6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_24_0.symm | inr hi => subst hi; exact hst_Up_6_3_24_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_25_0 : statsWU 205 69 30 = (212660, 25333820, 9411600, 3561783440) := by decide +kernel
private theorem hst_Up_6_3_25_1 : statsWU 175 67 30 = (167865, 17381979, 7198758, 2100627859) := by decide +kernel
private def ivs_Up_6_3_25 : List AQInterval := [⟨0,223,3,3265969,3525664,0,0,0⟩,⟨0,227,3,3525665,3701498,0,0,0⟩,⟨1,186,2,3701499,4135350,28978196927,28850207303,0⟩,⟨1,191,2,4135351,4737409,12547199595,12424617905,0⟩,⟨1,198,2,4737410,4770000,0,0,0⟩]
private def mask_Up_6_3_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212660, 25333820, 9411600, 3561783440)
  | 1 => (167865, 17381979, 7198758, 2100627859)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_25 : checkProfileFor 3301 true 25 6 3 ivs_Up_6_3_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_25) (mask := mask_Up_6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_25_0.symm | inr hi => subst hi; exact hst_Up_6_3_25_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_26_0 : statsWU 204 69 30 = (211420, 25079620, 9355180, 3509672440) := by decide +kernel
private theorem hst_Up_6_3_26_1 : statsWU 174 67 30 = (166687, 17175829, 7146585, 2064551609) := by decide +kernel
private def ivs_Up_6_3_26 : List AQInterval := [⟨0,227,3,3397040,3686388,0,0,0⟩,⟨1,186,2,3686389,4123281,28721696927,28593775190,0⟩,⟨1,191,2,4123282,4728912,12389699595,12267159590,0⟩,⟨1,198,2,4728913,4770000,0,0,0⟩]
private def mask_Up_6_3_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211420, 25079620, 9355180, 3509672440)
  | 1 => (166687, 17175829, 7146585, 2064551609)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_26 : checkProfileFor 3301 true 26 6 3 ivs_Up_6_3_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_26) (mask := mask_Up_6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_26_0.symm | inr hi => subst hi; exact hst_Up_6_3_26_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_27_0 : statsWU 203 69 30 = (210180, 24826660, 9298760, 3458068600) := by decide +kernel
private theorem hst_Up_6_3_27_1 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) := by decide +kernel
private def ivs_Up_6_3_27 : List AQInterval := [⟨0,229,3,3528111,3736403,0,0,0⟩,⟨1,187,2,3736404,4187138,29440194272,29311028337,0⟩,⟨1,192,2,4187139,4770000,13304696927,13180855556,0⟩]
private def mask_Up_6_3_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Up_6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210180, 24826660, 9298760, 3458068600)
  | 1 => (165509, 16970857, 7094412, 2028886481)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_27 : checkProfileFor 3301 true 27 6 3 ivs_Up_6_3_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_27) (mask := mask_Up_6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_167.symm | inr hi => subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_6_3_27_0.symm | inr hi => subst hi; exact hst_Up_6_3_27_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_28_1 : statsWU 172 67 30 = (164331, 16767063, 7042239, 1993630119) := by decide +kernel
private def ivs_Up_6_3_28 : List AQInterval := [⟨1,186,2,3659182,4095064,28121696927,27993933990,0⟩,⟨1,191,2,4095065,4632781,19153194272,19026750963,0⟩,⟨1,197,2,4632782,4770000,4021194272,3898755899,0⟩]
private def mask_Up_6_3_28 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (164331, 16767063, 7042239, 1993630119)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_28 : checkProfileFor 3301 true 28 6 3 ivs_Up_6_3_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_28) (mask := mask_Up_6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_3_28_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_29_1 : statsWU 171 67 30 = (163153, 16564447, 6990066, 1958780167) := by decide +kernel
private def ivs_Up_6_3_29 : List AQInterval := [⟨1,187,2,3790253,4254208,21836699595,21711659284,0⟩,⟨1,193,2,4254209,4770000,13852194272,13727153961,0⟩]
private def mask_Up_6_3_29 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (163153, 16564447, 6990066, 1958780167)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_29 : checkProfileFor 3301 true 29 6 3 ivs_Up_6_3_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_29) (mask := mask_Up_6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_3_29_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_30_1 : statsWU 170 67 30 = (161975, 16363009, 6937893, 1924334269) := by decide +kernel
private def ivs_Up_6_3_30 : List AQInterval := [⟨1,189,2,3921324,4392366,23413194272,23285623483,0⟩,⟨1,194,2,4392367,4770000,7517696927,7395387182,0⟩]
private def mask_Up_6_3_30 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161975, 16363009, 6937893, 1924334269)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_30 : checkProfileFor 3301 true 30 6 3 ivs_Up_6_3_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_30) (mask := mask_Up_6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_3_30_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_31_1 : statsWU 169 67 30 = (160797, 16162749, 6885720, 1890290069) := by decide +kernel
private def ivs_Up_6_3_31 : List AQInterval := [⟨1,190,2,4052395,4538425,17173196927,17048331693,0⟩,⟨1,196,2,4538426,4770000,2216696927,2095790180,0⟩]
private def mask_Up_6_3_31 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160797, 16162749, 6885720, 1890290069)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_31 : checkProfileFor 3301 true 31 6 3 ivs_Up_6_3_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_31) (mask := mask_Up_6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_3_31_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_32_1 : statsWU 168 67 30 = (159619, 15963667, 6833547, 1856645211) := by decide +kernel
private def ivs_Up_6_3_32 : List AQInterval := [⟨1,192,2,4183466,4744679,11872196927,11748734691,0⟩,⟨1,198,2,4744680,4770000,0,0,0⟩]
private def mask_Up_6_3_32 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159619, 15963667, 6833547, 1856645211)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_32 : checkProfileFor 3301 true 32 6 3 ivs_Up_6_3_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_32) (mask := mask_Up_6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_3_32_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_33_1 : statsWU 167 67 30 = (158441, 15765763, 6781374, 1823397339) := by decide +kernel
private def ivs_Up_6_3_33 : List AQInterval := [⟨1,193,2,4314537,4770000,5618699595,5497951648,0⟩]
private def mask_Up_6_3_33 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158441, 15765763, 6781374, 1823397339)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_33 : checkProfileFor 3301 true 33 6 3 ivs_Up_6_3_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_33) (mask := mask_Up_6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_3_33_1.symm)
    (by decide +kernel)

private theorem hst_Up_6_3_34_1 : statsWU 166 67 30 = (157263, 15569037, 6729201, 1790544097) := by decide +kernel
private def ivs_Up_6_3_34 : List AQInterval := [⟨1,195,2,4445608,4770000,7096194272,6972942049,0⟩]
private def mask_Up_6_3_34 (i : Nat) : Bool := (i == 1)
private def pSt_Up_6_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (157263, 15569037, 6729201, 1790544097)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_6_3_34 : checkProfileFor 3301 true 34 6 3 ivs_Up_6_3_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_6_3) (ySt := yStLit) (pSt := pSt_Up_6_3_34) (mask := mask_Up_6_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_175.symm)
    (by intro i hi; unfold mask_Up_6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_6_3_34_1.symm)
    (by decide +kernel)

theorem groupUp_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_Up_6_3_3, hpr_Up_6_3_3⟩
  | 4 => exact ⟨ivs_Up_6_3_4, hpr_Up_6_3_4⟩
  | 5 => exact ⟨ivs_Up_6_3_5, hpr_Up_6_3_5⟩
  | 6 => exact ⟨ivs_Up_6_3_6, hpr_Up_6_3_6⟩
  | 7 => exact ⟨ivs_Up_6_3_7, hpr_Up_6_3_7⟩
  | 8 => exact ⟨ivs_Up_6_3_8, hpr_Up_6_3_8⟩
  | 9 => exact ⟨ivs_Up_6_3_9, hpr_Up_6_3_9⟩
  | 10 => exact ⟨ivs_Up_6_3_10, hpr_Up_6_3_10⟩
  | 11 => exact ⟨ivs_Up_6_3_11, hpr_Up_6_3_11⟩
  | 12 => exact ⟨ivs_Up_6_3_12, hpr_Up_6_3_12⟩
  | 13 => exact ⟨ivs_Up_6_3_13, hpr_Up_6_3_13⟩
  | 14 => exact ⟨ivs_Up_6_3_14, hpr_Up_6_3_14⟩
  | 15 => exact ⟨ivs_Up_6_3_15, hpr_Up_6_3_15⟩
  | 16 => exact ⟨ivs_Up_6_3_16, hpr_Up_6_3_16⟩
  | 17 => exact ⟨ivs_Up_6_3_17, hpr_Up_6_3_17⟩
  | 18 => exact ⟨ivs_Up_6_3_18, hpr_Up_6_3_18⟩
  | 19 => exact ⟨ivs_Up_6_3_19, hpr_Up_6_3_19⟩
  | 20 => exact ⟨ivs_Up_6_3_20, hpr_Up_6_3_20⟩
  | 21 => exact ⟨ivs_Up_6_3_21, hpr_Up_6_3_21⟩
  | 22 => exact ⟨ivs_Up_6_3_22, hpr_Up_6_3_22⟩
  | 23 => exact ⟨ivs_Up_6_3_23, hpr_Up_6_3_23⟩
  | 24 => exact ⟨ivs_Up_6_3_24, hpr_Up_6_3_24⟩
  | 25 => exact ⟨ivs_Up_6_3_25, hpr_Up_6_3_25⟩
  | 26 => exact ⟨ivs_Up_6_3_26, hpr_Up_6_3_26⟩
  | 27 => exact ⟨ivs_Up_6_3_27, hpr_Up_6_3_27⟩
  | 28 => exact ⟨ivs_Up_6_3_28, hpr_Up_6_3_28⟩
  | 29 => exact ⟨ivs_Up_6_3_29, hpr_Up_6_3_29⟩
  | 30 => exact ⟨ivs_Up_6_3_30, hpr_Up_6_3_30⟩
  | 31 => exact ⟨ivs_Up_6_3_31, hpr_Up_6_3_31⟩
  | 32 => exact ⟨ivs_Up_6_3_32, hpr_Up_6_3_32⟩
  | 33 => exact ⟨ivs_Up_6_3_33, hpr_Up_6_3_33⟩
  | 34 => exact ⟨ivs_Up_6_3_34, hpr_Up_6_3_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
