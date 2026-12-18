import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_4_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB158, yT158)
  | 1 => (yB166, yT166)
  | 3 => (yB185, yT185)
  | 4 => (yB227, yT227)
  | 6 => (yB119, yT119)
  | 8 => (yB254, yT254)
  | 12 => (yB176, yT176)
  | 13 => (yB129, yT129)
  | 17 => (yB149, yT149)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_4_2_2_0 : statsWU 228 71 31 = (253872, 33299872, 11596208, 5188489648) := by decide +kernel
private theorem hst_Hi_4_2_2_4 : statsWU 208 59 27 = (165858, 19623604, 6331934, 2779997374) := by decide +kernel
private theorem hst_Hi_4_2_2_8 : statsWU 193 54 23 = (128256, 14057024, 4451484, 1847254336) := by decide +kernel
private def ivs_Hi_4_2_2 : List AQInterval := [⟨4,168,7,258838,416524,14102070939,13729501128,0⟩,⟨4,170,7,416525,490059,2315107133,1960025966,0⟩,⟨4,173,7,490060,557034,2777085349,2413233658,0⟩,⟨4,175,7,557035,599411,0,0,0⟩,⟨8,163,6,599412,685845,311398100,72361224,0⟩,⟨8,166,6,685846,757025,882882388,637456591,0⟩,⟨4,179,6,757026,846861,6390737804,6086454375,0⟩,⟨4,182,6,846862,927880,7416719104,7104740227,0⟩,⟨0,204,7,927881,983512,0,0,0⟩,⟨0,207,7,983513,1059280,0,0,0⟩,⟨0,210,7,1059281,1127195,388625858,0,0⟩,⟨0,168,0,1127196,4770000,0,0,0⟩]
private def mask_Hi_4_2_2 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 8)))
private def pSt_Hi_4_2_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (253872, 33299872, 11596208, 5188489648)
  | 4 => (165858, 19623604, 6331934, 2779997374)
  | 8 => (128256, 14057024, 4451484, 1847254336)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_2 : checkProfileFor 0 true 2 4 2 ivs_Hi_4_2_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_2) (mask := mask_Hi_4_2_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Hi_4_2_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_2_4.symm | inr hi => subst hi; exact hst_Hi_4_2_2_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_3_0 : statsWU 227 71 31 = (252560, 33000736, 11534752, 5120286640) := by decide +kernel
private theorem hst_Hi_4_2_3_3 : statsWU 213 65 31 = (203280, 24847760, 8557456, 3614247840) := by decide +kernel
private theorem hst_Hi_4_2_3_4 : statsWU 207 59 27 = (164934, 19431412, 6295856, 2740021438) := by decide +kernel
private theorem hst_Hi_4_2_3_8 : statsWU 192 54 23 = (127488, 13908800, 4424216, 1818647104) := by decide +kernel
private def ivs_Hi_4_2_3 : List AQInterval := [⟨4,173,7,389909,552502,2696085349,2332255096,0⟩,⟨4,175,7,552503,593680,0,0,0⟩,⟨8,163,6,593681,680547,302398100,63363606,0⟩,⟨8,165,6,680548,729849,650387609,407096084,0⟩,⟨4,178,6,729850,808488,6081744066,5780028433,0⟩,⟨4,181,6,808489,897038,7040225321,6730814240,0⟩,⟨4,184,6,897039,985423,0,0,0⟩,⟨0,207,7,985424,1051625,0,0,0⟩,⟨0,209,7,1051626,1097478,0,0,0⟩,⟨3,194,6,1097479,1170248,518086996,155487046,0⟩,⟨3,197,6,1170249,1255587,2304564723,1932649565,0⟩,⟨0,168,0,1255588,4770000,0,0,0⟩]
private def mask_Hi_4_2_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_4_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (252560, 33000736, 11534752, 5120286640)
  | 3 => (203280, 24847760, 8557456, 3614247840)
  | 4 => (164934, 19431412, 6295856, 2740021438)
  | 8 => (127488, 13908800, 4424216, 1818647104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_3 : checkProfileFor 0 true 3 4 2 ivs_Hi_4_2_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_3) (mask := mask_Hi_4_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Hi_4_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_3_4.symm | inr hi => subst hi; exact hst_Hi_4_2_3_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_4_0 : statsWU 226 71 31 = (251248, 32702912, 11473296, 5052680592) := by decide +kernel
private theorem hst_Hi_4_2_4_3 : statsWU 212 65 31 = (202160, 24609200, 8509152, 3563434560) := by decide +kernel
private theorem hst_Hi_4_2_4_4 : statsWU 206 59 27 = (164010, 19240144, 6259778, 2700428962) := by decide +kernel
private theorem hst_Hi_4_2_4_8 : statsWU 191 54 23 = (126720, 13761344, 4396948, 1790335552) := by decide +kernel
private def ivs_Hi_4_2_4 : List AQInterval := [⟨4,178,7,520980,613542,3252549540,2874355827,0⟩,⟨8,163,6,613543,675332,285898100,46867973,0⟩,⟨8,165,6,675333,724676,609887609,366606803,0⟩,⟨8,167,6,724677,765835,0,0,0⟩,⟨4,179,6,765836,833289,6377237804,6072957948,0⟩,⟨4,181,6,833290,890846,7013225321,6703821386,0⟩,⟨4,183,6,890847,939499,7695712906,7381199581,0⟩,⟨4,185,6,939500,1005393,0,0,0⟩,⟨0,207,7,1005394,1043447,0,0,0⟩,⟨0,209,7,1043448,1088796,0,0,0⟩,⟨3,194,6,1088797,1162445,501586996,138991413,0⟩,⟨3,197,6,1162446,1249569,2246064723,1874165048,0⟩,⟨0,210,6,1249570,1324660,22714826372,22242883888,0⟩,⟨0,212,6,1324661,1416595,5682360486,5228469195,0⟩,⟨0,215,6,1416596,1494554,8245834853,7781088788,0⟩,⟨0,168,0,1494555,4770000,0,0,0⟩]
private def mask_Hi_4_2_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_4_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (251248, 32702912, 11473296, 5052680592)
  | 3 => (202160, 24609200, 8509152, 3563434560)
  | 4 => (164010, 19240144, 6259778, 2700428962)
  | 8 => (126720, 13761344, 4396948, 1790335552)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_4 : checkProfileFor 0 true 4 4 2 ivs_Hi_4_2_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_4) (mask := mask_Hi_4_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Hi_4_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_4_4.symm | inr hi => subst hi; exact hst_Hi_4_2_4_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_5_0 : statsWU 225 71 31 = (249936, 32406400, 11411840, 4985668880) := by decide +kernel
private theorem hst_Hi_4_2_5_3 : statsWU 211 65 31 = (201040, 24371760, 8460848, 3513097280) := by decide +kernel
private theorem hst_Hi_4_2_5_4 : statsWU 205 59 27 = (163086, 19049800, 6223700, 2661218098) := by decide +kernel
private theorem hst_Hi_4_2_5_8 : statsWU 190 54 23 = (125952, 13614656, 4369680, 1762318144) := by decide +kernel
private def ivs_Hi_4_2_5 : List AQInterval := [⟨8,167,6,652051,757897,861877186,614391753,0⟩,⟨4,179,6,757898,826050,6360737804,6056462315,0⟩,⟨4,181,6,826051,883784,6972725321,6663332105,0⟩,⟨4,183,6,883785,932725,7616212906,7301720622,0⟩,⟨4,185,6,932726,998842,0,0,0⟩,⟨4,187,6,998843,1047743,0,0,0⟩,⟨3,193,6,1047744,1099017,14957049996,14575939524,0⟩,⟨3,195,6,1099018,1186015,1025079550,659389352,0⟩,⟨3,197,6,1186016,1242215,2166564723,1794686089,0⟩,⟨3,199,6,1242216,1290349,3360549996,2982508731,0⟩,⟨0,211,6,1290350,1380124,4807869087,4357623844,0⟩,⟨0,214,6,1380125,1464266,7240843367,6779743350,0⟩,⟨0,217,6,1464267,1549841,0,0,0⟩,⟨0,211,5,1549842,1681992,35294039685,34903453220,0⟩,⟨0,168,0,1681993,4770000,0,0,0⟩]
private def mask_Hi_4_2_5 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Hi_4_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (249936, 32406400, 11411840, 4985668880)
  | 3 => (201040, 24371760, 8460848, 3513097280)
  | 4 => (163086, 19049800, 6223700, 2661218098)
  | 8 => (125952, 13614656, 4369680, 1762318144)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_5 : checkProfileFor 0 true 5 4 2 ivs_Hi_4_2_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_5) (mask := mask_Hi_4_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_254.symm)
    (by intro i hi; unfold mask_Hi_4_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_5_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_5_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_5_4.symm | inr hi => subst hi; exact hst_Hi_4_2_5_8.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_6_0 : statsWU 224 71 31 = (248624, 32111200, 11350384, 4919248880) := by decide +kernel
private theorem hst_Hi_4_2_6_1 : statsWU 194 69 31 = (200304, 22752496, 8875040, 3035561984) := by decide +kernel
private theorem hst_Hi_4_2_6_3 : statsWU 210 65 31 = (199920, 24135440, 8412544, 3463233760) := by decide +kernel
private theorem hst_Hi_4_2_6_4 : statsWU 204 59 27 = (162162, 18860380, 6187622, 2622386998) := by decide +kernel
private theorem hst_Hi_4_2_6_8 : statsWU 189 54 23 = (125184, 13468736, 4342412, 1734593344) := by decide +kernel
private theorem hst_Hi_4_2_6_12 : statsWU 204 67 29 = (200655, 23709855, 8624695, 3313558755) := by decide +kernel
private def ivs_Hi_4_2_6 : List AQInterval := [⟨4,183,6,783122,926031,7512712906,7198248015,0⟩,⟨4,185,6,926032,991062,0,0,0⟩,⟨4,187,6,991063,1038726,0,0,0⟩,⟨8,171,5,1038727,1077233,8402491849,8198531908,0⟩,⟨3,194,6,1077234,1144041,434086996,71509278,0⟩,⟨3,196,6,1144042,1207715,1509572125,1140805971,0⟩,⟨3,198,6,1207716,1260122,2625557346,2250628561,0⟩,⟨0,210,6,1260123,1339898,3970877713,3524278518,0⟩,⟨0,213,6,1339899,1430971,6282351912,5824897943,0⟩,⟨0,216,6,1430972,1504835,8701826372,8233592662,0⟩,⟨0,218,6,1504836,1568892,0,0,0⟩,⟨12,197,5,1568893,1669319,15468717459,15153954421,0⟩,⟨1,193,5,1669320,1811024,3186739024,2883787927,0⟩,⟨0,168,0,1811025,4770000,0,0,0⟩]
private def mask_Hi_4_2_6 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8) || ((i == 12))))))
private def pSt_Hi_4_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (248624, 32111200, 11350384, 4919248880)
  | 1 => (200304, 22752496, 8875040, 3035561984)
  | 3 => (199920, 24135440, 8412544, 3463233760)
  | 4 => (162162, 18860380, 6187622, 2622386998)
  | 8 => (125184, 13468736, 4342412, 1734593344)
  | 12 => (200655, 23709855, 8624695, 3313558755)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_6 : checkProfileFor 0 true 6 4 2 ivs_Hi_4_2_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_6) (mask := mask_Hi_4_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_254.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_4_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_6_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_6_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_6_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_6_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_6_8.symm | inr hi => subst hi; exact hst_Hi_4_2_6_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_7_0 : statsWU 223 71 31 = (247312, 31817312, 11288928, 4853417968) := by decide +kernel
private theorem hst_Hi_4_2_7_1 : statsWU 193 69 31 = (199056, 22510384, 8818096, 2988592256) := by decide +kernel
private theorem hst_Hi_4_2_7_3 : statsWU 209 65 31 = (198800, 23900240, 8364240, 3413841760) := by decide +kernel
private theorem hst_Hi_4_2_7_4 : statsWU 203 59 27 = (161238, 18671884, 6151544, 2583933814) := by decide +kernel
private theorem hst_Hi_4_2_7_8 : statsWU 188 54 23 = (124416, 13323584, 4315144, 1707159616) := by decide +kernel
private theorem hst_Hi_4_2_7_12 : statsWU 203 67 29 = (199485, 23471175, 8573030, 3264868035) := by decide +kernel
private def ivs_Hi_4_2_7 : List AQInterval := [⟨4,187,6,914193,1029324,0,0,0⟩,⟨8,171,5,1029325,1067501,8361991849,8158042627,0⟩,⟨8,172,5,1067502,1095398,8678487490,8472723978,0⟩,⟨8,173,5,1095399,1158906,532004999,335348667,0⟩,⟨3,197,6,1158907,1226507,1931064723,1559248418,0⟩,⟨3,199,6,1226508,1274342,2999049996,2621104408,0⟩,⟨0,211,6,1274343,1364290,4624869087,4174672278,0⟩,⟨0,214,6,1364291,1450255,6879343367,6418339027,0⟩,⟨0,216,6,1450256,1509101,0,0,0⟩,⟨0,219,6,1509102,1585686,0,0,0⟩,⟨12,197,5,1585687,1661630,15284217459,14969503252,0⟩,⟨12,200,5,1661631,1797191,3192730150,2886254487,0⟩,⟨1,196,5,1797192,1906822,0,0,0⟩,⟨0,221,5,1906823,2050787,11678039685,11293703588,0⟩,⟨0,168,0,2050788,4770000,0,0,0⟩]
private def mask_Hi_4_2_7 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 4) || ((i == 8) || ((i == 12))))))
private def pSt_Hi_4_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247312, 31817312, 11288928, 4853417968)
  | 1 => (199056, 22510384, 8818096, 2988592256)
  | 3 => (198800, 23900240, 8364240, 3413841760)
  | 4 => (161238, 18671884, 6151544, 2583933814)
  | 8 => (124416, 13323584, 4315144, 1707159616)
  | 12 => (199485, 23471175, 8573030, 3264868035)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_7 : checkProfileFor 0 true 7 4 2 ivs_Hi_4_2_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_7) (mask := mask_Hi_4_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_254.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_4_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_7_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_7_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_7_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_7_8.symm | inr hi => subst hi; exact hst_Hi_4_2_7_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_8_0 : statsWU 222 71 31 = (246000, 31524736, 11227472, 4788173520) := by decide +kernel
private theorem hst_Hi_4_2_8_1 : statsWU 192 69 31 = (197808, 22269520, 8761152, 2942105504) := by decide +kernel
private theorem hst_Hi_4_2_8_3 : statsWU 208 65 31 = (197680, 23666160, 8315936, 3364919040) := by decide +kernel
private theorem hst_Hi_4_2_8_8 : statsWU 187 54 23 = (123648, 13179200, 4287876, 1680015424) := by decide +kernel
private theorem hst_Hi_4_2_8_12 : statsWU 202 67 29 = (198315, 23233665, 8521365, 3216653505) := by decide +kernel
private def ivs_Hi_4_2_8 : List AQInterval := [⟨0,215,7,1045264,1057808,127577169,0,0⟩,⟨8,173,5,1057809,1095684,8898983146,8691436707,0⟩,⟨8,173,5,1095685,1148102,523004999,326351049,0⟩,⟨3,196,6,1148103,1187951,1274072125,905368300,0⟩,⟨3,198,6,1187952,1241739,2264057346,1889224238,0⟩,⟨3,199,6,1241740,1264578,2762049996,2384167134,0⟩,⟨0,210,6,1264579,1317138,3787877713,3341326952,0⟩,⟨0,212,6,1317139,1386303,5203860486,4750095838,0⟩,⟨0,214,6,1386304,1443041,6642343367,6181401753,0⟩,⟨0,216,6,1443042,1500727,0,0,0⟩,⟨0,218,6,1500728,1552527,0,0,0⟩,⟨0,220,6,1552528,1599882,0,0,0⟩,⟨12,198,5,1599883,1683518,15882711155,15565335857,0⟩,⟨12,200,5,1683519,1790632,3068230150,2761787438,0⟩,⟨1,196,5,1790633,1888978,5540219274,5228804534,0⟩,⟨0,220,5,1888979,2013254,10571046819,10189835906,0⟩,⟨0,224,5,2013255,2165446,0,0,0⟩,⟨0,168,0,2165447,4770000,0,0,0⟩]
private def mask_Hi_4_2_8 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 8) || ((i == 12)))))
private def pSt_Hi_4_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (246000, 31524736, 11227472, 4788173520)
  | 1 => (197808, 22269520, 8761152, 2942105504)
  | 3 => (197680, 23666160, 8315936, 3364919040)
  | 8 => (123648, 13179200, 4287876, 1680015424)
  | 12 => (198315, 23233665, 8521365, 3216653505)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_8 : checkProfileFor 0 true 8 4 2 ivs_Hi_4_2_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_8) (mask := mask_Hi_4_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_254.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_4_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_8_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_8_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_8_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_8_8.symm | inr hi => subst hi; exact hst_Hi_4_2_8_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_9_0 : statsWU 221 71 31 = (244688, 31233472, 11166016, 4723512912) := by decide +kernel
private theorem hst_Hi_4_2_9_1 : statsWU 191 69 31 = (196560, 22029904, 8704208, 2896099232) := by decide +kernel
private theorem hst_Hi_4_2_9_3 : statsWU 207 65 31 = (196560, 23433200, 8267632, 3316463360) := by decide +kernel
private theorem hst_Hi_4_2_9_12 : statsWU 201 67 29 = (197145, 22997325, 8469700, 3168912825) := by decide +kernel
private def ivs_Hi_4_2_9 : List AQInterval := [⟨3,200,6,1176335,1263756,2937542675,2556706927,0⟩,⟨3,200,6,1263757,1268958,0,0,0⟩,⟨0,210,6,1268959,1296407,3655877713,3209361888,0⟩,⟨0,211,6,1296408,1341632,4329369087,3879250487,0⟩,⟨0,213,6,1341633,1406033,5683851912,5226556346,0⟩,⟨0,215,6,1406034,1458333,7044334853,6579906785,0⟩,⟨0,217,6,1458334,1518070,0,0,0⟩,⟨0,219,6,1518071,1566268,0,0,0⟩,⟨12,197,5,1566269,1643003,14808717459,14494129101,0⟩,⟨12,199,5,1643004,1747163,2114236534,1810580762,0⟩,⟨1,195,5,1747164,1851968,4128725821,3820283817,0⟩,⟨0,219,5,1851969,1973230,9498553976,9120468247,0⟩,⟨0,223,5,1973231,2124672,0,0,0⟩,⟨0,227,5,2124673,2256259,791032576,406755632,0⟩,⟨1,196,4,2256260,2471150,13224888558,12978645735,0⟩,⟨0,168,0,2471151,4770000,0,0,0⟩]
private def mask_Hi_4_2_9 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 3) || ((i == 12))))
private def pSt_Hi_4_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (244688, 31233472, 11166016, 4723512912)
  | 1 => (196560, 22029904, 8704208, 2896099232)
  | 3 => (196560, 23433200, 8267632, 3316463360)
  | 12 => (197145, 22997325, 8469700, 3168912825)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_9 : checkProfileFor 0 true 9 4 2 ivs_Hi_4_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_9) (mask := mask_Hi_4_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_185.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_4_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_9_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_9_3.symm | inr hi => subst hi; exact hst_Hi_4_2_9_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_10_0 : statsWU 220 71 31 = (243376, 30943520, 11104560, 4659433520) := by decide +kernel
private theorem hst_Hi_4_2_10_1 : statsWU 190 69 31 = (195312, 21791536, 8647264, 2850570944) := by decide +kernel
private theorem hst_Hi_4_2_10_4 : statsWU 200 59 27 = (158466, 18111940, 6043310, 2470823278) := by decide +kernel
private theorem hst_Hi_4_2_10_12 : statsWU 200 67 29 = (195975, 22762155, 8418035, 3121643655) := by decide +kernel
private def ivs_Hi_4_2_10 : List AQInterval := [⟨0,214,6,1307406,1423549,6039343367,5578561347,0⟩,⟨0,216,6,1423550,1469978,7299326372,6831463857,0⟩,⟨0,217,6,1469979,1505827,0,0,0⟩,⟨4,195,5,1505828,1555768,0,0,0⟩,⟨4,197,5,1555769,1618338,567851835,310379867,0⟩,⟨12,198,5,1618339,1697678,1194742941,893874109,0⟩,⟨12,201,5,1697679,1807351,3503223791,3194141426,0⟩,⟨0,218,5,1807352,1929482,8459061155,8084100610,0⟩,⟨0,222,5,1929483,2061890,12261532576,11874219773,0⟩,⟨0,225,5,2061891,2187040,0,0,0⟩,⟨1,195,4,2187041,2425155,11828393867,11584628324,0⟩,⟨1,200,4,2425156,2661323,3864888558,3621123015,0⟩,⟨0,168,0,2661324,4770000,0,0,0⟩]
private def mask_Hi_4_2_10 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_4_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243376, 30943520, 11104560, 4659433520)
  | 1 => (195312, 21791536, 8647264, 2850570944)
  | 4 => (158466, 18111940, 6043310, 2470823278)
  | 12 => (195975, 22762155, 8418035, 3121643655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_10 : checkProfileFor 0 true 10 4 2 ivs_Hi_4_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_10) (mask := mask_Hi_4_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_4_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_10_4.symm | inr hi => subst hi; exact hst_Hi_4_2_10_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_11_0 : statsWU 219 71 31 = (242064, 30654880, 11043104, 4595932720) := by decide +kernel
private theorem hst_Hi_4_2_11_1 : statsWU 189 69 31 = (194064, 21554416, 8590320, 2805518144) := by decide +kernel
private theorem hst_Hi_4_2_11_4 : statsWU 199 59 27 = (157542, 17927140, 6007232, 2433863278) := by decide +kernel
private theorem hst_Hi_4_2_11_12 : statsWU 199 67 29 = (194805, 22528155, 8366370, 3074843655) := by decide +kernel
private def ivs_Hi_4_2_11 : List AQInterval := [⟨0,219,6,1438477,1530379,0,0,0⟩,⟨4,196,5,1530380,1579651,35357024,0,0⟩,⟨4,197,5,1579652,1608567,491351835,233900114,0⟩,⟨12,198,5,1608568,1648734,14858211155,14541107008,0⟩,⟨12,199,5,1648735,1727750,1776736534,1473170087,0⟩,⟨12,201,5,1727751,1799227,3246723791,2937709313,0⟩,⟨0,218,5,1799228,1921132,8360061155,7985126812,0⟩,⟨0,221,5,1921133,2025718,11117039685,10732852066,0⟩,⟨0,224,5,2025719,2146237,0,0,0⟩,⟨0,228,5,2146238,2270621,1419525494,1032270653,0⟩,⟨1,197,4,2270622,2497610,13866883276,13618373583,0⟩,⟨1,202,4,2497611,2725504,5987378023,5738868330,0⟩,⟨0,168,0,2725505,4770000,0,0,0⟩]
private def mask_Hi_4_2_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 4) || ((i == 12))))
private def pSt_Hi_4_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (242064, 30654880, 11043104, 4595932720)
  | 1 => (194064, 21554416, 8590320, 2805518144)
  | 4 => (157542, 17927140, 6007232, 2433863278)
  | 12 => (194805, 22528155, 8366370, 3074843655)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_11 : checkProfileFor 0 true 11 4 2 ivs_Hi_4_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_11) (mask := mask_Hi_4_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_227.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_4_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_11_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_11_4.symm | inr hi => subst hi; exact hst_Hi_4_2_11_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_12_6 : statsWU 243 78 36 = (326155, 45774661, 16435067, 7610066427) := by decide +kernel
private theorem hst_Hi_4_2_12_13 : statsWU 218 76 32 = (268785, 34211925, 13046176, 5123114865) := by decide +kernel
private theorem hst_Hi_4_2_12_17 : statsWU 234 72 32 = (269247, 36192299, 12497936, 5784462409) := by decide +kernel
private def ivs_Hi_4_2_12 : List AQInterval := [⟨17,234,6,1569548,1664580,3796687179,3274492038,0⟩,⟨6,242,6,1664581,1761885,6472479261,5867032426,0⟩,⟨6,245,6,1761886,1841890,9251948354,8633495799,0⟩,⟨6,248,6,1841891,1928693,0,0,0⟩,⟨13,221,5,1928694,2034236,19572441214,19146922719,0⟩,⟨13,224,5,2034237,2169763,4410457060,3995242303,0⟩,⟨13,228,5,2169764,2307563,0,0,0⟩,⟨6,250,5,2307564,2450987,20587711226,20070618726,0⟩,⟨6,254,5,2450988,2609611,5148219800,4638617499,0⟩,⟨13,226,4,2609612,2876329,25199156121,24857466558,0⟩,⟨13,167,0,2876330,4770000,0,0,0⟩]
private def mask_Hi_4_2_12 (i : Nat) : Bool := (i == 6) || ((i == 13) || ((i == 17)))
private def pSt_Hi_4_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (326155, 45774661, 16435067, 7610066427)
  | 13 => (268785, 34211925, 13046176, 5123114865)
  | 17 => (269247, 36192299, 12497936, 5784462409)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_12 : checkProfileFor 0 true 12 4 2 ivs_Hi_4_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_12) (mask := mask_Hi_4_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_119.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_129.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Hi_4_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_12_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_12_13.symm | inr hi => subst hi; exact hst_Hi_4_2_12_17.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_13_0 : statsWU 217 71 31 = (239440, 30081536, 10920192, 4470656400) := by decide +kernel
private theorem hst_Hi_4_2_13_1 : statsWU 187 69 31 = (191568, 21083920, 8476432, 2716829024) := by decide +kernel
private theorem hst_Hi_4_2_13_12 : statsWU 197 67 29 = (192465, 22063665, 8263040, 2982641805) := by decide +kernel
private def ivs_Hi_4_2_13 : List AQInterval := [⟨12,202,5,1700619,1809236,3254217459,2942687192,0⟩,⟨0,218,5,1809237,1901525,8082561155,7707700257,0⟩,⟨0,221,5,1901526,2010316,10641539685,10257477915,0⟩,⟨0,224,5,2010317,2131683,0,0,0⟩,⟨0,227,5,2131684,2230642,0,0,0⟩,⟨1,196,4,2230643,2446518,12087888558,11841946661,0⟩,⟨1,200,4,2446519,2645290,3069888558,2826333425,0⟩,⟨1,205,4,2645291,2844432,0,0,0⟩,⟨1,193,3,2844433,3188881,34459039429,34267072461,0⟩,⟨0,168,0,3188882,4770000,0,0,0⟩]
private def mask_Hi_4_2_13 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 12)))
private def pSt_Hi_4_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239440, 30081536, 10920192, 4470656400)
  | 1 => (191568, 21083920, 8476432, 2716829024)
  | 12 => (192465, 22063665, 8263040, 2982641805)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_13 : checkProfileFor 0 true 13 4 2 ivs_Hi_4_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_13) (mask := mask_Hi_4_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_166.symm | inr hi => subst hi; exact hyWU_176.symm)
    (by intro i hi; unfold mask_Hi_4_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_4_2_13_1.symm | inr hi => subst hi; exact hst_Hi_4_2_13_12.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_14_0 : statsWU 216 71 31 = (238128, 29796832, 10858736, 4408875632) := by decide +kernel
private theorem hst_Hi_4_2_14_1 : statsWU 186 69 31 = (190320, 20850544, 8419488, 2673187712) := by decide +kernel
private def ivs_Hi_4_2_14 : List AQInterval := [⟨0,219,5,1831690,1931174,8718553976,8340674687,0⟩,⟨0,222,5,1931175,2033148,11148532576,10761514347,0⟩,⟨0,225,5,2033149,2157334,0,0,0⟩,⟨0,228,5,2157335,2252310,0,0,0⟩,⟨1,196,4,2252311,2439342,11703888558,11458048293,0⟩,⟨1,200,4,2439343,2639307,2727888558,2484423941,0⟩,⟨1,205,4,2639308,2837032,0,0,0⟩,⟨0,231,4,2837033,3053417,8951228894,8642730516,0⟩,⟨1,197,3,3053418,3496920,16963047393,16778872741,0⟩,⟨0,169,0,3496921,4770000,0,0,0⟩]
private def mask_Hi_4_2_14 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238128, 29796832, 10858736, 4408875632)
  | 1 => (190320, 20850544, 8419488, 2673187712)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_14 : checkProfileFor 0 true 14 4 2 ivs_Hi_4_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_14) (mask := mask_Hi_4_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_14_0.symm | inr hi => subst hi; exact hst_Hi_4_2_14_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_15_0 : statsWU 215 71 31 = (236816, 29513440, 10797280, 4347662960) := by decide +kernel
private theorem hst_Hi_4_2_15_1 : statsWU 185 69 31 = (189072, 20618416, 8362544, 2630011904) := by decide +kernel
private def ivs_Hi_4_2_15 : List AQInterval := [⟨0,223,5,1962761,2051858,11510025494,11120100034,0⟩,⟨0,225,5,2051859,2148316,0,0,0⟩,⟨0,228,5,2148317,2242814,138525494,0,0⟩,⟨1,196,4,2242815,2431944,11274888558,11029161835,0⟩,⟨1,200,4,2431945,2633199,2343888558,2100525573,0⟩,⟨1,205,4,2633200,2829349,0,0,0⟩,⟨0,230,4,2829350,3013319,7658234592,7352340534,0⟩,⟨1,196,3,3013320,3374054,26746039429,26556113835,0⟩,⟨1,202,3,3374055,3776577,12191539429,12005465926,0⟩,⟨0,169,0,3776578,4770000,0,0,0⟩]
private def mask_Hi_4_2_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236816, 29513440, 10797280, 4347662960)
  | 1 => (189072, 20618416, 8362544, 2630011904)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_15 : checkProfileFor 0 true 15 4 2 ivs_Hi_4_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_15) (mask := mask_Hi_4_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_15_0.symm | inr hi => subst hi; exact hst_Hi_4_2_15_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_16_0 : statsWU 214 71 31 = (235504, 29231360, 10735824, 4287015760) := by decide +kernel
private theorem hst_Hi_4_2_16_1 : statsWU 184 69 31 = (187824, 20387536, 8305600, 2587299104) := by decide +kernel
private def ivs_Hi_4_2_16 : List AQInterval := [⟨0,228,5,2093832,2232164,0,0,0⟩,⟨1,196,4,2232165,2424269,10797888558,10552288081,0⟩,⟨1,200,4,2424270,2626927,1914888558,1671639115,0⟩,⟨1,205,4,2626928,2820500,0,0,0⟩,⟨0,230,4,2820501,3007430,7518734592,7212877455,0⟩,⟨1,196,3,3007431,3368705,26489539429,26299681722,0⟩,⟨1,202,3,3368706,3771463,11995039429,11809017933,0⟩,⟨0,168,0,3771464,4770000,0,0,0⟩]
private def mask_Hi_4_2_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235504, 29231360, 10735824, 4287015760)
  | 1 => (187824, 20387536, 8305600, 2587299104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_16 : checkProfileFor 0 true 16 4 2 ivs_Hi_4_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_16) (mask := mask_Hi_4_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_16_0.symm | inr hi => subst hi; exact hst_Hi_4_2_16_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_17_0 : statsWU 213 71 31 = (234192, 28950592, 10674368, 4226931408) := by decide +kernel
private theorem hst_Hi_4_2_17_1 : statsWU 183 69 31 = (186576, 20157904, 8248656, 2545046816) := by decide +kernel
private def ivs_Hi_4_2_17 : List AQInterval := [⟨1,196,4,2224903,2414652,10271388558,10025927428,0⟩,⟨1,200,4,2414653,2620448,1437888558,1194765361,0⟩,⟨1,205,4,2620449,2810930,0,0,0⟩,⟨0,230,4,2810931,3001574,7352234592,7046421522,0⟩,⟨1,195,3,3001575,3315539,24959543401,24771667518,0⟩,⟨1,201,3,3315540,3722556,10465043401,10281003729,0⟩,⟨1,208,3,3722557,4123386,0,0,0⟩,⟨0,169,0,4123387,4770000,0,0,0⟩]
private def mask_Hi_4_2_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234192, 28950592, 10674368, 4226931408)
  | 1 => (186576, 20157904, 8248656, 2545046816)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_17 : checkProfileFor 0 true 17 4 2 ivs_Hi_4_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_17) (mask := mask_Hi_4_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_17_0.symm | inr hi => subst hi; exact hst_Hi_4_2_17_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_18_0 : statsWU 212 71 31 = (232880, 28671136, 10612912, 4167407280) := by decide +kernel
private theorem hst_Hi_4_2_18_1 : statsWU 182 69 31 = (185328, 19929520, 8191712, 2503252544) := by decide +kernel
private def ivs_Hi_4_2_18 : List AQInterval := [⟨1,199,4,2355974,2572141,41393867,0,0⟩,⟨1,203,4,2572142,2729302,0,0,0⟩,⟨0,228,4,2729303,2919987,5016746044,4716097547,0⟩,⟨1,194,3,2919988,3258112,23459547393,23273653334,0⟩,⟨1,200,3,3258113,3670260,8965047393,8782989545,0⟩,⟨1,207,3,3670261,4069023,0,0,0⟩,⟨0,168,0,4069024,4770000,0,0,0⟩]
private def mask_Hi_4_2_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (232880, 28671136, 10612912, 4167407280)
  | 1 => (185328, 19929520, 8191712, 2503252544)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_18 : checkProfileFor 0 true 18 4 2 ivs_Hi_4_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_18) (mask := mask_Hi_4_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_18_0.symm | inr hi => subst hi; exact hst_Hi_4_2_18_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_19_0 : statsWU 211 71 31 = (231568, 28392992, 10551456, 4108440752) := by decide +kernel
private theorem hst_Hi_4_2_19_1 : statsWU 181 69 31 = (184080, 19702384, 8134768, 2461913792) := by decide +kernel
private def ivs_Hi_4_2_19 : List AQInterval := [⟨1,201,4,2487045,2641436,1134883276,889743319,0⟩,⟨1,205,4,2641437,2788864,0,0,0⟩,⟨0,230,4,2788865,2989890,6926234592,6620534270,0⟩,⟨1,195,3,2989891,3302968,24346043401,24158329891,0⟩,⟨1,201,3,3302969,3712293,9983543401,9799631166,0⟩,⟨1,208,3,3712294,4111352,0,0,0⟩,⟨1,191,2,4111353,4770000,43493694272,43360808844,0⟩]
private def mask_Hi_4_2_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (231568, 28392992, 10551456, 4108440752)
  | 1 => (184080, 19702384, 8134768, 2461913792)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_19 : checkProfileFor 0 true 19 4 2 ivs_Hi_4_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_19) (mask := mask_Hi_4_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_19_0.symm | inr hi => subst hi; exact hst_Hi_4_2_19_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_20_0 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hst_Hi_4_2_20_1 : statsWU 180 69 31 = (182832, 19476496, 8077824, 2421028064) := by decide +kernel
private def ivs_Hi_4_2_20 : List AQInterval := [⟨1,206,4,2618116,2808384,0,0,0⟩,⟨0,230,4,2808385,2983147,6662234592,6356604142,0⟩,⟨1,195,3,2983148,3296603,23984543401,23796925568,0⟩,⟨1,201,3,3296604,3707069,9694043401,9510207787,0⟩,⟨1,208,3,3707070,4105080,0,0,0⟩,⟨1,191,2,4105081,4770000,43357194272,43224344971,0⟩]
private def mask_Hi_4_2_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (182832, 19476496, 8077824, 2421028064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_20 : checkProfileFor 0 true 20 4 2 ivs_Hi_4_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_20) (mask := mask_Hi_4_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_20_0.symm | inr hi => subst hi; exact hst_Hi_4_2_20_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_21_0 : statsWU 209 71 31 = (228944, 27840640, 10428544, 3992170000) := by decide +kernel
private theorem hst_Hi_4_2_21_1 : statsWU 179 69 31 = (181584, 19251856, 8020880, 2380592864) := by decide +kernel
private def ivs_Hi_4_2_21 : List AQInterval := [⟨0,229,4,2749187,2938660,5397740309,5094714179,0⟩,⟨1,194,3,2938661,3237885,22484547393,22298911384,0⟩,⟨1,200,3,3237886,3653928,8194047393,8012193603,0⟩,⟨1,207,3,3653929,4050560,0,0,0⟩,⟨1,214,3,4050561,4361810,0,0,0⟩,⟨1,194,2,4361811,4770000,30745196927,30616739637,0⟩]
private def mask_Hi_4_2_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (228944, 27840640, 10428544, 3992170000)
  | 1 => (181584, 19251856, 8020880, 2380592864)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_21 : checkProfileFor 0 true 21 4 2 ivs_Hi_4_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_21) (mask := mask_Hi_4_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_21_0.symm | inr hi => subst hi; exact hst_Hi_4_2_21_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_22_0 : statsWU 208 71 31 = (227632, 27566432, 10367088, 3934860528) := by decide +kernel
private theorem hst_Hi_4_2_22_1 : statsWU 178 69 31 = (180336, 19028464, 7963936, 2340605696) := by decide +kernel
private def ivs_Hi_4_2_22 : List AQInterval := [⟨0,232,4,2880258,3063056,0,0,0⟩,⟨1,196,3,3063057,3391930,13886551404,13704783366,0⟩,⟨1,202,3,3391931,3742291,10138039429,9952509419,0⟩,⟨1,209,3,3742292,4138256,0,0,0⟩,⟨0,236,3,4138257,4517260,0,0,0⟩,⟨1,195,2,4517261,4770000,23614199595,23488688839,0⟩]
private def mask_Hi_4_2_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (227632, 27566432, 10367088, 3934860528)
  | 1 => (180336, 19028464, 7963936, 2340605696)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_22 : checkProfileFor 0 true 22 4 2 ivs_Hi_4_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_22) (mask := mask_Hi_4_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_22_0.symm | inr hi => subst hi; exact hst_Hi_4_2_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_23_1 : statsWU 177 69 31 = (179088, 18806320, 7906992, 2301064064) := by decide +kernel
private def ivs_Hi_4_2_23 : List AQInterval := [⟨1,195,3,3011329,3275937,22658543401,22471276516,0⟩,⟨1,200,3,3275938,3642686,7508547393,7326875032,0⟩,⟨1,206,3,3642687,3988307,0,0,0⟩,⟨1,213,3,3988308,4306006,0,0,0⟩,⟨1,192,2,4306007,4770000,27535202275,27409717721,0⟩]
private def mask_Hi_4_2_23 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (179088, 18806320, 7906992, 2301064064)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_23 : checkProfileFor 0 true 23 4 2 ivs_Hi_4_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_23) (mask := mask_Hi_4_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_2_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_24_1 : statsWU 176 69 31 = (177840, 18585424, 7850048, 2261965472) := by decide +kernel
private def ivs_Hi_4_2_24 : List AQInterval := [⟨1,198,3,3142400,3482683,15170543401,14985258340,0⟩,⟨1,204,3,3482684,3879489,1120043401,938477039,0⟩,⟨1,211,3,3879490,4212061,0,0,0⟩,⟨1,191,2,4212062,4770000,34336199595,34207851083,0⟩]
private def mask_Hi_4_2_24 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177840, 18585424, 7850048, 2261965472)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_24 : checkProfileFor 0 true 24 4 2 ivs_Hi_4_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_24) (mask := mask_Hi_4_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_2_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_25_1 : statsWU 175 69 31 = (176592, 18365776, 7793104, 2223307424) := by decide +kernel
private def ivs_Hi_4_2_25 : List AQInterval := [⟨1,200,3,3273471,3629994,6667047393,6485597749,0⟩,⟨1,206,3,3629995,3973653,0,0,0⟩,⟨1,213,3,3973654,4288188,0,0,0⟩,⟨1,192,2,4288189,4770000,35566196927,35436463679,0⟩]
private def mask_Hi_4_2_25 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176592, 18365776, 7793104, 2223307424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_25 : checkProfileFor 0 true 25 4 2 ivs_Hi_4_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_25) (mask := mask_Hi_4_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_2_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_26_0 : statsWU 204 71 31 = (222384, 26482720, 10121264, 3711067440) := by decide +kernel
private theorem hst_Hi_4_2_26_1 : statsWU 174 69 31 = (175344, 18147376, 7736160, 2185087424) := by decide +kernel
private def ivs_Hi_4_2_26 : List AQInterval := [⟨1,202,3,3404542,3719457,8107039429,7922046957,0⟩,⟨1,208,3,3719458,4058344,0,0,0⟩,⟨0,235,3,4058345,4412340,7218928082,6989965875,0⟩,⟨1,193,2,4412341,4770000,28540199595,28413385091,0⟩]
private def mask_Hi_4_2_26 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (222384, 26482720, 10121264, 3711067440)
  | 1 => (175344, 18147376, 7736160, 2185087424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_26 : checkProfileFor 0 true 26 4 2 ivs_Hi_4_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_26) (mask := mask_Hi_4_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_26_0.symm | inr hi => subst hi; exact hst_Hi_4_2_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_27_0 : statsWU 203 71 31 = (221072, 26215072, 10059808, 3656467248) := by decide +kernel
private theorem hst_Hi_4_2_27_1 : statsWU 173 69 31 = (174096, 17930224, 7679216, 2147302976) := by decide +kernel
private def ivs_Hi_4_2_27 : List AQInterval := [⟨1,205,3,3535613,3906615,619039429,436028781,0⟩,⟨1,211,3,3906616,4179345,0,0,0⟩,⟨0,237,3,4179346,4538435,0,0,0⟩,⟨1,195,2,4538436,4770000,22924199595,22798871459,0⟩]
private def mask_Hi_4_2_27 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (221072, 26215072, 10059808, 3656467248)
  | 1 => (174096, 17930224, 7679216, 2147302976)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_27 : checkProfileFor 0 true 27 4 2 ivs_Hi_4_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_27) (mask := mask_Hi_4_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_27_0.symm | inr hi => subst hi; exact hst_Hi_4_2_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_28_0 : statsWU 202 71 31 = (219760, 25948736, 9998352, 3602401040) := by decide +kernel
private theorem hst_Hi_4_2_28_1 : statsWU 172 69 31 = (172848, 17714320, 7622272, 2109951584) := by decide +kernel
private def ivs_Hi_4_2_28 : List AQInterval := [⟨1,207,3,3666684,3992702,0,0,0⟩,⟨0,234,3,3992703,4356650,5592932377,5366105633,0⟩,⟨1,193,2,4356651,4770000,28106699595,27979999824,0⟩]
private def mask_Hi_4_2_28 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (219760, 25948736, 9998352, 3602401040)
  | 1 => (172848, 17714320, 7622272, 2109951584)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_28 : checkProfileFor 0 true 28 4 2 ivs_Hi_4_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_28) (mask := mask_Hi_4_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_28_0.symm | inr hi => subst hi; exact hst_Hi_4_2_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_29_0 : statsWU 201 71 31 = (218448, 25683712, 9936896, 3548866192) := by decide +kernel
private theorem hst_Hi_4_2_29_1 : statsWU 171 69 31 = (171600, 17499664, 7565328, 2073030752) := by decide +kernel
private def ivs_Hi_4_2_29 : List AQInterval := [⟨1,209,3,3797755,4069549,0,0,0⟩,⟨0,235,3,4069550,4395958,6540928082,6312145319,0⟩,⟨1,193,2,4395959,4770000,27850199595,27723567711,0⟩]
private def mask_Hi_4_2_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (218448, 25683712, 9936896, 3548866192)
  | 1 => (171600, 17499664, 7565328, 2073030752)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_29 : checkProfileFor 0 true 29 4 2 ivs_Hi_4_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_29) (mask := mask_Hi_4_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_29_0.symm | inr hi => subst hi; exact hst_Hi_4_2_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_30_0 : statsWU 200 71 31 = (217136, 25420000, 9875440, 3495860080) := by decide +kernel
private theorem hst_Hi_4_2_30_1 : statsWU 170 69 31 = (170352, 17286256, 7508384, 2036537984) := by decide +kernel
private def ivs_Hi_4_2_30 : List AQInterval := [⟨0,232,3,3928826,4196974,13799428082,13568724236,0⟩,⟨0,237,3,4196975,4517997,0,0,0⟩,⟨1,195,2,4517998,4770000,22234199595,22109054079,0⟩]
private def mask_Hi_4_2_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (217136, 25420000, 9875440, 3495860080)
  | 1 => (170352, 17286256, 7508384, 2036537984)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_30 : checkProfileFor 0 true 30 4 2 ivs_Hi_4_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_30) (mask := mask_Hi_4_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_30_0.symm | inr hi => subst hi; exact hst_Hi_4_2_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_31_0 : statsWU 199 71 31 = (215824, 25157600, 9813984, 3443380080) := by decide +kernel
private theorem hst_Hi_4_2_31_1 : statsWU 169 69 31 = (169104, 17074096, 7451440, 2000470784) := by decide +kernel
private def ivs_Hi_4_2_31 : List AQInterval := [⟨0,235,3,4059897,4384568,5927428082,5698807692,0⟩,⟨1,193,2,4384569,4770000,27250199595,27123726511,0⟩]
private def mask_Hi_4_2_31 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (215824, 25157600, 9813984, 3443380080)
  | 1 => (169104, 17074096, 7451440, 2000470784)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_31 : checkProfileFor 0 true 31 4 2 ivs_Hi_4_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_31) (mask := mask_Hi_4_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_31_0.symm | inr hi => subst hi; exact hst_Hi_4_2_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_32_0 : statsWU 198 71 31 = (214512, 24896512, 9752528, 3391423568) := by decide +kernel
private theorem hst_Hi_4_2_32_1 : statsWU 168 69 31 = (167856, 16863184, 7394496, 1964826656) := by decide +kernel
private def ivs_Hi_4_2_32 : List AQInterval := [⟨0,237,3,4190968,4502614,0,0,0⟩,⟨1,194,2,4502615,4770000,20353202275,20229618557,0⟩]
private def mask_Hi_4_2_32 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_4_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (214512, 24896512, 9752528, 3391423568)
  | 1 => (167856, 16863184, 7394496, 1964826656)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_32 : checkProfileFor 0 true 32 4 2 ivs_Hi_4_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_32) (mask := mask_Hi_4_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_158.symm | inr hi => subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_4_2_32_0.symm | inr hi => subst hi; exact hst_Hi_4_2_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_33_1 : statsWU 167 69 31 = (166608, 16653520, 7337552, 1929603104) := by decide +kernel
private def ivs_Hi_4_2_33 : List AQInterval := [⟨1,192,2,4322039,4770000,25307702275,25182807266,0⟩]
private def mask_Hi_4_2_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (166608, 16653520, 7337552, 1929603104)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_33 : checkProfileFor 0 true 33 4 2 ivs_Hi_4_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_33) (mask := mask_Hi_4_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_2_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_4_2_34_1 : statsWU 166 69 31 = (165360, 16445104, 7280608, 1894797632) := by decide +kernel
private def ivs_Hi_4_2_34 : List AQInterval := [⟨1,194,2,4453110,4770000,27274196927,27146658295,0⟩]
private def mask_Hi_4_2_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_4_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (165360, 16445104, 7280608, 1894797632)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_4_2_34 : checkProfileFor 0 true 34 4 2 ivs_Hi_4_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_4_2) (ySt := yStLit) (pSt := pSt_Hi_4_2_34) (mask := mask_Hi_4_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_166.symm)
    (by intro i hi; unfold mask_Hi_4_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_4_2_34_1.symm)
    (by decide +kernel)

theorem groupHi_4_2_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 4 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_Hi_4_2_2, hpr_Hi_4_2_2⟩
  | 3 => exact ⟨ivs_Hi_4_2_3, hpr_Hi_4_2_3⟩
  | 4 => exact ⟨ivs_Hi_4_2_4, hpr_Hi_4_2_4⟩
  | 5 => exact ⟨ivs_Hi_4_2_5, hpr_Hi_4_2_5⟩
  | 6 => exact ⟨ivs_Hi_4_2_6, hpr_Hi_4_2_6⟩
  | 7 => exact ⟨ivs_Hi_4_2_7, hpr_Hi_4_2_7⟩
  | 8 => exact ⟨ivs_Hi_4_2_8, hpr_Hi_4_2_8⟩
  | 9 => exact ⟨ivs_Hi_4_2_9, hpr_Hi_4_2_9⟩
  | 10 => exact ⟨ivs_Hi_4_2_10, hpr_Hi_4_2_10⟩
  | 11 => exact ⟨ivs_Hi_4_2_11, hpr_Hi_4_2_11⟩
  | 12 => exact ⟨ivs_Hi_4_2_12, hpr_Hi_4_2_12⟩
  | 13 => exact ⟨ivs_Hi_4_2_13, hpr_Hi_4_2_13⟩
  | 14 => exact ⟨ivs_Hi_4_2_14, hpr_Hi_4_2_14⟩
  | 15 => exact ⟨ivs_Hi_4_2_15, hpr_Hi_4_2_15⟩
  | 16 => exact ⟨ivs_Hi_4_2_16, hpr_Hi_4_2_16⟩
  | 17 => exact ⟨ivs_Hi_4_2_17, hpr_Hi_4_2_17⟩
  | 18 => exact ⟨ivs_Hi_4_2_18, hpr_Hi_4_2_18⟩
  | 19 => exact ⟨ivs_Hi_4_2_19, hpr_Hi_4_2_19⟩
  | 20 => exact ⟨ivs_Hi_4_2_20, hpr_Hi_4_2_20⟩
  | 21 => exact ⟨ivs_Hi_4_2_21, hpr_Hi_4_2_21⟩
  | 22 => exact ⟨ivs_Hi_4_2_22, hpr_Hi_4_2_22⟩
  | 23 => exact ⟨ivs_Hi_4_2_23, hpr_Hi_4_2_23⟩
  | 24 => exact ⟨ivs_Hi_4_2_24, hpr_Hi_4_2_24⟩
  | 25 => exact ⟨ivs_Hi_4_2_25, hpr_Hi_4_2_25⟩
  | 26 => exact ⟨ivs_Hi_4_2_26, hpr_Hi_4_2_26⟩
  | 27 => exact ⟨ivs_Hi_4_2_27, hpr_Hi_4_2_27⟩
  | 28 => exact ⟨ivs_Hi_4_2_28, hpr_Hi_4_2_28⟩
  | 29 => exact ⟨ivs_Hi_4_2_29, hpr_Hi_4_2_29⟩
  | 30 => exact ⟨ivs_Hi_4_2_30, hpr_Hi_4_2_30⟩
  | 31 => exact ⟨ivs_Hi_4_2_31, hpr_Hi_4_2_31⟩
  | 32 => exact ⟨ivs_Hi_4_2_32, hpr_Hi_4_2_32⟩
  | 33 => exact ⟨ivs_Hi_4_2_33, hpr_Hi_4_2_33⟩
  | 34 => exact ⟨ivs_Hi_4_2_34, hpr_Hi_4_2_34⟩
  | _ + 35 => omega

private def pTbl_Up_11_2 (idx : Nat) : BTree Nat × BTree Nat :=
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

private theorem hst_Up_11_2_9_0 : statsWU 221 64 31 = (206720, 26051344, 8585088, 3923630192) := by decide +kernel
private theorem hst_Up_11_2_9_3 : statsWU 207 58 31 = (161100, 18942375, 6068395, 2669450175) := by decide +kernel
private theorem hst_Up_11_2_9_4 : statsWU 201 52 27 = (128304, 14518278, 4338828, 1981773378) := by decide +kernel
private def ivs_Up_11_2_9 : List AQInterval := [⟨4,170,2,1150828,1796729,13405235566,13296707279,0⟩,⟨4,174,2,1796730,2250353,0,0,0⟩,⟨3,183,2,2250354,2644677,6194688230,6069275930,0⟩,⟨3,188,2,2644678,3026930,0,0,0⟩,⟨0,202,2,3026931,3485569,14078614442,13921821674,0⟩,⟨0,207,2,3485570,3962508,0,0,0⟩,⟨0,170,0,3962509,4770000,0,0,0⟩]
private def mask_Up_11_2_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (206720, 26051344, 8585088, 3923630192)
  | 3 => (161100, 18942375, 6068395, 2669450175)
  | 4 => (128304, 14518278, 4338828, 1981773378)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_9 : checkProfileFor 3301 true 9 11 2 ivs_Up_11_2_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_9) (mask := mask_Up_11_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Up_11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_9_3.symm | inr hi => subst hi; exact hst_Up_11_2_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_10_0 : statsWU 220 64 31 = (205632, 25810896, 8538864, 3870491184) := by decide +kernel
private theorem hst_Up_11_2_10_3 : statsWU 206 58 31 = (160200, 18756075, 6033740, 2630886075) := by decide +kernel
private theorem hst_Up_11_2_10_4 : statsWU 200 52 27 = (127575, 14371749, 4313673, 1952321049) := by decide +kernel
private def ivs_Up_11_2_10 : List AQInterval := [⟨4,171,2,1281899,1914955,9938737626,9831944626,0⟩,⟨4,175,2,1914956,2303522,0,0,0⟩,⟨3,184,2,2303523,2696562,6554685770,6428201570,0⟩,⟨3,189,2,2696563,3073077,0,0,0⟩,⟨0,203,2,3073078,3604747,8560117291,8405916139,0⟩,⟨0,209,2,3604748,4076670,0,0,0⟩,⟨0,169,0,4076671,4770000,0,0,0⟩]
private def mask_Up_11_2_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205632, 25810896, 8538864, 3870491184)
  | 3 => (160200, 18756075, 6033740, 2630886075)
  | 4 => (127575, 14371749, 4313673, 1952321049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_10 : checkProfileFor 3301 true 10 11 2 ivs_Up_11_2_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_10) (mask := mask_Up_11_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Up_11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_10_3.symm | inr hi => subst hi; exact hst_Up_11_2_10_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_11_0 : statsWU 219 64 31 = (204544, 25571536, 8492640, 3817831984) := by decide +kernel
private theorem hst_Up_11_2_11_3 : statsWU 205 58 31 = (159300, 18570675, 5999085, 2592693675) := by decide +kernel
private theorem hst_Up_11_2_11_4 : statsWU 199 52 27 = (126846, 14225949, 4288518, 1923161049) := by decide +kernel
private def ivs_Up_11_2_11 : List AQInterval := [⟨4,173,2,1412970,2007331,10303233514,10194711579,0⟩,⟨4,176,2,2007332,2352904,0,0,0⟩,⟨3,185,2,2352905,2805352,2144688230,2020347830,0⟩,⟨0,200,2,2805353,3267123,18974614442,18816525866,0⟩,⟨0,205,2,3267124,3780476,3664117291,3511211947,0⟩,⟨0,211,2,3780477,4173997,0,0,0⟩,⟨0,169,0,4173998,4770000,0,0,0⟩]
private def mask_Up_11_2_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204544, 25571536, 8492640, 3817831984)
  | 3 => (159300, 18570675, 5999085, 2592693675)
  | 4 => (126846, 14225949, 4288518, 1923161049)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_11 : checkProfileFor 3301 true 11 11 2 ivs_Up_11_2_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_11) (mask := mask_Up_11_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Up_11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_11_3.symm | inr hi => subst hi; exact hst_Up_11_2_11_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_12_0 : statsWU 218 64 31 = (203456, 25333264, 8446416, 3765650416) := by decide +kernel
private theorem hst_Up_11_2_12_3 : statsWU 204 58 31 = (158400, 18386175, 5964430, 2554871175) := by decide +kernel
private theorem hst_Up_11_2_12_4 : statsWU 198 52 27 = (126117, 14080878, 4263363, 1894291920) := by decide +kernel
private def ivs_Up_11_2_12 : List AQInterval := [⟨4,174,2,1544041,2123605,6835235566,6728446139,0⟩,⟨4,178,2,2123606,2445669,0,0,0⟩,⟨3,186,2,2445670,2855162,2504685770,2379273470,0⟩,⟨0,200,2,2855163,3256577,18974614442,18816525866,0⟩,⟨0,205,2,3256578,3770661,3664117291,3511211947,0⟩,⟨0,211,2,3770662,4164179,0,0,0⟩,⟨0,168,0,4164180,4770000,0,0,0⟩]
private def mask_Up_11_2_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203456, 25333264, 8446416, 3765650416)
  | 3 => (158400, 18386175, 5964430, 2554871175)
  | 4 => (126117, 14080878, 4263363, 1894291920)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_12 : checkProfileFor 3301 true 12 11 2 ivs_Up_11_2_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_12) (mask := mask_Up_11_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Up_11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_12_3.symm | inr hi => subst hi; exact hst_Up_11_2_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_13_0 : statsWU 217 64 31 = (202368, 25096080, 8400192, 3713944304) := by decide +kernel
private theorem hst_Up_11_2_13_3 : statsWU 203 58 31 = (157500, 18202575, 5929775, 2517416775) := by decide +kernel
private theorem hst_Up_11_2_13_4 : statsWU 197 52 27 = (125388, 13936536, 4238208, 1865712204) := by decide +kernel
private def ivs_Up_11_2_13 : List AQInterval := [⟨4,175,2,1675112,2233022,3373237626,3268182295,0⟩,⟨3,183,2,2233023,2608501,6193188230,6067776327,0⟩,⟨3,188,2,2608502,2991148,0,0,0⟩,⟨0,202,2,2991149,3444864,14078614442,13921821674,0⟩,⟨0,207,2,3444865,3924843,0,0,0⟩,⟨0,212,2,3924844,4202881,0,0,0⟩,⟨0,191,1,4202882,4770000,81238309359,81141123759,0⟩]
private def mask_Up_11_2_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202368, 25096080, 8400192, 3713944304)
  | 3 => (157500, 18202575, 5929775, 2517416775)
  | 4 => (125388, 13936536, 4238208, 1865712204)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_13 : checkProfileFor 3301 true 13 11 2 ivs_Up_11_2_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_13) (mask := mask_Up_11_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Up_11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_13_3.symm | inr hi => subst hi; exact hst_Up_11_2_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_14_0 : statsWU 216 64 31 = (201280, 24859984, 8353968, 3662711472) := by decide +kernel
private theorem hst_Up_11_2_14_3 : statsWU 202 58 31 = (156600, 18019875, 5895120, 2480328675) := by decide +kernel
private theorem hst_Up_11_2_14_4 : statsWU 196 52 27 = (124659, 13792923, 4213053, 1837420443) := by decide +kernel
private def ivs_Up_11_2_14 : List AQInterval := [⟨4,177,2,1806183,2385088,92737626,0,0⟩,⟨3,185,2,2385089,2778940,2143188230,2018848227,0⟩,⟨3,190,2,2778941,3086577,0,0,0⟩,⟨0,203,2,3086578,3565350,8560117291,8405916139,0⟩,⟨0,208,2,3565351,3978551,0,0,0⟩,⟨0,213,2,3978552,4237269,0,0,0⟩,⟨3,181,1,4237270,4770000,51946344731,51870954431,0⟩]
private def mask_Up_11_2_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201280, 24859984, 8353968, 3662711472)
  | 3 => (156600, 18019875, 5895120, 2480328675)
  | 4 => (124659, 13792923, 4213053, 1837420443)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_14 : checkProfileFor 3301 true 14 11 2 ivs_Up_11_2_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_14) (mask := mask_Up_11_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Up_11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_14_3.symm | inr hi => subst hi; exact hst_Up_11_2_14_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_15_0 : statsWU 215 64 31 = (200192, 24624976, 8307744, 3611949744) := by decide +kernel
private theorem hst_Up_11_2_15_3 : statsWU 201 58 31 = (155700, 17838075, 5860465, 2443605075) := by decide +kernel
private theorem hst_Up_11_2_15_4 : statsWU 195 52 27 = (123930, 13650039, 4187898, 1809415179) := by decide +kernel
private def ivs_Up_11_2_15 : List AQInterval := [⟨4,178,2,1937254,2421544,259235566,154186587,0⟩,⟨3,185,2,2421545,2769609,2138688230,2014349418,0⟩,⟨3,190,2,2769610,3077135,0,0,0⟩,⟨0,203,2,3077136,3554794,8560117291,8405916139,0⟩,⟨0,208,2,3554795,3969085,0,0,0⟩,⟨0,213,2,3969086,4226797,0,0,0⟩,⟨0,216,2,4226798,4333737,0,0,0⟩,⟨3,182,1,4333738,4770000,49246344731,49171669031,0⟩]
private def mask_Up_11_2_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_11_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200192, 24624976, 8307744, 3611949744)
  | 3 => (155700, 17838075, 5860465, 2443605075)
  | 4 => (123930, 13650039, 4187898, 1809415179)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_15 : checkProfileFor 3301 true 15 11 2 ivs_Up_11_2_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_15) (mask := mask_Up_11_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_262.symm)
    (by intro i hi; unfold mask_Up_11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_15_3.symm | inr hi => subst hi; exact hst_Up_11_2_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_16_0 : statsWU 214 64 31 = (199104, 24391056, 8261520, 3561656944) := by decide +kernel
private theorem hst_Up_11_2_16_3 : statsWU 200 58 31 = (154800, 17657175, 5825810, 2407244175) := by decide +kernel
private theorem hst_Up_11_2_16_4 : statsWU 194 52 27 = (123201, 13507884, 4162743, 1781694954) := by decide +kernel
private theorem hst_Up_11_2_16_14 : statsWU 164 47 23 = (84900, 7929400, 2586100, 886462900) := by decide +kernel
private def ivs_Up_11_2_16 : List AQInterval := [⟨4,180,2,2068325,2492496,0,0,0⟩,⟨3,186,2,2492497,2819492,2474685770,2349281410,0⟩,⟨0,200,2,2819493,3211182,18944614442,18786533806,0⟩,⟨0,204,2,3211183,3605895,9176614442,9021119070,0⟩,⟨0,209,2,3605896,4020202,0,0,0⟩,⟨0,214,2,4020203,4256230,0,0,0⟩,⟨0,217,2,4256231,4341715,0,0,0⟩,⟨14,155,1,4341716,4770000,14228909886,14189368686,0⟩]
private def mask_Up_11_2_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 14))))
private def pSt_Up_11_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199104, 24391056, 8261520, 3561656944)
  | 3 => (154800, 17657175, 5825810, 2407244175)
  | 4 => (123201, 13507884, 4162743, 1781694954)
  | 14 => (84900, 7929400, 2586100, 886462900)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_16 : checkProfileFor 3301 true 16 11 2 ivs_Up_11_2_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_16) (mask := mask_Up_11_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_262.symm | inr hi => subst hi; exact hyWU_285.symm)
    (by intro i hi; unfold mask_Up_11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_16_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_16_4.symm | inr hi => subst hi; exact hst_Up_11_2_16_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_17_0 : statsWU 213 64 31 = (198016, 24158224, 8215296, 3511830896) := by decide +kernel
private theorem hst_Up_11_2_17_3 : statsWU 199 58 31 = (153900, 17477175, 5791155, 2371244175) := by decide +kernel
private theorem hst_Up_11_2_17_14 : statsWU 163 47 23 = (84300, 7831000, 2567400, 870325300) := by decide +kernel
private def ivs_Up_11_2_17 : List AQInterval := [⟨3,186,2,2199396,2740730,7136680878,7008100518,0⟩,⟨3,189,2,2740731,3008217,0,0,0⟩,⟨0,202,2,3008218,3402960,14048614442,13891829614,0⟩,⟨0,206,2,3402961,3781271,4280614442,4126414878,0⟩,⟨0,211,2,3781272,4115202,0,0,0⟩,⟨0,215,2,4115203,4279628,0,0,0⟩,⟨0,217,2,4279629,4325868,0,0,0⟩,⟨14,155,1,4325869,4770000,14228909886,14189368686,0⟩]
private def mask_Up_11_2_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 14)))
private def pSt_Up_11_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198016, 24158224, 8215296, 3511830896)
  | 3 => (153900, 17477175, 5791155, 2371244175)
  | 14 => (84300, 7831000, 2567400, 870325300)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_17 : checkProfileFor 3301 true 17 11 2 ivs_Up_11_2_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_17) (mask := mask_Up_11_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_191.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_230.symm | inr hi => subst hi; exact hyWU_285.symm)
    (by intro i hi; unfold mask_Up_11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_17_3.symm | inr hi => subst hi; exact hst_Up_11_2_17_14.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_18_6 : statsWU 237 71 36 = (269730, 36602916, 12426672, 5918634330) := by decide +kernel
private theorem hst_Up_11_2_18_10 : statsWU 228 61 32 = (196912, 25368912, 7811008, 3931156128) := by decide +kernel
private theorem hst_Up_11_2_18_15 : statsWU 228 64 32 = (214533, 27790554, 8921264, 4313187054) := by decide +kernel
private def ivs_Up_11_2_18 : List AQInterval := [⟨10,208,2,2330467,2960268,18074602851,17912150848,0⟩,⟨10,213,2,2960269,3435526,4283605560,4125879048,0⟩,⟨15,218,2,3435527,3923993,1183082613,1017066741,0⟩,⟨6,230,2,3923994,4441203,11508986195,11301959429,0⟩,⟨6,236,2,4441204,4770000,0,0,0⟩]
private def mask_Up_11_2_18 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (269730, 36602916, 12426672, 5918634330)
  | 10 => (196912, 25368912, 7811008, 3931156128)
  | 15 => (214533, 27790554, 8921264, 4313187054)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_18 : checkProfileFor 3301 true 18 11 2 ivs_Up_11_2_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_18) (mask := mask_Up_11_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Up_11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_18_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_18_10.symm | inr hi => subst hi; exact hst_Up_11_2_18_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_19_6 : statsWU 236 71 36 = (268398, 36287232, 12363846, 5843817222) := by decide +kernel
private theorem hst_Up_11_2_19_10 : statsWU 227 61 32 = (195920, 25142736, 7770832, 3879588000) := by decide +kernel
private theorem hst_Up_11_2_19_15 : statsWU 227 64 32 = (213444, 27542262, 8874976, 4256576478) := by decide +kernel
private def ivs_Up_11_2_19 : List AQInterval := [⟨10,209,2,2461538,3008580,18470600148,18306970246,0⟩,⟨10,213,2,3008581,3427764,4283605560,4125879048,0⟩,⟨15,218,2,3427765,3915249,1183082613,1017066741,0⟩,⟨6,230,2,3915250,4431719,11507486195,11300459826,0⟩,⟨6,236,2,4431720,4770000,0,0,0⟩]
private def mask_Up_11_2_19 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (268398, 36287232, 12363846, 5843817222)
  | 10 => (195920, 25142736, 7770832, 3879588000)
  | 15 => (213444, 27542262, 8874976, 4256576478)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_19 : checkProfileFor 3301 true 19 11 2 ivs_Up_11_2_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_19) (mask := mask_Up_11_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Up_11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_19_10.symm | inr hi => subst hi; exact hst_Up_11_2_19_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_20_6 : statsWU 235 71 36 = (267066, 35972880, 12301020, 5769630150) := by decide +kernel
private theorem hst_Up_11_2_20_10 : statsWU 226 61 32 = (194928, 24917552, 7730656, 3828471232) := by decide +kernel
private theorem hst_Up_11_2_20_16 : statsWU 226 62 32 = (200704, 25703168, 8088768, 3951253248) := by decide +kernel
private def ivs_Up_11_2_20 : List AQInterval := [⟨10,211,2,2592609,3181744,14006600148,13844151718,0⟩,⟨16,215,2,3181745,3599682,3554596866,3393611778,0⟩,⟨6,226,2,3599683,4104966,15833493075,15628053118,0⟩,⟨6,232,2,4104967,4606284,5513486195,5308046238,0⟩,⟨6,238,2,4606285,4770000,0,0,0⟩]
private def mask_Up_11_2_20 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (267066, 35972880, 12301020, 5769630150)
  | 10 => (194928, 24917552, 7730656, 3828471232)
  | 16 => (200704, 25703168, 8088768, 3951253248)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_20 : checkProfileFor 3301 true 20 11 2 ivs_Up_11_2_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_20) (mask := mask_Up_11_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Up_11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_20_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_20_10.symm | inr hi => subst hi; exact hst_Up_11_2_20_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_21_6 : statsWU 234 71 36 = (265734, 35659860, 12238194, 5696070450) := by decide +kernel
private theorem hst_Up_11_2_21_10 : statsWU 225 61 32 = (193936, 24693360, 7690480, 3777803840) := by decide +kernel
private theorem hst_Up_11_2_21_16 : statsWU 225 62 32 = (199680, 25471744, 8046608, 3898951424) := by decide +kernel
private def ivs_Up_11_2_21 : List AQInterval := [⟨10,212,2,2723680,3296624,9142102851,8982014983,0⟩,⟨16,217,2,3296625,3744669,0,0,0⟩,⟨6,228,2,3744670,4223495,17472986195,17264380957,0⟩,⟨6,233,2,4223496,4704984,0,0,0⟩,⟨6,239,2,4704985,4770000,0,0,0⟩]
private def mask_Up_11_2_21 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 16)))
private def pSt_Up_11_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (265734, 35659860, 12238194, 5696070450)
  | 10 => (193936, 24693360, 7690480, 3777803840)
  | 16 => (199680, 25471744, 8046608, 3898951424)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_21 : checkProfileFor 3301 true 21 11 2 ivs_Up_11_2_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_21) (mask := mask_Up_11_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Up_11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_21_10.symm | inr hi => subst hi; exact hst_Up_11_2_21_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_22_6 : statsWU 233 71 36 = (264402, 35348172, 12175368, 5623135458) := by decide +kernel
private theorem hst_Up_11_2_22_10 : statsWU 224 61 32 = (192944, 24470160, 7650304, 3727583840) := by decide +kernel
private theorem hst_Up_11_2_22_15 : statsWU 224 64 32 = (210177, 26803920, 8736112, 4089709008) := by decide +kernel
private def ivs_Up_11_2_22 : List AQInterval := [⟨10,214,2,2854751,3388432,9923597451,9761158946,0⟩,⟨15,218,2,3388433,3829232,7159076806,6989173907,0⟩,⟨6,229,2,3829233,4344012,10652489630,10447053246,0⟩,⟨6,235,2,4344013,4770000,0,0,0⟩]
private def mask_Up_11_2_22 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (264402, 35348172, 12175368, 5623135458)
  | 10 => (192944, 24470160, 7650304, 3727583840)
  | 15 => (210177, 26803920, 8736112, 4089709008)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_22 : checkProfileFor 3301 true 22 11 2 ivs_Up_11_2_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_22) (mask := mask_Up_11_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Up_11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_22_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_22_10.symm | inr hi => subst hi; exact hst_Up_11_2_22_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_23_6 : statsWU 232 71 36 = (263070, 35037816, 12112542, 5550822510) := by decide +kernel
private theorem hst_Up_11_2_23_10 : statsWU 223 61 32 = (191952, 24247952, 7610128, 3677809248) := by decide +kernel
private theorem hst_Up_11_2_23_15 : statsWU 223 64 32 = (209088, 26559984, 8689824, 4035067344) := by decide +kernel
private def ivs_Up_11_2_23 : List AQInterval := [⟨10,215,2,2985822,3501435,5063600148,4903518632,0⟩,⟨15,219,2,3501436,3938985,1717079706,1549768423,0⟩,⟨6,230,2,3938986,4394806,11456486195,11249473324,0⟩,⟨6,235,2,4394807,4770000,0,0,0⟩]
private def mask_Up_11_2_23 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15)))
private def pSt_Up_11_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (263070, 35037816, 12112542, 5550822510)
  | 10 => (191952, 24247952, 7610128, 3677809248)
  | 15 => (209088, 26559984, 8689824, 4035067344)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_23 : checkProfileFor 3301 true 23 11 2 ivs_Up_11_2_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_23) (mask := mask_Up_11_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_210.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Up_11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_23_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_11_2_23_10.symm | inr hi => subst hi; exact hst_Up_11_2_23_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_24_6 : statsWU 231 71 36 = (261738, 34728792, 12049716, 5479128942) := by decide +kernel
private theorem hst_Up_11_2_24_10 : statsWU 222 61 32 = (190960, 24026736, 7569952, 3628478080) := by decide +kernel
private def ivs_Up_11_2_24 : List AQInterval := [⟨10,217,2,3116893,3654970,599600148,440700104,0⟩,⟨6,227,2,3654971,4132008,16577489630,16370485096,0⟩,⟨6,232,2,4132009,4611005,0,0,0⟩,⟨6,238,2,4611006,4770000,0,0,0⟩]
private def mask_Up_11_2_24 (i : Nat) : Bool := (i == 6) || ((i == 10))
private def pSt_Up_11_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261738, 34728792, 12049716, 5479128942)
  | 10 => (190960, 24026736, 7569952, 3628478080)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_24 : checkProfileFor 3301 true 24 11 2 ivs_Up_11_2_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_24) (mask := mask_Up_11_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_210.symm)
    (by intro i hi; unfold mask_Up_11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_24_6.symm | inr hi => subst hi; exact hst_Up_11_2_24_10.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_25_6 : statsWU 230 71 36 = (260406, 34421100, 11986890, 5408052090) := by decide +kernel
private theorem hst_Up_11_2_25_16 : statsWU 221 62 32 = (195584, 24556288, 7877968, 3694341888) := by decide +kernel
private def ivs_Up_11_2_25 : List AQInterval := [⟨16,218,2,3247964,3767982,0,0,0⟩,⟨6,228,2,3767983,4249504,9788493075,9584653028,0⟩,⟨6,234,2,4249505,4732220,0,0,0⟩,⟨6,240,2,4732221,4770000,0,0,0⟩]
private def mask_Up_11_2_25 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260406, 34421100, 11986890, 5408052090)
  | 16 => (195584, 24556288, 7877968, 3694341888)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_25 : checkProfileFor 3301 true 25 11 2 ivs_Up_11_2_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_25) (mask := mask_Up_11_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Up_11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_25_6.symm | inr hi => subst hi; exact hst_Up_11_2_25_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_26_6 : statsWU 229 71 36 = (259074, 34114740, 11924064, 5337589290) := by decide +kernel
private theorem hst_Up_11_2_26_16 : statsWU 220 62 32 = (194560, 24329984, 7835808, 3644328704) := by decide +kernel
private def ivs_Up_11_2_26 : List AQInterval := [⟨16,220,2,3379035,3860580,194588566,31197658,0⟩,⟨6,229,2,3860581,4305500,10541489630,10336082624,0⟩,⟨6,235,2,4305501,4770000,0,0,0⟩]
private def mask_Up_11_2_26 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_11_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (259074, 34114740, 11924064, 5337589290)
  | 16 => (194560, 24329984, 7835808, 3644328704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_26 : checkProfileFor 3301 true 26 11 2 ivs_Up_11_2_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_26) (mask := mask_Up_11_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_203.symm)
    (by intro i hi; unfold mask_Up_11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_26_6.symm | inr hi => subst hi; exact hst_Up_11_2_26_16.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_27_6 : statsWU 228 71 36 = (257742, 33809712, 11861238, 5267737878) := by decide +kernel
private theorem hst_Up_11_2_27_15 : statsWU 219 64 32 = (204732, 25595130, 8504672, 3821346738) := by decide +kernel
private def ivs_Up_11_2_27 : List AQInterval := [⟨15,221,2,3510106,4007625,2656073914,2486214685,0⟩,⟨6,231,2,4007626,4482986,4547489630,4343669036,0⟩,⟨6,236,2,4482987,4770000,0,0,0⟩]
private def mask_Up_11_2_27 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_11_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257742, 33809712, 11861238, 5267737878)
  | 15 => (204732, 25595130, 8504672, 3821346738)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_27 : checkProfileFor 3301 true 27 11 2 ivs_Up_11_2_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_27) (mask := mask_Up_11_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_190.symm)
    (by intro i hi; unfold mask_Up_11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_27_6.symm | inr hi => subst hi; exact hst_Up_11_2_27_15.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_28_6 : statsWU 227 71 36 = (256410, 33506016, 11798412, 5198495190) := by decide +kernel
private theorem hst_Up_11_2_28_17 : statsWU 218 65 32 = (209253, 26104078, 8823034, 3882465202) := by decide +kernel
private def ivs_Up_11_2_28 : List AQInterval := [⟨17,223,2,3641177,4182190,1585065325,1412079721,0⟩,⟨6,233,2,4182191,4639392,0,0,0⟩,⟨6,238,2,4639393,4770000,0,0,0⟩]
private def mask_Up_11_2_28 (i : Nat) : Bool := (i == 6) || ((i == 17))
private def pSt_Up_11_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256410, 33506016, 11798412, 5198495190)
  | 17 => (209253, 26104078, 8823034, 3882465202)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_28 : checkProfileFor 3301 true 28 11 2 ivs_Up_11_2_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_28) (mask := mask_Up_11_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_153.symm | inr hi => subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_11_2_28_6.symm | inr hi => subst hi; exact hst_Up_11_2_28_17.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_29_6 : statsWU 226 71 36 = (255078, 33203652, 11735586, 5129858562) := by decide +kernel
private def ivs_Up_11_2_29 : List AQInterval := [⟨6,231,2,3772248,4395611,11819482770,11611014100,0⟩,⟨6,236,2,4395612,4770000,0,0,0⟩]
private def mask_Up_11_2_29 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (255078, 33203652, 11735586, 5129858562)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_29 : checkProfileFor 3301 true 29 11 2 ivs_Up_11_2_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_29) (mask := mask_Up_11_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Up_11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_2_29_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_30_6 : statsWU 225 71 36 = (253746, 32902620, 11672760, 5061825330) := by decide +kernel
private def ivs_Up_11_2_30 : List AQInterval := [⟨6,232,2,3903319,4438747,12398479356,12188502086,0⟩,⟨6,236,2,4438748,4770000,0,0,0⟩]
private def mask_Up_11_2_30 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (253746, 32902620, 11672760, 5061825330)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_30 : checkProfileFor 3301 true 30 11 2 ivs_Up_11_2_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_30) (mask := mask_Up_11_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Up_11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_2_30_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_31_6 : statsWU 224 71 36 = (252414, 32602920, 11609934, 4994392830) := by decide +kernel
private def ivs_Up_11_2_31 : List AQInterval := [⟨6,234,2,4034390,4611571,6404479356,6196088498,0⟩,⟨6,238,2,4611572,4770000,0,0,0⟩]
private def mask_Up_11_2_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (252414, 32602920, 11609934, 4994392830)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_31 : checkProfileFor 3301 true 31 11 2 ivs_Up_11_2_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_31) (mask := mask_Up_11_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Up_11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_2_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_32_6 : statsWU 223 71 36 = (251082, 32304552, 11547108, 4927558398) := by decide +kernel
private def ivs_Up_11_2_32 : List AQInterval := [⟨6,235,2,4165461,4723366,0,0,0⟩,⟨6,240,2,4723367,4770000,0,0,0⟩]
private def mask_Up_11_2_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (251082, 32304552, 11547108, 4927558398)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_32 : checkProfileFor 3301 true 32 11 2 ivs_Up_11_2_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_32) (mask := mask_Up_11_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Up_11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_2_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_33_6 : statsWU 222 71 36 = (249750, 32007516, 11484282, 4861319370) := by decide +kernel
private def ivs_Up_11_2_33 : List AQInterval := [⟨6,237,2,4296532,4770000,917475954,709186728,0⟩]
private def mask_Up_11_2_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (249750, 32007516, 11484282, 4861319370)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_33 : checkProfileFor 3301 true 33 11 2 ivs_Up_11_2_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_33) (mask := mask_Up_11_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Up_11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_2_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_11_2_34_6 : statsWU 221 71 36 = (248418, 31711812, 11421456, 4795673082) := by decide +kernel
private def ivs_Up_11_2_34 : List AQInterval := [⟨6,239,2,4427603,4770000,0,0,0⟩]
private def mask_Up_11_2_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_11_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (248418, 31711812, 11421456, 4795673082)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_11_2_34 : checkProfileFor 3301 true 34 11 2 ivs_Up_11_2_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_11_2) (ySt := yStLit) (pSt := pSt_Up_11_2_34) (mask := mask_Up_11_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_153.symm)
    (by intro i hi; unfold mask_Up_11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_11_2_34_6.symm)
    (by decide +kernel)

theorem groupUp_11_2_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 11 2 ivs = true := by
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
  | 9 => exact ⟨ivs_Up_11_2_9, hpr_Up_11_2_9⟩
  | 10 => exact ⟨ivs_Up_11_2_10, hpr_Up_11_2_10⟩
  | 11 => exact ⟨ivs_Up_11_2_11, hpr_Up_11_2_11⟩
  | 12 => exact ⟨ivs_Up_11_2_12, hpr_Up_11_2_12⟩
  | 13 => exact ⟨ivs_Up_11_2_13, hpr_Up_11_2_13⟩
  | 14 => exact ⟨ivs_Up_11_2_14, hpr_Up_11_2_14⟩
  | 15 => exact ⟨ivs_Up_11_2_15, hpr_Up_11_2_15⟩
  | 16 => exact ⟨ivs_Up_11_2_16, hpr_Up_11_2_16⟩
  | 17 => exact ⟨ivs_Up_11_2_17, hpr_Up_11_2_17⟩
  | 18 => exact ⟨ivs_Up_11_2_18, hpr_Up_11_2_18⟩
  | 19 => exact ⟨ivs_Up_11_2_19, hpr_Up_11_2_19⟩
  | 20 => exact ⟨ivs_Up_11_2_20, hpr_Up_11_2_20⟩
  | 21 => exact ⟨ivs_Up_11_2_21, hpr_Up_11_2_21⟩
  | 22 => exact ⟨ivs_Up_11_2_22, hpr_Up_11_2_22⟩
  | 23 => exact ⟨ivs_Up_11_2_23, hpr_Up_11_2_23⟩
  | 24 => exact ⟨ivs_Up_11_2_24, hpr_Up_11_2_24⟩
  | 25 => exact ⟨ivs_Up_11_2_25, hpr_Up_11_2_25⟩
  | 26 => exact ⟨ivs_Up_11_2_26, hpr_Up_11_2_26⟩
  | 27 => exact ⟨ivs_Up_11_2_27, hpr_Up_11_2_27⟩
  | 28 => exact ⟨ivs_Up_11_2_28, hpr_Up_11_2_28⟩
  | 29 => exact ⟨ivs_Up_11_2_29, hpr_Up_11_2_29⟩
  | 30 => exact ⟨ivs_Up_11_2_30, hpr_Up_11_2_30⟩
  | 31 => exact ⟨ivs_Up_11_2_31, hpr_Up_11_2_31⟩
  | 32 => exact ⟨ivs_Up_11_2_32, hpr_Up_11_2_32⟩
  | 33 => exact ⟨ivs_Up_11_2_33, hpr_Up_11_2_33⟩
  | 34 => exact ⟨ivs_Up_11_2_34, hpr_Up_11_2_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
