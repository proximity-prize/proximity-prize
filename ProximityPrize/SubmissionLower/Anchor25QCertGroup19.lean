import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

private def pTbl_Hi_3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB149, yT149)
  | 1 => (yB160, yT160)
  | 3 => (yB178, yT178)
  | 4 => (yB220, yT220)
  | 6 => (yB117, yT117)
  | 10 => (yB164, yT164)
  | 13 => (yB123, yT123)
  | 15 => (yB148, yT148)
  | 17 => (yB142, yT142)
  | 19 => (yB94, yT94)
  | 24 => (yB242, yT242)
  | 44 => (yB102, yT102)
  | 56 => (yB221, yT221)
  | 60 => (yB94, yT94)
  | 63 => (yB173, yT173)
  | 89 => (yB156, yT156)
  | 90 => (yB105, yT105)
  | 92 => (yB125, yT125)
  | 112 => (yB149, yT149)
  | 120 => (yB99, yT99)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Hi_3_1_2_0 : statsWU 228 72 32 = (261129, 34312982, 12111704, 5349376846) := by decide +kernel
private theorem hst_Hi_3_1_2_4 : statsWU 208 60 28 = (171303, 20308178, 6656834, 2878664932) := by decide +kernel
private theorem hst_Hi_3_1_2_24 : statsWU 228 56 25 = (167232, 21346832, 6067243, 3299705968) := by decide +kernel
private def ivs_Hi_3_1_2 : List AQInterval := [⟨24,183,9,262139,356250,12228339193,11764262073,0⟩,⟨24,186,9,356251,406015,12526814442,12052832172,0⟩,⟨24,188,9,406016,456972,0,0,0⟩,⟨24,191,9,456973,509459,0,0,0⟩,⟨24,194,9,509460,556188,0,0,0⟩,⟨24,196,9,556189,581801,0,0,0⟩,⟨24,194,8,581802,636414,7126993872,6725674512,0⟩,⟨24,196,8,636415,678541,7558979184,7151714352,0⟩,⟨24,198,8,678542,716052,7996964500,7583754196,0⟩,⟨24,200,8,716053,747662,8454449829,8035294053,0⟩,⟨4,187,8,747663,801522,0,0,0⟩,⟨4,189,8,801523,846762,532975430,126079808,0⟩,⟨4,191,8,846763,884443,1411958835,998242356,0⟩,⟨0,212,9,884444,905061,16913733318,16207883595,0⟩,⟨0,168,0,905062,4770000,0,0,0⟩]
private def mask_Hi_3_1_2 (i : Nat) : Bool := (i == 0) || ((i == 4) || ((i == 24)))
private def pSt_Hi_3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (261129, 34312982, 12111704, 5349376846)
  | 4 => (171303, 20308178, 6656834, 2878664932)
  | 24 => (167232, 21346832, 6067243, 3299705968)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_2 : checkProfileFor 0 true 2 3 1 ivs_Hi_3_1_2 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_2) (mask := mask_Hi_3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => subst hi; exact hyWU_242.symm)
    (by intro i hi; unfold mask_Hi_3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_2_4.symm | inr hi => subst hi; exact hst_Hi_3_1_2_24.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_3_0 : statsWU 227 72 32 = (259776, 34004498, 12047332, 5279042494) := by decide +kernel
private theorem hst_Hi_3_1_3_3 : statsWU 213 66 32 = (209055, 25602500, 8938061, 3726281020) := by decide +kernel
private theorem hst_Hi_3_1_3_4 : statsWU 207 60 28 = (170346, 20109122, 6618786, 2837261284) := by decide +kernel
private theorem hst_Hi_3_1_3_24 : statsWU 227 56 25 = (166400, 21157136, 6036472, 3256455280) := by decide +kernel
private def ivs_Hi_3_1_3 : List AQInterval := [⟨24,190,9,393210,489159,0,0,0⟩,⟨24,193,9,489160,537734,0,0,0⟩,⟨24,195,9,537735,564881,0,0,0⟩,⟨24,193,8,564882,606820,6911001216,6512654592,0⟩,⟨24,195,8,606821,653117,7342986528,6938694432,0⟩,⟨24,197,8,653118,692992,7776471841,7366234273,0⟩,⟨24,199,8,692993,726693,8221957162,7805774122,0⟩,⟨24,200,8,726694,751308,0,0,0⟩,⟨4,187,8,751309,793656,0,0,0⟩,⟨4,189,8,793657,841044,505975430,99086954,0⟩,⟨4,191,8,841045,878358,1353458835,939757839,0⟩,⟨4,193,8,878359,908211,2262442341,1841952645,0⟩,⟨3,198,8,908212,942057,0,0,0⟩,⟨3,200,8,942058,995061,0,0,0⟩,⟨3,202,8,995062,1042636,256753003,0,0⟩,⟨3,204,8,1042637,1079865,1681733373,1178437020,0⟩,⟨0,168,0,1079866,4770000,0,0,0⟩]
private def mask_Hi_3_1_3 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 24))))
private def pSt_Hi_3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (259776, 34004498, 12047332, 5279042494)
  | 3 => (209055, 25602500, 8938061, 3726281020)
  | 4 => (170346, 20109122, 6618786, 2837261284)
  | 24 => (166400, 21157136, 6036472, 3256455280)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_3 : checkProfileFor 0 true 3 3 1 ivs_Hi_3_1_3 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_3) (mask := mask_Hi_3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_220.symm | inr hi => subst hi; exact hyWU_242.symm)
    (by intro i hi; unfold mask_Hi_3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_3_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_3_4.symm | inr hi => subst hi; exact hst_Hi_3_1_3_24.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_4_0 : statsWU 226 72 32 = (258423, 33697367, 11982960, 5209323757) := by decide +kernel
private theorem hst_Hi_3_1_4_3 : statsWU 212 66 32 = (207900, 25356485, 8887450, 3673879825) := by decide +kernel
private theorem hst_Hi_3_1_4_24 : statsWU 226 56 25 = (165568, 20968272, 6005701, 3213583152) := by decide +kernel
private theorem hst_Hi_3_1_4_56 : statsWU 226 60 27 = (187544, 23928758, 7284578, 3674702626) := by decide +kernel
private def ivs_Hi_3_1_4 : List AQInterval := [⟨56,197,9,524281,587055,12583652115,12045210940,0⟩,⟨56,198,9,587056,629854,0,0,0⟩,⟨24,196,8,629855,667414,7558979184,7151714352,0⟩,⟨24,198,8,667415,704171,7996964500,7583754196,0⟩,⟨24,199,8,704172,720101,8220457162,7804274519,0⟩,⟨24,200,8,720102,741984,0,0,0⟩,⟨56,201,8,741985,777274,4860380833,4414784857,0⟩,⟨56,202,8,777275,802401,5188872484,4739875012,0⟩,⟨56,204,8,802402,846298,5860855797,5405055730,0⟩,⟨56,206,8,846299,882203,6562839138,6100239652,0⟩,⟨56,207,8,882204,897321,6928830825,6462834210,0⟩,⟨56,208,8,897322,915587,0,0,0⟩,⟨3,199,8,915588,959582,0,0,0⟩,⟨3,201,8,959583,1011497,0,0,0⟩,⟨3,203,8,1011498,1055372,784743170,285573632,0⟩,⟨3,205,8,1055373,1089043,2160223615,1652926693,0⟩,⟨0,216,8,1089044,1136683,1005015182,415276049,0⟩,⟨0,218,8,1136684,1186261,2806492155,2207134506,0⟩,⟨0,221,8,1186262,1249547,5645957871,5032237953,0⟩,⟨0,224,8,1249548,1301862,8638423959,8010448962,0⟩,⟨0,168,0,1301863,4770000,0,0,0⟩]
private def mask_Hi_3_1_4 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 24) || ((i == 56))))
private def pSt_Hi_3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (258423, 33697367, 11982960, 5209323757)
  | 3 => (207900, 25356485, 8887450, 3673879825)
  | 24 => (165568, 20968272, 6005701, 3213583152)
  | 56 => (187544, 23928758, 7284578, 3674702626)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_4 : checkProfileFor 0 true 4 3 1 ivs_Hi_3_1_4 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_4) (mask := mask_Hi_3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_178.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_242.symm | inr hi => subst hi; exact hyWU_221.symm)
    (by intro i hi; unfold mask_Hi_3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_4_24.symm | inr hi => subst hi; exact hst_Hi_3_1_4_56.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_5_6 : statsWU 250 79 37 = (345591, 49800235, 17663255, 8511766623) := by decide +kernel
private theorem hst_Hi_3_1_5_10 : statsWU 241 69 33 = (261035, 35825324, 11690203, 5880739892) := by decide +kernel
private theorem hst_Hi_3_1_5_15 : statsWU 241 72 33 = (280160, 38646100, 13048010, 6353734700) := by decide +kernel
private theorem hst_Hi_3_1_5_17 : statsWU 241 73 33 = (286467, 39582630, 13508421, 6511188598) := by decide +kernel
private theorem hst_Hi_3_1_5_63 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) := by decide +kernel
private def ivs_Hi_3_1_5 : List AQInterval := [⟨10,219,10,655352,719181,672973959,0,0⟩,⟨63,222,9,719182,752431,2104290684,1425134844,0⟩,⟨63,224,9,752432,797108,2866267432,2177678872,0⟩,⟨63,226,9,797109,835320,3641744193,2943724501,0⟩,⟨63,228,9,835321,869457,4439720982,3732275319,0⟩,⟨63,230,9,869458,898372,5267697819,4550837301,0⟩,⟨63,231,9,898373,912046,0,0,0⟩,⟨15,225,9,912047,934829,0,0,0⟩,⟨17,226,9,934830,963885,0,0,0⟩,⟨17,228,9,963886,1008380,431590740,0,0⟩,⟨17,230,9,1008381,1045173,1868564031,1099489279,0⟩,⟨17,232,9,1045174,1076604,3352037466,2572023776,0⟩,⟨6,240,9,1076605,1120569,0,0,0⟩,⟨6,242,9,1120570,1165003,0,0,0⟩,⟨6,245,9,1165004,1226202,0,0,0⟩,⟨6,248,9,1226203,1281021,1563649614,630131904,0⟩,⟨6,243,8,1281022,1353437,10874500041,10077637671,0⟩,⟨6,246,8,1353438,1421180,14492458617,13678193355,0⟩,⟨6,249,8,1421181,1480072,18267917541,17436345858,0⟩,⟨6,186,0,1480073,4770000,0,0,0⟩]
private def mask_Hi_3_1_5 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 15) || ((i == 17) || ((i == 63)))))
private def pSt_Hi_3_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (345591, 49800235, 17663255, 8511766623)
  | 10 => (261035, 35825324, 11690203, 5880739892)
  | 15 => (280160, 38646100, 13048010, 6353734700)
  | 17 => (286467, 39582630, 13508421, 6511188598)
  | 63 => (258390, 36508824, 11252868, 6202661454)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_5 : checkProfileFor 0 true 5 3 1 ivs_Hi_3_1_5 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_5) (mask := mask_Hi_3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_117.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_148.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_142.symm | inr hi => subst hi; exact hyWU_173.symm)
    (by intro i hi; unfold mask_Hi_3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_5_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_5_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_5_15.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_5_17.symm | inr hi => subst hi; exact hst_Hi_3_1_5_63.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_6_6 : statsWU 249 79 37 = (343957, 49391735, 17577622, 8409641623) := by decide +kernel
private theorem hst_Hi_3_1_6_10 : statsWU 240 69 33 = (259777, 35522146, 11632590, 5807673994) := by decide +kernel
private theorem hst_Hi_3_1_6_13 : statsWU 224 77 33 = (285345, 37248870, 14068010, 5727165870) := by decide +kernel
private theorem hst_Hi_3_1_6_17 : statsWU 240 73 33 = (285073, 39246676, 13441084, 6430223684) := by decide +kernel
private theorem hst_Hi_3_1_6_89 : statsWU 249 71 33 = (284427, 40311947, 13090714, 6835575305) := by decide +kernel
private def ivs_Hi_3_1_6 : List AQInterval := [⟨10,221,9,786423,850784,7690218999,6981125786,0⟩,⟨10,222,9,850785,867506,8167206831,7453156676,0⟩,⟨10,223,9,867507,882721,8647194690,7928197518,0⟩,⟨89,230,9,882722,890776,19717024590,18927567858,0⟩,⟨89,231,9,890777,902583,20275011849,19480349256,0⟩,⟨89,231,9,902584,916024,0,0,0⟩,⟨89,232,9,916025,941474,0,0,0⟩,⟨89,233,9,941475,963107,0,0,0⟩,⟨17,228,9,963108,1000614,290590740,0,0⟩,⟨17,230,9,1000615,1038004,1648064031,879047638,0⟩,⟨17,232,9,1038005,1069032,3031037466,2251108734,0⟩,⟨6,240,9,1069033,1095305,25926634341,24980605176,0⟩,⟨6,241,9,1095306,1134854,0,0,0⟩,⟨6,243,9,1134855,1179046,0,0,0⟩,⟨6,245,9,1179047,1219015,0,0,0⟩,⟨6,247,9,1219016,1257022,44164941,0,0⟩,⟨6,249,9,1257023,1289516,0,0,0⟩,⟨6,243,8,1289517,1346063,10766500041,9969666255,0⟩,⟨6,246,8,1346064,1415717,14276458617,13462250523,0⟩,⟨6,249,8,1415718,1474937,17903417541,17071942329,0⟩,⟨6,252,8,1474938,1548964,0,0,0⟩,⟨13,228,7,1548965,1641015,14382017746,13789756075,0⟩,⟨6,186,0,1641016,4770000,0,0,0⟩]
private def mask_Hi_3_1_6 (i : Nat) : Bool := (i == 6) || ((i == 10) || ((i == 13) || ((i == 17) || ((i == 89)))))
private def pSt_Hi_3_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (343957, 49391735, 17577622, 8409641623)
  | 10 => (259777, 35522146, 11632590, 5807673994)
  | 13 => (285345, 37248870, 14068010, 5727165870)
  | 17 => (285073, 39246676, 13441084, 6430223684)
  | 89 => (284427, 40311947, 13090714, 6835575305)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_6 : checkProfileFor 0 true 6 3 1 ivs_Hi_3_1_6 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_6) (mask := mask_Hi_3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_117.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_164.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_123.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_142.symm | inr hi => subst hi; exact hyWU_156.symm)
    (by intro i hi; unfold mask_Hi_3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_6_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_6_10.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_6_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_6_17.symm | inr hi => subst hi; exact hst_Hi_3_1_6_89.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_7_6 : statsWU 248 79 37 = (342323, 48984869, 17491989, 8308331989) := by decide +kernel
private theorem hst_Hi_3_1_7_13 : statsWU 223 77 33 = (283815, 36906150, 13990405, 5650396590) := by decide +kernel
private theorem hst_Hi_3_1_7_17 : statsWU 239 73 33 = (283679, 38912116, 13373747, 6349929284) := by decide +kernel
private theorem hst_Hi_3_1_7_89 : statsWU 248 71 33 = (283101, 39981773, 13028307, 6753361979) := by decide +kernel
private theorem hst_Hi_3_1_7_92 : statsWU 248 76 36 = (320087, 45579782, 15759558, 7718532408) := by decide +kernel
private def ivs_Hi_3_1_7 : List AQInterval := [⟨89,235,9,917494,993142,0,0,0⟩,⟨17,229,9,993143,1010926,745077369,0,0⟩,⟨17,230,9,1010927,1028456,1379564031,610618701,0⟩,⟨17,231,9,1028457,1044150,2015550729,1241156177,0⟩,⟨92,238,9,1044151,1053805,13412302944,12536521341,0⟩,⟨92,239,9,1053806,1068930,14153288562,13271601187,0⟩,⟨92,240,9,1068931,1079929,14894274225,14006698943,0⟩,⟨92,240,9,1079930,1086846,0,0,0⟩,⟨6,241,9,1086847,1123270,0,0,0⟩,⟨6,242,9,1123271,1147998,0,0,0⟩,⟨6,244,9,1147999,1190606,0,0,0⟩,⟨6,246,9,1190607,1230260,0,0,0⟩,⟨6,248,9,1230261,1266996,474649614,0,0⟩,⟨92,242,8,1266997,1311016,1991630934,1249084119,0⟩,⟨6,244,8,1311017,1363606,11747486199,10944897501,0⟩,⟨6,247,8,1363607,1430448,15162944883,14343049764,0⟩,⟨6,250,8,1430449,1486522,18650403939,17813331027,0⟩,⟨13,226,7,1486523,1586481,11332539926,10749890816,0⟩,⟨13,230,7,1586482,1680171,16546495753,15944929990,0⟩,⟨13,234,7,1680172,1794434,0,0,0⟩,⟨13,168,0,1794435,4770000,0,0,0⟩]
private def mask_Hi_3_1_7 (i : Nat) : Bool := (i == 6) || ((i == 13) || ((i == 17) || ((i == 89) || ((i == 92)))))
private def pSt_Hi_3_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (342323, 48984869, 17491989, 8308331989)
  | 13 => (283815, 36906150, 13990405, 5650396590)
  | 17 => (283679, 38912116, 13373747, 6349929284)
  | 89 => (283101, 39981773, 13028307, 6753361979)
  | 92 => (320087, 45579782, 15759558, 7718532408)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_7 : checkProfileFor 0 true 7 3 1 ivs_Hi_3_1_7 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_7) (mask := mask_Hi_3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_117.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_123.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_142.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_156.symm | inr hi => subst hi; exact hyWU_125.symm)
    (by intro i hi; unfold mask_Hi_3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_7_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_7_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_7_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_7_89.symm | inr hi => subst hi; exact hst_Hi_3_1_7_92.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_8_19 : statsWU 247 93 43 = (452166, 65931338, 27039958, 11228514484) := by decide +kernel
private theorem hst_Hi_3_1_8_44 : statsWU 288 89 43 = (505626, 83703334, 29187884, 16462442216) := by decide +kernel
private theorem hst_Hi_3_1_8_60 : statsWU 288 93 43 = (544170, 90588410, 32714440, 17849490340) := by decide +kernel
private theorem hst_Hi_3_1_8_90 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := by decide +kernel
private theorem hst_Hi_3_1_8_120 : statsWU 288 90 42 = (514108, 85226043, 29953714, 16769657247) := by decide +kernel
private def ivs_Hi_3_1_8 : List AQInterval := [⟨44,285,11,1048565,1074384,1390665225,0,0⟩,⟨120,283,11,1074385,1078328,6864149280,5135095577,0⟩,⟨44,276,10,1078329,1110657,2843351169,1394011756,0⟩,⟨44,278,10,1110658,1155661,5022807395,3555512863,0⟩,⟨44,280,10,1155662,1192918,7214263761,5729066514,0⟩,⟨44,282,10,1192919,1226629,9414720294,7911684249,0⟩,⟨60,284,10,1226630,1259370,30205914759,28576078502,0⟩,⟨60,286,10,1259371,1301463,0,0,0⟩,⟨90,265,9,1301464,1360984,1527100476,375584508,0⟩,⟨19,254,9,1360985,1419610,3997528806,2816905989,0⟩,⟨19,257,9,1419611,1474050,8767468626,7561691889,0⟩,⟨19,252,8,1474051,1579595,19653404001,18617590110,0⟩,⟨19,256,8,1579596,1668163,27204332043,26137952328,0⟩,⟨19,260,8,1668164,1771325,0,0,0⟩,⟨19,265,8,1771326,1882401,514814250,0,0⟩,⟨19,259,7,1882402,2033608,23012204725,22094889379,0⟩,⟨60,216,0,2033609,4770000,0,0,0⟩]
private def mask_Hi_3_1_8 (i : Nat) : Bool := (i == 19) || ((i == 44) || ((i == 60) || ((i == 90) || ((i == 120)))))
private def pSt_Hi_3_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (452166, 65931338, 27039958, 11228514484)
  | 44 => (505626, 83703334, 29187884, 16462442216)
  | 60 => (544170, 90588410, 32714440, 17849490340)
  | 90 => (441189, 67947383, 24824653, 12373807453)
  | 120 => (514108, 85226043, 29953714, 16769657247)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_8 : checkProfileFor 0 true 8 3 1 ivs_Hi_3_1_8 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_8) (mask := mask_Hi_3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_102.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_105.symm | inr hi => subst hi; exact hyWU_99.symm)
    (by intro i hi; unfold mask_Hi_3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_8_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_8_44.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_8_60.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_8_90.symm | inr hi => subst hi; exact hst_Hi_3_1_8_120.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_9_19 : statsWU 246 93 43 = (449922, 65377070, 26901556, 11091610288) := by decide +kernel
private theorem hst_Hi_3_1_9_44 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) := by decide +kernel
private theorem hst_Hi_3_1_9_60 : statsWU 287 93 43 = (541926, 89942138, 32576038, 17663364004) := by decide +kernel
private theorem hst_Hi_3_1_9_90 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := by decide +kernel
private def ivs_Hi_3_1_9 : List AQInterval := [⟨44,283,10,1179636,1235152,9912698631,8400930571,0⟩,⟨44,285,10,1235153,1262519,11946655464,10417211773,0⟩,⟨60,286,10,1262520,1291986,0,0,0⟩,⟨90,265,9,1291987,1354110,1086100476,0,0⟩,⟨19,254,9,1354111,1410944,2157028806,976893108,0⟩,⟨19,257,9,1410945,1465984,6499468626,5294292153,0⟩,⟨60,289,9,1465985,1532142,6449459766,5042278974,0⟩,⟨19,254,8,1532143,1619401,21949867870,20899102165,0⟩,⟨19,258,8,1619402,1718357,0,0,0⟩,⟨19,263,8,1718358,1831750,0,0,0⟩,⟨19,257,7,1831751,1979266,17654236406,16750916501,0⟩,⟨19,263,7,1979267,2141343,0,0,0⟩,⟨19,269,7,2141344,2289656,2843157699,1912511093,0⟩,⟨60,216,0,2289657,4770000,0,0,0⟩]
private def mask_Hi_3_1_9 (i : Nat) : Bool := (i == 19) || ((i == 44) || ((i == 60) || ((i == 90))))
private def pSt_Hi_3_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 19 => (449922, 65377070, 26901556, 11091610288)
  | 44 => (503558, 83107750, 29065586, 16290914024)
  | 60 => (541926, 89942138, 32576038, 17663364004)
  | 90 => (439215, 67422299, 24710658, 12234135109)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_9 : checkProfileFor 0 true 9 3 1 ivs_Hi_3_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_9) (mask := mask_Hi_3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_102.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_94.symm | inr hi => subst hi; exact hyWU_105.symm)
    (by intro i hi; unfold mask_Hi_3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_9_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_9_44.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_9_60.symm | inr hi => subst hi; exact hst_Hi_3_1_9_90.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_10_1 : statsWU 190 70 32 = (200772, 22446996, 9026160, 2938519584) := by decide +kernel
private theorem hst_Hi_3_1_10_6 : statsWU 245 79 37 = (337421, 47774075, 17235090, 8009262603) := by decide +kernel
private theorem hst_Hi_3_1_10_13 : statsWU 220 77 33 = (279225, 35887170, 13757590, 5424179970) := by decide +kernel
private def ivs_Hi_3_1_10 : List AQInterval := [⟨6,245,8,1310707,1358765,11940972390,11132850306,0⟩,⟨6,247,8,1358766,1406455,13889444883,13069886817,0⟩,⟨6,249,8,1406456,1445810,15815417541,14984494953,0⟩,⟨6,250,8,1445811,1474860,0,0,0⟩,⟨6,252,8,1474861,1519162,0,0,0⟩,⟨13,227,7,1519163,1591030,11058028814,10471040891,0⟩,⟨13,230,7,1591031,1661548,14350495753,13749511198,0⟩,⟨13,233,7,1661549,1749273,0,0,0⟩,⟨1,204,6,1749274,1841955,213574950,0,0⟩,⟨13,229,6,1841956,1969110,15859753265,15360601592,0⟩,⟨13,233,6,1969111,2079231,21378215319,20862538521,0⟩,⟨13,237,6,2079232,2220992,2974734214,2471429524,0⟩,⟨1,208,5,2220993,2421805,0,0,0⟩,⟨6,186,0,2421806,4770000,0,0,0⟩]
private def mask_Hi_3_1_10 (i : Nat) : Bool := (i == 1) || ((i == 6) || ((i == 13)))
private def pSt_Hi_3_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (200772, 22446996, 9026160, 2938519584)
  | 6 => (337421, 47774075, 17235090, 8009262603)
  | 13 => (279225, 35887170, 13757590, 5424179970)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_10 : checkProfileFor 0 true 10 3 1 ivs_Hi_3_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_10) (mask := mask_Hi_3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_117.symm | inr hi => subst hi; exact hyWU_123.symm)
    (by intro i hi; unfold mask_Hi_3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_10_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_10_6.symm | inr hi => subst hi; exact hst_Hi_3_1_10_13.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_11_0 : statsWU 219 72 32 = (248952, 31585334, 11532356, 4738302514) := by decide +kernel
private theorem hst_Hi_3_1_11_1 : statsWU 189 70 32 = (199485, 22202466, 8966507, 2892058884) := by decide +kernel
private theorem hst_Hi_3_1_11_112 : statsWU 209 72 32 = (235422, 28683149, 10888636, 4115672209) := by decide +kernel
private def ivs_Hi_3_1_11 : List AQInterval := [⟨112,218,7,1441778,1505551,0,0,0⟩,⟨0,226,7,1505552,1546810,895675597,369650200,0⟩,⟨0,228,7,1546811,1595001,2616155594,2081733647,0⟩,⟨1,199,6,1595002,1656721,13197567072,12823701453,0⟩,⟨1,201,6,1656722,1740146,0,0,0⟩,⟨1,204,6,1740147,1832253,0,0,0⟩,⟨112,222,6,1832254,1961043,613931087,189409856,0⟩,⟨1,200,5,1961044,2091810,22224725821,21911494409,0⟩,⟨1,204,5,2091811,2262298,9968232405,9660858728,0⟩,⟨1,209,5,2262299,2449471,0,0,0⟩,⟨1,200,4,2449472,2719548,27356388558,27106405598,0⟩,⟨0,168,0,2719549,4770000,0,0,0⟩]
private def mask_Hi_3_1_11 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 112)))
private def pSt_Hi_3_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (248952, 31585334, 11532356, 4738302514)
  | 1 => (199485, 22202466, 8966507, 2892058884)
  | 112 => (235422, 28683149, 10888636, 4115672209)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_11 : checkProfileFor 0 true 11 3 1 ivs_Hi_3_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_11) (mask := mask_Hi_3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_160.symm | inr hi => subst hi; exact hyWU_149.symm)
    (by intro i hi; unfold mask_Hi_3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Hi_3_1_11_1.symm | inr hi => subst hi; exact hst_Hi_3_1_11_112.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_12_0 : statsWU 218 72 32 = (247599, 31289027, 11467984, 4673411281) := by decide +kernel
private theorem hst_Hi_3_1_12_1 : statsWU 188 70 32 = (198198, 21959223, 8906854, 2846085957) := by decide +kernel
private def ivs_Hi_3_1_12 : List AQInterval := [⟨1,199,6,1572849,1644133,12306567072,11932937271,0⟩,⟨1,201,6,1644134,1729304,0,0,0⟩,⟨1,204,6,1729305,1821657,0,0,0⟩,⟨1,207,6,1821658,1901005,0,0,0⟩,⟨1,198,5,1901006,2020628,19407739024,19100494769,0⟩,⟨1,202,5,2020629,2192493,7145245676,6843887740,0⟩,⟨1,207,5,2192494,2375890,0,0,0⟩,⟨1,212,5,2375891,2535607,0,0,0⟩,⟨1,202,4,2535608,2829731,14858399202,14615949714,0⟩,⟨0,168,0,2829732,4770000,0,0,0⟩]
private def mask_Hi_3_1_12 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (247599, 31289027, 11467984, 4673411281)
  | 1 => (198198, 21959223, 8906854, 2846085957)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_12 : checkProfileFor 0 true 12 3 1 ivs_Hi_3_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_12) (mask := mask_Hi_3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_12_0.symm | inr hi => subst hi; exact hst_Hi_3_1_12_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_13_0 : statsWU 217 72 32 = (246246, 30994073, 11403612, 4609111309) := by decide +kernel
private theorem hst_Hi_3_1_13_1 : statsWU 187 70 32 = (196911, 21717267, 8847201, 2800598229) := by decide +kernel
private def ivs_Hi_3_1_13 : List AQInterval := [⟨1,206,6,1703920,1863862,0,0,0⟩,⟨1,197,5,1863863,1976532,17802745676,17498567055,0⟩,⟨1,201,5,1976533,2151800,5588252360,5289960058,0⟩,⟨1,206,5,2151801,2334822,0,0,0⟩,⟨1,211,5,2334823,2501126,0,0,0⟩,⟨1,201,4,2501127,2734791,28058383276,27806117566,0⟩,⟨1,206,4,2734792,3020310,5205899202,4966004409,0⟩,⟨0,168,0,3020311,4770000,0,0,0⟩]
private def mask_Hi_3_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (246246, 30994073, 11403612, 4609111309)
  | 1 => (196911, 21717267, 8847201, 2800598229)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_13 : checkProfileFor 0 true 13 3 1 ivs_Hi_3_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_13) (mask := mask_Hi_3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_13_0.symm | inr hi => subst hi; exact hst_Hi_3_1_13_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_14_1 : statsWU 186 70 32 = (195624, 21476598, 8787548, 2755593126) := by decide +kernel
private def ivs_Hi_3_1_14 : List AQInterval := [⟨1,209,6,1834991,1916156,0,0,0⟩,⟨1,199,5,1916157,2039768,19250232405,18940402092,0⟩,⟨1,202,5,2039769,2180495,6219745676,5918632689,0⟩,⟨1,207,5,2180496,2362066,0,0,0⟩,⟨1,212,5,2362067,2523670,0,0,0⟩,⟨1,202,4,2523671,2819422,14364899202,14122580327,0⟩,⟨1,208,4,2819423,3089034,7749888558,7505094785,0⟩,⟨1,146,0,3089035,4770000,0,0,0⟩]
private def mask_Hi_3_1_14 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (195624, 21476598, 8787548, 2755593126)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_14 : checkProfileFor 0 true 14 3 1 ivs_Hi_3_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_14) (mask := mask_Hi_3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_14_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_15_0 : statsWU 215 72 32 = (243540, 30408224, 11274868, 4482274324) := by decide +kernel
private theorem hst_Hi_3_1_15_1 : statsWU 185 70 32 = (194337, 21237216, 8727895, 2711068074) := by decide +kernel
private def ivs_Hi_3_1_15 : List AQInterval := [⟨1,200,5,1966062,2064054,19431725821,19119233623,0⟩,⟨1,203,5,2064055,2207631,6677239024,6373364108,0⟩,⟨1,207,5,2207632,2354504,0,0,0⟩,⟨1,212,5,2354505,2515187,0,0,0⟩,⟨1,201,4,2515188,2772078,12752404562,12512640382,0⟩,⟨1,207,4,2772079,3048577,6060893867,5818654789,0⟩,⟨1,214,4,3048578,3341976,0,0,0⟩,⟨0,168,0,3341977,4770000,0,0,0⟩]
private def mask_Hi_3_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (243540, 30408224, 11274868, 4482274324)
  | 1 => (194337, 21237216, 8727895, 2711068074)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_15 : checkProfileFor 0 true 15 3 1 ivs_Hi_3_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_15) (mask := mask_Hi_3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_15_0.symm | inr hi => subst hi; exact hst_Hi_3_1_15_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_16_0 : statsWU 214 72 32 = (242187, 30117329, 11210496, 4419731899) := by decide +kernel
private theorem hst_Hi_3_1_16_1 : statsWU 184 70 32 = (193050, 20999121, 8668242, 2667020499) := by decide +kernel
private def ivs_Hi_3_1_16 : List AQInterval := [⟨1,204,5,2097133,2232544,6938232405,6631660668,0⟩,⟨1,208,5,2232545,2379424,0,0,0⟩,⟨1,212,5,2379425,2504681,0,0,0⟩,⟨1,201,4,2504682,2719192,26625883276,26373996701,0⟩,⟨1,206,4,2719193,3006289,4410899202,4171214819,0⟩,⟨1,213,4,3006290,3298509,0,0,0⟩,⟨1,200,3,3298510,3759157,26828547393,26641761672,0⟩,⟨0,169,0,3759158,4770000,0,0,0⟩]
private def mask_Hi_3_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (242187, 30117329, 11210496, 4419731899)
  | 1 => (193050, 20999121, 8668242, 2667020499)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_16 : checkProfileFor 0 true 16 3 1 ivs_Hi_3_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_16) (mask := mask_Hi_3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_16_0.symm | inr hi => subst hi; exact hst_Hi_3_1_16_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_17_0 : statsWU 213 72 32 = (240834, 29827787, 11146124, 4357769911) := by decide +kernel
private theorem hst_Hi_3_1_17_1 : statsWU 183 70 32 = (191763, 20762313, 8608589, 2623447827) := by decide +kernel
private def ivs_Hi_3_1_17 : List AQInterval := [⟨1,208,5,2228204,2369256,0,0,0⟩,⟨1,212,5,2369257,2492788,0,0,0⟩,⟨1,201,4,2492789,2713784,26046883276,25795149943,0⟩,⟨1,206,4,2713785,3001544,4068899202,3829305335,0⟩,⟨1,213,4,3001545,3291960,0,0,0⟩,⟨1,200,3,3291961,3740216,26632047393,26445313679,0⟩,⟨0,168,0,3740217,4770000,0,0,0⟩]
private def mask_Hi_3_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (240834, 29827787, 11146124, 4357769911)
  | 1 => (191763, 20762313, 8608589, 2623447827)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_17 : checkProfileFor 0 true 17 3 1 ivs_Hi_3_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_17) (mask := mask_Hi_3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_17_0.symm | inr hi => subst hi; exact hst_Hi_3_1_17_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_18_0 : statsWU 212 72 32 = (239481, 29539598, 11081752, 4296385654) := by decide +kernel
private theorem hst_Hi_3_1_18_1 : statsWU 182 70 32 = (190476, 20526792, 8548936, 2580347484) := by decide +kernel
private def ivs_Hi_3_1_18 : List AQInterval := [⟨1,214,5,2359275,2534147,0,0,0⟩,⟨1,202,4,2534148,2797653,12908399202,12666465814,0⟩,⟨1,208,4,2797654,3071294,6117888558,5873526721,0⟩,⟨1,214,4,3071295,3323559,0,0,0⟩,⟨1,200,3,3323560,3733011,26407047393,26220373229,0⟩,⟨1,208,3,3733012,4218634,14461039429,14274365265,0⟩,⟨0,169,0,4218635,4770000,0,0,0⟩]
private def mask_Hi_3_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (239481, 29539598, 11081752, 4296385654)
  | 1 => (190476, 20526792, 8548936, 2580347484)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_18 : checkProfileFor 0 true 18 3 1 ivs_Hi_3_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_18) (mask := mask_Hi_3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_18_0.symm | inr hi => subst hi; exact hst_Hi_3_1_18_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_19_0 : statsWU 211 72 32 = (238128, 29252762, 11017380, 4235576422) := by decide +kernel
private theorem hst_Hi_3_1_19_1 : statsWU 181 70 32 = (189189, 20292558, 8489283, 2537716896) := by decide +kernel
private def ivs_Hi_3_1_19 : List AQInterval := [⟨1,201,4,2490346,2701312,24720883276,24469500891,0⟩,⟨1,205,4,2701313,2951136,2072404562,1835467022,0⟩,⟨1,211,4,2951137,3200501,0,0,0⟩,⟨1,217,4,3200502,3421362,0,0,0⟩,⟨1,202,3,3421363,3882743,17204551404,17021905202,0⟩,⟨1,210,3,3882744,4360443,5200043401,5017397199,0⟩,⟨0,169,0,4360444,4770000,0,0,0⟩]
private def mask_Hi_3_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (238128, 29252762, 11017380, 4235576422)
  | 1 => (189189, 20292558, 8489283, 2537716896)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_19 : checkProfileFor 0 true 19 3 1 ivs_Hi_3_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_19) (mask := mask_Hi_3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_19_0.symm | inr hi => subst hi; exact hst_Hi_3_1_19_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_20_0 : statsWU 210 72 32 = (236775, 28967279, 10953008, 4175339509) := by decide +kernel
private theorem hst_Hi_3_1_20_1 : statsWU 180 70 32 = (187902, 20059611, 8429630, 2495553489) := by decide +kernel
private def ivs_Hi_3_1_20 : List AQInterval := [⟨1,204,4,2621417,2865881,14030388558,13783932546,0⟩,⟨1,209,4,2865882,3096735,6107383276,5860927264,0⟩,⟨1,215,4,3096736,3345266,0,0,0⟩,⟨1,201,3,3345267,3769934,27271043401,27082555741,0⟩,⟨1,208,3,3769935,4269045,1957051404,1778440707,0⟩,⟨0,167,0,4269046,4770000,0,0,0⟩]
private def mask_Hi_3_1_20 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (236775, 28967279, 10953008, 4175339509)
  | 1 => (187902, 20059611, 8429630, 2495553489)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_20 : checkProfileFor 0 true 20 3 1 ivs_Hi_3_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_20) (mask := mask_Hi_3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_20_0.symm | inr hi => subst hi; exact hst_Hi_3_1_20_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_21_0 : statsWU 209 72 32 = (235422, 28683149, 10888636, 4115672209) := by decide +kernel
private theorem hst_Hi_3_1_21_1 : statsWU 179 70 32 = (186615, 19827951, 8369977, 2453854689) := by decide +kernel
private def ivs_Hi_3_1_21 : List AQInterval := [⟨1,206,4,2752488,2979870,2252399202,2013286102,0⟩,⟨1,212,4,2979871,3223752,0,0,0⟩,⟨1,199,3,3223753,3603159,35554039429,35361782651,0⟩,⟨1,205,3,3603160,4071794,9257551404,9077008508,0⟩,⟨1,214,3,4071795,4570649,0,0,0⟩,⟨0,168,0,4570650,4770000,0,0,0⟩]
private def mask_Hi_3_1_21 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (235422, 28683149, 10888636, 4115672209)
  | 1 => (186615, 19827951, 8369977, 2453854689)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_21 : checkProfileFor 0 true 21 3 1 ivs_Hi_3_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_21) (mask := mask_Hi_3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_21_0.symm | inr hi => subst hi; exact hst_Hi_3_1_21_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_22_0 : statsWU 208 72 32 = (234069, 28400372, 10824264, 4056571816) := by decide +kernel
private theorem hst_Hi_3_1_22_1 : statsWU 178 70 32 = (185328, 19597578, 8310324, 2412617922) := by decide +kernel
private def ivs_Hi_3_1_22 : List AQInterval := [⟨1,210,4,2883559,3138511,0,0,0⟩,⟨1,216,4,3138512,3360817,0,0,0⟩,⟨1,201,3,3360818,3760728,26509043401,26320757417,0⟩,⟨1,208,3,3760729,4201607,13229539429,13043191202,0⟩,⟨1,216,3,4201608,4658523,0,0,0⟩,⟨0,167,0,4658524,4770000,0,0,0⟩]
private def mask_Hi_3_1_22 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_Hi_3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (234069, 28400372, 10824264, 4056571816)
  | 1 => (185328, 19597578, 8310324, 2412617922)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_22 : checkProfileFor 0 true 22 3 1 ivs_Hi_3_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_22) (mask := mask_Hi_3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_149.symm | inr hi => subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Hi_3_1_22_0.symm | inr hi => subst hi; exact hst_Hi_3_1_22_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_23_1 : statsWU 177 70 32 = (184041, 19368492, 8250671, 2371840614) := by decide +kernel
private def ivs_Hi_3_1_23 : List AQInterval := [⟨1,213,4,3014630,3242679,0,0,0⟩,⟨1,199,3,3242680,3658344,23470051404,23285746933,0⟩,⟨1,206,3,3658345,4109899,10093047393,9910691001,0⟩,⟨1,214,3,4109900,4558565,0,0,0⟩,⟨1,195,2,4558566,4770000,35332199595,35203587475,0⟩]
private def mask_Hi_3_1_23 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184041, 19368492, 8250671, 2371840614)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_23 : checkProfileFor 0 true 23 3 1 ivs_Hi_3_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_23) (mask := mask_Hi_3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_23_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_24_1 : statsWU 176 70 32 = (182754, 19140693, 8191018, 2331520191) := by decide +kernel
private def ivs_Hi_3_1_24 : List AQInterval := [⟨1,216,4,3145701,3335134,0,0,0⟩,⟨1,200,3,3335135,3703249,24334047393,24147921883,0⟩,⟨1,207,3,3703250,4150853,11065043401,10880844929,0⟩,⟨1,215,3,4150854,4600241,0,0,0⟩,⟨1,196,2,4600242,4770000,36827696927,36697629802,0⟩]
private def mask_Hi_3_1_24 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (182754, 19140693, 8191018, 2331520191)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_24 : checkProfileFor 0 true 24 3 1 ivs_Hi_3_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_24) (mask := mask_Hi_3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_24_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_25_1 : statsWU 175 70 32 = (181467, 18914181, 8131365, 2291654079) := by decide +kernel
private def ivs_Hi_3_1_25 : List AQInterval := [⟨1,199,3,3276772,3646405,22628551404,22444469650,0⟩,⟨1,206,3,3646406,4100525,9331047393,9148892677,0⟩,⟨1,214,3,4100526,4545422,0,0,0⟩,⟨1,195,2,4545423,4770000,35038199595,34909665287,0⟩]
private def mask_Hi_3_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (181467, 18914181, 8131365, 2291654079)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_25 : checkProfileFor 0 true 25 3 1 ivs_Hi_3_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_25) (mask := mask_Hi_3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_25_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_26_1 : statsWU 174 70 32 = (180180, 18688956, 8071712, 2252239704) := by decide +kernel
private def ivs_Hi_3_1_26 : List AQInterval := [⟨1,202,3,3407843,3847849,14906551404,14724513406,0⟩,⟨1,209,3,3847850,4287808,1609047393,1428936433,0⟩,⟨1,217,3,4287809,4677523,0,0,0⟩,⟨1,196,2,4677524,4770000,27632702275,27507191916,0⟩]
private def mask_Hi_3_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (180180, 18688956, 8071712, 2252239704)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_26 : checkProfileFor 0 true 26 3 1 ivs_Hi_3_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_26) (mask := mask_Hi_3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_26_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_27_1 : statsWU 173 70 32 = (178893, 18465018, 8012059, 2213274492) := by decide +kernel
private def ivs_Hi_3_1_27 : List AQInterval := [⟨1,204,3,3538914,3939493,16756043401,16570338711,0⟩,⟨1,211,3,3939494,4369826,3652039429,3468226047,0⟩,⟨1,219,3,4369827,4754498,0,0,0⟩,⟨1,197,2,4754499,4770000,29066699595,28939745744,0⟩]
private def mask_Hi_3_1_27 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178893, 18465018, 8012059, 2213274492)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_27 : checkProfileFor 0 true 27 3 1 ivs_Hi_3_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_27) (mask := mask_Hi_3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_27_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_28_1 : statsWU 172 70 32 = (177606, 18242367, 7952406, 2174755869) := by decide +kernel
private def ivs_Hi_3_1_28 : List AQInterval := [⟨1,206,3,3669985,4085570,7876047393,7694277767,0⟩,⟨1,214,3,4085571,4522815,0,0,0⟩,⟨1,194,2,4522816,4770000,32882702275,32755802416,0⟩]
private def mask_Hi_3_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177606, 18242367, 7952406, 2174755869)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_28 : checkProfileFor 0 true 28 3 1 ivs_Hi_3_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_28) (mask := mask_Hi_3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_28_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_29_1 : statsWU 171 70 32 = (176319, 18021003, 7892753, 2136681261) := by decide +kernel
private def ivs_Hi_3_1_29 : List AQInterval := [⟨1,208,3,3801056,4220019,0,0,0⟩,⟨1,216,3,4220020,4605951,0,0,0⟩,⟨1,195,2,4605952,4770000,34168199595,34039895547,0⟩]
private def mask_Hi_3_1_29 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176319, 18021003, 7892753, 2136681261)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_29 : checkProfileFor 0 true 29 3 1 ivs_Hi_3_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_29) (mask := mask_Hi_3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_29_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_30_1 : statsWU 170 70 32 = (175032, 17800926, 7833100, 2099048094) := by decide +kernel
private def ivs_Hi_3_1_30 : List AQInterval := [⟨1,210,3,3932127,4313513,686543401,505091772,0⟩,⟨1,218,3,4313514,4683694,0,0,0⟩,⟨1,196,2,4683695,4770000,26861702275,26736395974,0⟩]
private def mask_Hi_3_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (175032, 17800926, 7833100, 2099048094)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_30 : checkProfileFor 0 true 30 3 1 ivs_Hi_3_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_30) (mask := mask_Hi_3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_30_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_31_1 : statsWU 169 70 32 = (173745, 17582136, 7773447, 2061853794) := by decide +kernel
private def ivs_Hi_3_1_31 : List AQInterval := [⟨1,213,3,4063198,4449481,0,0,0⟩,⟨1,193,2,4449482,4770000,39013199595,38883613237,0⟩]
private def mask_Hi_3_1_31 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (173745, 17582136, 7773447, 2061853794)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_31 : checkProfileFor 0 true 31 3 1 ivs_Hi_3_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_31) (mask := mask_Hi_3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_31_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_32_1 : statsWU 168 70 32 = (172458, 17364633, 7713794, 2025095787) := by decide +kernel
private def ivs_Hi_3_1_32 : List AQInterval := [⟨1,215,3,4194269,4528693,0,0,0⟩,⟨1,194,2,4528694,4770000,31796702275,31670089844,0⟩]
private def mask_Hi_3_1_32 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (172458, 17364633, 7713794, 2025095787)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_32 : checkProfileFor 0 true 32 3 1 ivs_Hi_3_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_32) (mask := mask_Hi_3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_32_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_33_1 : statsWU 167 70 32 = (171171, 17148417, 7654141, 1988771499) := by decide +kernel
private def ivs_Hi_3_1_33 : List AQInterval := [⟨1,218,3,4325340,4642052,0,0,0⟩,⟨1,195,2,4642053,4770000,32842199595,32714246495,0⟩]
private def mask_Hi_3_1_33 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (171171, 17148417, 7654141, 1988771499)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_33 : checkProfileFor 0 true 33 3 1 ivs_Hi_3_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_33) (mask := mask_Hi_3_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_33_1.symm)
    (by decide +kernel)

private theorem hst_Hi_3_1_34_1 : statsWU 166 70 32 = (169884, 16933488, 7594488, 1952878356) := by decide +kernel
private def ivs_Hi_3_1_34 : List AQInterval := [⟨1,193,2,4456411,4770000,37769699595,37640442350,0⟩]
private def mask_Hi_3_1_34 (i : Nat) : Bool := (i == 1)
private def pSt_Hi_3_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (169884, 16933488, 7594488, 1952878356)
  | _ => (0, 0, 0, 0)
private theorem hpr_Hi_3_1_34 : checkProfileFor 0 true 34 3 1 ivs_Hi_3_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Hi_3_1) (ySt := yStLit) (pSt := pSt_Hi_3_1_34) (mask := mask_Hi_3_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Hi_3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_160.symm)
    (by intro i hi; unfold mask_Hi_3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Hi_3_1_34_1.symm)
    (by decide +kernel)

theorem groupHi_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 0 true d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_Hi_3_1_2, hpr_Hi_3_1_2⟩
  | 3 => exact ⟨ivs_Hi_3_1_3, hpr_Hi_3_1_3⟩
  | 4 => exact ⟨ivs_Hi_3_1_4, hpr_Hi_3_1_4⟩
  | 5 => exact ⟨ivs_Hi_3_1_5, hpr_Hi_3_1_5⟩
  | 6 => exact ⟨ivs_Hi_3_1_6, hpr_Hi_3_1_6⟩
  | 7 => exact ⟨ivs_Hi_3_1_7, hpr_Hi_3_1_7⟩
  | 8 => exact ⟨ivs_Hi_3_1_8, hpr_Hi_3_1_8⟩
  | 9 => exact ⟨ivs_Hi_3_1_9, hpr_Hi_3_1_9⟩
  | 10 => exact ⟨ivs_Hi_3_1_10, hpr_Hi_3_1_10⟩
  | 11 => exact ⟨ivs_Hi_3_1_11, hpr_Hi_3_1_11⟩
  | 12 => exact ⟨ivs_Hi_3_1_12, hpr_Hi_3_1_12⟩
  | 13 => exact ⟨ivs_Hi_3_1_13, hpr_Hi_3_1_13⟩
  | 14 => exact ⟨ivs_Hi_3_1_14, hpr_Hi_3_1_14⟩
  | 15 => exact ⟨ivs_Hi_3_1_15, hpr_Hi_3_1_15⟩
  | 16 => exact ⟨ivs_Hi_3_1_16, hpr_Hi_3_1_16⟩
  | 17 => exact ⟨ivs_Hi_3_1_17, hpr_Hi_3_1_17⟩
  | 18 => exact ⟨ivs_Hi_3_1_18, hpr_Hi_3_1_18⟩
  | 19 => exact ⟨ivs_Hi_3_1_19, hpr_Hi_3_1_19⟩
  | 20 => exact ⟨ivs_Hi_3_1_20, hpr_Hi_3_1_20⟩
  | 21 => exact ⟨ivs_Hi_3_1_21, hpr_Hi_3_1_21⟩
  | 22 => exact ⟨ivs_Hi_3_1_22, hpr_Hi_3_1_22⟩
  | 23 => exact ⟨ivs_Hi_3_1_23, hpr_Hi_3_1_23⟩
  | 24 => exact ⟨ivs_Hi_3_1_24, hpr_Hi_3_1_24⟩
  | 25 => exact ⟨ivs_Hi_3_1_25, hpr_Hi_3_1_25⟩
  | 26 => exact ⟨ivs_Hi_3_1_26, hpr_Hi_3_1_26⟩
  | 27 => exact ⟨ivs_Hi_3_1_27, hpr_Hi_3_1_27⟩
  | 28 => exact ⟨ivs_Hi_3_1_28, hpr_Hi_3_1_28⟩
  | 29 => exact ⟨ivs_Hi_3_1_29, hpr_Hi_3_1_29⟩
  | 30 => exact ⟨ivs_Hi_3_1_30, hpr_Hi_3_1_30⟩
  | 31 => exact ⟨ivs_Hi_3_1_31, hpr_Hi_3_1_31⟩
  | 32 => exact ⟨ivs_Hi_3_1_32, hpr_Hi_3_1_32⟩
  | 33 => exact ⟨ivs_Hi_3_1_33, hpr_Hi_3_1_33⟩
  | 34 => exact ⟨ivs_Hi_3_1_34, hpr_Hi_3_1_34⟩
  | _ + 35 => omega

private def pTbl_Up_10_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB184, yT184)
  | 3 => (yB222, yT222)
  | 4 => (yB255, yT255)
  | 6 => (yB144, yT144)
  | 8 => (yB279, yT279)
  | 15 => (yB183, yT183)
  | 16 => (yB195, yT195)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_Up_10_1_9_0 : statsWU 221 65 32 = (212619, 26844598, 8968333, 4045381846) := by decide +kernel
private theorem hst_Up_10_1_9_3 : statsWU 207 59 32 = (166005, 19558055, 6357790, 2757840755) := by decide +kernel
private theorem hst_Up_10_1_9_4 : statsWU 201 53 28 = (132678, 15044526, 4570650, 2054785824) := by decide +kernel
private def ivs_Up_10_1_9 : List AQInterval := [⟨0,194,3,1154429,1617519,12425398465,12183300322,0⟩,⟨0,196,3,1617520,1805509,0,0,0⟩,⟨4,174,2,1805510,2250148,12100243845,11995347711,0⟩,⟨4,179,2,2250149,2682743,5579741766,5475746028,0⟩,⟨3,188,2,2682744,3090657,12022185770,11894254505,0⟩,⟨3,193,2,3090658,3563277,0,0,0⟩,⟨0,169,0,3563278,4770000,0,0,0⟩]
private def mask_Up_10_1_9 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (212619, 26844598, 8968333, 4045381846)
  | 3 => (166005, 19558055, 6357790, 2757840755)
  | 4 => (132678, 15044526, 4570650, 2054785824)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_9 : checkProfileFor 3301 true 9 10 1 ivs_Up_10_1_9 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_9) (mask := mask_Up_10_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_9_3.symm | inr hi => subst hi; exact hst_Up_10_1_9_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_10_0 : statsWU 220 65 32 = (211497, 26596636, 8919900, 3990582244) := by decide +kernel
private theorem hst_Up_10_1_10_3 : statsWU 206 59 32 = (165075, 19365545, 6321365, 2717991185) := by decide +kernel
private theorem hst_Up_10_1_10_4 : statsWU 200 53 28 = (131922, 14892570, 4544064, 2024242668) := by decide +kernel
private theorem hst_Up_10_1_10_8 : statsWU 185 48 24 = (101250, 10548125, 3158800, 1325573125) := by decide +kernel
private def ivs_Up_10_1_10 : List AQInterval := [⟨0,196,3,1285500,1752397,5394902641,5156323109,0⟩,⟨8,163,2,1752398,2146416,5980295862,5897670237,0⟩,⟨4,178,2,2146417,2553115,9274239693,9168443163,0⟩,⟨4,182,2,2553116,2932041,0,0,0⟩,⟨3,191,2,2932042,3392773,3157188230,3032579855,0⟩,⟨0,206,2,3392774,3897585,19969114442,19810762655,0⟩,⟨0,169,0,3897586,4770000,0,0,0⟩]
private def mask_Up_10_1_10 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (211497, 26596636, 8919900, 3990582244)
  | 3 => (165075, 19365545, 6321365, 2717991185)
  | 4 => (131922, 14892570, 4544064, 2024242668)
  | 8 => (101250, 10548125, 3158800, 1325573125)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_10 : checkProfileFor 3301 true 10 10 1 ivs_Up_10_1_10 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_10) (mask := mask_Up_10_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_255.symm | inr hi => subst hi; exact hyWU_279.symm)
    (by intro i hi; unfold mask_Up_10_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_10_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_10_4.symm | inr hi => subst hi; exact hst_Up_10_1_10_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_11_0 : statsWU 219 65 32 = (210375, 26349796, 8871467, 3936277444) := by decide +kernel
private theorem hst_Up_10_1_11_3 : statsWU 205 59 32 = (164145, 19173965, 6284940, 2678525705) := by decide +kernel
private theorem hst_Up_10_1_11_4 : statsWU 199 53 28 = (131166, 14741370, 4517478, 1994002668) := by decide +kernel
private theorem hst_Up_10_1_11_8 : statsWU 184 48 24 = (100625, 10432500, 3138900, 1304182500) := by decide +kernel
private def ivs_Up_10_1_11 : List AQInterval := [⟨0,198,3,1416571,1788644,5771394310,5529407724,0⟩,⟨8,163,2,1788645,2138642,5980295862,5897670237,0⟩,⟨4,178,2,2138643,2544935,9274239693,9168443163,0⟩,⟨4,182,2,2544936,2923769,0,0,0⟩,⟨3,191,2,2923770,3383348,3157188230,3032579855,0⟩,⟨0,206,2,3383349,3875105,19969114442,19810762655,0⟩,⟨0,168,0,3875106,4770000,0,0,0⟩]
private def mask_Up_10_1_11 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (210375, 26349796, 8871467, 3936277444)
  | 3 => (164145, 19173965, 6284940, 2678525705)
  | 4 => (131166, 14741370, 4517478, 1994002668)
  | 8 => (100625, 10432500, 3138900, 1304182500)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_11 : checkProfileFor 3301 true 11 10 1 ivs_Up_10_1_11 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_11) (mask := mask_Up_10_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_255.symm | inr hi => subst hi; exact hyWU_279.symm)
    (by intro i hi; unfold mask_Up_10_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_11_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_11_4.symm | inr hi => subst hi; exact hst_Up_10_1_11_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_12_0 : statsWU 218 65 32 = (209253, 26104078, 8823034, 3882465202) := by decide +kernel
private theorem hst_Up_10_1_12_3 : statsWU 204 59 32 = (163215, 18983315, 6248515, 2639442455) := by decide +kernel
private theorem hst_Up_10_1_12_4 : statsWU 198 53 28 = (130410, 14590926, 4490892, 1964064312) := by decide +kernel
private def ivs_Up_10_1_12 : List AQInterval := [⟨0,200,3,1547642,1889328,0,0,0⟩,⟨4,175,2,1889329,2289871,12383741766,12277945236,0⟩,⟨4,179,2,2289872,2657557,5579741766,5475746028,0⟩,⟨4,183,2,2657558,2973423,0,0,0⟩,⟨3,191,2,2973424,3374047,3157188230,3032579855,0⟩,⟨0,205,2,3374048,3800768,19193617291,19036601806,0⟩,⟨0,210,2,3800769,4320217,3286120150,3134449873,0⟩,⟨0,169,0,4320218,4770000,0,0,0⟩]
private def mask_Up_10_1_12 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (209253, 26104078, 8823034, 3882465202)
  | 3 => (163215, 18983315, 6248515, 2639442455)
  | 4 => (130410, 14590926, 4490892, 1964064312)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_12 : checkProfileFor 3301 true 12 10 1 ivs_Up_10_1_12 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_12) (mask := mask_Up_10_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_12_3.symm | inr hi => subst hi; exact hst_Up_10_1_12_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_13_0 : statsWU 217 65 32 = (208131, 25859482, 8774601, 3829143274) := by decide +kernel
private theorem hst_Up_10_1_13_3 : statsWU 203 59 32 = (162285, 18793595, 6212090, 2600739575) := by decide +kernel
private theorem hst_Up_10_1_13_4 : statsWU 197 53 28 = (129654, 14441238, 4464306, 1934426088) := by decide +kernel
private def ivs_Up_10_1_13 : List AQInterval := [⟨0,203,3,1678713,1888397,0,0,0⟩,⟨4,175,2,1888398,2281066,12383741766,12277945236,0⟩,⟨4,179,2,2281067,2649425,5579741766,5475746028,0⟩,⟨4,183,2,2649426,2965362,0,0,0⟩,⟨3,191,2,2965363,3364567,3157188230,3032579855,0⟩,⟨0,205,2,3364568,3789801,19193617291,19036601806,0⟩,⟨0,210,2,3789802,4310693,3286120150,3134449873,0⟩,⟨0,169,0,4310694,4770000,0,0,0⟩]
private def mask_Up_10_1_13 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (208131, 25859482, 8774601, 3829143274)
  | 3 => (162285, 18793595, 6212090, 2600739575)
  | 4 => (129654, 14441238, 4464306, 1934426088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_13 : checkProfileFor 3301 true 13 10 1 ivs_Up_10_1_13 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_13) (mask := mask_Up_10_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_13_3.symm | inr hi => subst hi; exact hst_Up_10_1_13_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_14_0 : statsWU 216 65 32 = (207009, 25616008, 8726168, 3776309416) := by decide +kernel
private theorem hst_Up_10_1_14_3 : statsWU 202 59 32 = (161355, 18604805, 6175665, 2562415205) := by decide +kernel
private theorem hst_Up_10_1_14_4 : statsWU 196 53 28 = (128898, 14292306, 4437720, 1905086484) := by decide +kernel
private theorem hst_Up_10_1_14_8 : statsWU 181 48 24 = (98750, 10089375, 3079200, 1241389375) := by decide +kernel
private def ivs_Up_10_1_14 : List AQInterval := [⟨8,165,2,1809784,2286840,3166295862,3084415009,0⟩,⟨4,179,2,2286841,2641425,5579741766,5475746028,0⟩,⟨4,183,2,2641426,2956590,0,0,0⟩,⟨3,191,2,2956591,3354502,3157188230,3032579855,0⟩,⟨0,205,2,3354503,3778948,19193617291,19036601806,0⟩,⟨0,210,2,3778949,4301276,3286120150,3134449873,0⟩,⟨0,168,0,4301277,4770000,0,0,0⟩]
private def mask_Up_10_1_14 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4) || ((i == 8))))
private def pSt_Up_10_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (207009, 25616008, 8726168, 3776309416)
  | 3 => (161355, 18604805, 6175665, 2562415205)
  | 4 => (128898, 14292306, 4437720, 1905086484)
  | 8 => (98750, 10089375, 3079200, 1241389375)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_14 : checkProfileFor 3301 true 14 10 1 ivs_Up_10_1_14 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_14) (mask := mask_Up_10_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_255.symm | inr hi => subst hi; exact hyWU_279.symm)
    (by intro i hi; unfold mask_Up_10_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_14_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_14_4.symm | inr hi => subst hi; exact hst_Up_10_1_14_8.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_15_0 : statsWU 215 65 32 = (205887, 25373656, 8677735, 3723961384) := by decide +kernel
private theorem hst_Up_10_1_15_3 : statsWU 201 59 32 = (160425, 18416945, 6139240, 2524467485) := by decide +kernel
private theorem hst_Up_10_1_15_4 : statsWU 195 53 28 = (128142, 14144130, 4411134, 1876043988) := by decide +kernel
private def ivs_Up_10_1_15 : List AQInterval := [⟨4,178,2,1940855,2430320,13237235566,13128751743,0⟩,⟨4,181,2,2430321,2805318,2177741766,2074646424,0⟩,⟨3,189,2,2805319,3160232,7340688230,7214972622,0⟩,⟨3,193,2,3160233,3506267,0,0,0⟩,⟨0,207,2,3506268,3970793,14144617291,13988938108,0⟩,⟨0,212,2,3970794,4454890,0,0,0⟩,⟨0,193,1,4454891,4770000,88889807932,88790030716,0⟩]
private def mask_Up_10_1_15 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (205887, 25373656, 8677735, 3723961384)
  | 3 => (160425, 18416945, 6139240, 2524467485)
  | 4 => (128142, 14144130, 4411134, 1876043988)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_15 : checkProfileFor 3301 true 15 10 1 ivs_Up_10_1_15 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_15) (mask := mask_Up_10_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_15_3.symm | inr hi => subst hi; exact hst_Up_10_1_15_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_16_0 : statsWU 214 65 32 = (204765, 25132426, 8629302, 3672096934) := by decide +kernel
private theorem hst_Up_10_1_16_3 : statsWU 200 59 32 = (159495, 18230015, 6102815, 2486894555) := by decide +kernel
private theorem hst_Up_10_1_16_4 : statsWU 194 53 28 = (127386, 13996710, 4384548, 1847297088) := by decide +kernel
private def ivs_Up_10_1_16 : List AQInterval := [⟨4,179,2,2071926,2556007,9545737626,9439048640,0⟩,⟨4,182,2,2556008,2881921,0,0,0⟩,⟨3,190,2,2881922,3271615,2674190698,2550689953,0⟩,⟨3,195,2,3271616,3615415,0,0,0⟩,⟨0,208,2,3615416,4091822,8335120150,8182113571,0⟩,⟨0,214,2,4091823,4575637,0,0,0⟩,⟨0,193,1,4575638,4770000,84298309359,84200313879,0⟩]
private def mask_Up_10_1_16 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (204765, 25132426, 8629302, 3672096934)
  | 3 => (159495, 18230015, 6102815, 2486894555)
  | 4 => (127386, 13996710, 4384548, 1847297088)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_16 : checkProfileFor 3301 true 16 10 1 ivs_Up_10_1_16 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_16) (mask := mask_Up_10_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_16_3.symm | inr hi => subst hi; exact hst_Up_10_1_16_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_17_0 : statsWU 213 65 32 = (203643, 24892318, 8580869, 3620713822) := by decide +kernel
private theorem hst_Up_10_1_17_3 : statsWU 199 59 32 = (158565, 18044015, 6066390, 2449694555) := by decide +kernel
private theorem hst_Up_10_1_17_4 : statsWU 193 53 28 = (126630, 13850046, 4357962, 1818844272) := by decide +kernel
private def ivs_Up_10_1_17 : List AQInterval := [⟨4,180,2,2202997,2672212,5857239693,5752347529,0⟩,⟨4,184,2,2672213,2984496,0,0,0⟩,⟨3,191,2,2984497,3325198,3151188230,3026581443,0⟩,⟨0,205,2,3325199,3743701,19187617291,19030603394,0⟩,⟨0,210,2,3743702,4203884,9869614442,9713935656,0⟩,⟨0,215,2,4203885,4625420,0,0,0⟩,⟨0,220,2,4625421,4770000,0,0,0⟩]
private def mask_Up_10_1_17 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (203643, 24892318, 8580869, 3620713822)
  | 3 => (158565, 18044015, 6066390, 2449694555)
  | 4 => (126630, 13850046, 4357962, 1818844272)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_17 : checkProfileFor 3301 true 17 10 1 ivs_Up_10_1_17 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_17) (mask := mask_Up_10_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_17_3.symm | inr hi => subst hi; exact hst_Up_10_1_17_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_18_0 : statsWU 212 65 32 = (202521, 24653332, 8532436, 3569809804) := by decide +kernel
private theorem hst_Up_10_1_18_3 : statsWU 198 59 32 = (157635, 17858945, 6029965, 2412865625) := by decide +kernel
private theorem hst_Up_10_1_18_4 : statsWU 192 53 28 = (125874, 13704138, 4331376, 1790684028) := by decide +kernel
private def ivs_Up_10_1_18 : List AQInterval := [⟨4,182,2,2334068,2833557,2455239693,2351247925,0⟩,⟨3,190,2,2833558,3189575,7784685770,7657876030,0⟩,⟨3,194,2,3189576,3538588,0,0,0⟩,⟨0,207,2,3538589,3939073,14138617291,13982939696,0⟩,⟨0,212,2,3939074,4380338,4820614442,4666271958,0⟩,⟨0,217,2,4380339,4723444,0,0,0⟩,⟨0,222,2,4723445,4770000,0,0,0⟩]
private def mask_Up_10_1_18 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 3 => (157635, 17858945, 6029965, 2412865625)
  | 4 => (125874, 13704138, 4331376, 1790684028)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_18 : checkProfileFor 3301 true 18 10 1 ivs_Up_10_1_18 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_18) (mask := mask_Up_10_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_18_3.symm | inr hi => subst hi; exact hst_Up_10_1_18_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_19_0 : statsWU 211 65 32 = (201399, 24415468, 8484003, 3519382636) := by decide +kernel
private theorem hst_Up_10_1_19_3 : statsWU 197 59 32 = (156705, 17674805, 5993540, 2376405905) := by decide +kernel
private theorem hst_Up_10_1_19_4 : statsWU 191 53 28 = (125118, 13558986, 4304790, 1762814844) := by decide +kernel
private def ivs_Up_10_1_19 : List AQInterval := [⟨4,183,2,2465139,2873366,2719237626,2614355387,0⟩,⟨3,190,2,2873367,3240785,2659190698,2535693923,0⟩,⟨3,195,2,3240786,3585296,0,0,0⟩,⟨0,208,2,3585297,4060006,8333620150,8180613968,0⟩,⟨0,213,2,4060007,4482880,0,0,0⟩,⟨0,219,2,4482881,4770000,0,0,0⟩]
private def mask_Up_10_1_19 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | 3 => (156705, 17674805, 5993540, 2376405905)
  | 4 => (125118, 13558986, 4304790, 1762814844)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_19 : checkProfileFor 3301 true 19 10 1 ivs_Up_10_1_19 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_19) (mask := mask_Up_10_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_19_3.symm | inr hi => subst hi; exact hst_Up_10_1_19_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_20_0 : statsWU 210 65 32 = (200277, 24178726, 8435570, 3469430074) := by decide +kernel
private theorem hst_Up_10_1_20_3 : statsWU 196 59 32 = (155775, 17491595, 5957115, 2340313535) := by decide +kernel
private theorem hst_Up_10_1_20_4 : statsWU 190 53 28 = (124362, 13414590, 4278204, 1735235208) := by decide +kernel
private def ivs_Up_10_1_20 : List AQInterval := [⟨4,185,2,2596210,3005496,0,0,0⟩,⟨3,192,2,3005497,3353205,3568185770,3442491997,0⟩,⟨0,205,2,3353206,3707347,19141117291,18984115701,0⟩,⟨0,209,2,3707348,4114053,9080617291,8926278380,0⟩,⟨0,214,2,4114054,4537567,0,0,0⟩,⟨0,219,2,4537568,4770000,0,0,0⟩]
private def mask_Up_10_1_20 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | 3 => (155775, 17491595, 5957115, 2340313535)
  | 4 => (124362, 13414590, 4278204, 1735235208)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_20 : checkProfileFor 3301 true 20 10 1 ivs_Up_10_1_20 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_20) (mask := mask_Up_10_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_20_3.symm | inr hi => subst hi; exact hst_Up_10_1_20_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_21_0 : statsWU 209 65 32 = (199155, 23943106, 8387137, 3419949874) := by decide +kernel
private theorem hst_Up_10_1_21_3 : statsWU 195 59 32 = (154845, 17309315, 5920690, 2304586655) := by decide +kernel
private theorem hst_Up_10_1_21_4 : statsWU 189 53 28 = (123606, 13270950, 4251618, 1707943608) := by decide +kernel
private def ivs_Up_10_1_21 : List AQInterval := [⟨4,187,2,2727281,3070933,0,0,0⟩,⟨3,192,2,3070934,3381462,0,0,0⟩,⟨0,206,2,3381463,3761635,19843114442,19684796003,0⟩,⟨0,210,2,3761636,4163571,9818614442,9662949154,0⟩,⟨0,215,2,4163572,4587555,0,0,0⟩,⟨0,220,2,4587556,4770000,0,0,0⟩]
private def mask_Up_10_1_21 (i : Nat) : Bool := (i == 0) || ((i == 3) || ((i == 4)))
private def pSt_Up_10_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | 3 => (154845, 17309315, 5920690, 2304586655)
  | 4 => (123606, 13270950, 4251618, 1707943608)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_21 : checkProfileFor 3301 true 21 10 1 ivs_Up_10_1_21 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_21) (mask := mask_Up_10_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => cases hi with | inl h => subst h; exact hyWU_222.symm | inr hi => subst hi; exact hyWU_255.symm)
    (by intro i hi; unfold mask_Up_10_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_Up_10_1_21_3.symm | inr hi => subst hi; exact hst_Up_10_1_21_4.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_22_0 : statsWU 208 65 32 = (198033, 23708608, 8338704, 3370939792) := by decide +kernel
private theorem hst_Up_10_1_22_3 : statsWU 194 59 32 = (153915, 17127965, 5884265, 2269223405) := by decide +kernel
private def ivs_Up_10_1_22 : List AQInterval := [⟨3,193,2,2858352,3294266,8861678447,8731676430,0⟩,⟨3,195,2,3294267,3553688,0,0,0⟩,⟨0,208,2,3553689,3957158,14794114442,14637132305,0⟩,⟨0,212,2,3957159,4386235,0,0,0⟩,⟨0,217,2,4386236,4683551,0,0,0⟩,⟨0,221,2,4683552,4770000,0,0,0⟩]
private def mask_Up_10_1_22 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (198033, 23708608, 8338704, 3370939792)
  | 3 => (153915, 17127965, 5884265, 2269223405)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_22 : checkProfileFor 3301 true 22 10 1 ivs_Up_10_1_22 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_22) (mask := mask_Up_10_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Up_10_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_22_0.symm | inr hi => subst hi; exact hst_Up_10_1_22_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_23_0 : statsWU 207 65 32 = (196911, 23475232, 8290271, 3322397584) := by decide +kernel
private theorem hst_Up_10_1_23_3 : statsWU 193 59 32 = (152985, 16947545, 5847840, 2234221925) := by decide +kernel
private def ivs_Up_10_1_23 : List AQInterval := [⟨3,194,2,2989423,3421518,4255180878,4127363155,0⟩,⟨0,206,2,3421519,3813136,13300120150,13145799501,0⟩,⟨0,211,2,3813137,4273597,3994117291,3841124607,0⟩,⟨0,216,2,4273598,4621867,0,0,0⟩,⟨0,220,2,4621868,4770000,0,0,0⟩]
private def mask_Up_10_1_23 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (196911, 23475232, 8290271, 3322397584)
  | 3 => (152985, 16947545, 5847840, 2234221925)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_23 : checkProfileFor 3301 true 23 10 1 ivs_Up_10_1_23 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_23) (mask := mask_Up_10_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Up_10_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_23_0.symm | inr hi => subst hi; exact hst_Up_10_1_23_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_24_0 : statsWU 206 65 32 = (195789, 23242978, 8241838, 3274321006) := by decide +kernel
private theorem hst_Up_10_1_24_3 : statsWU 192 59 32 = (152055, 16768055, 5811415, 2199580355) := by decide +kernel
private def ivs_Up_10_1_24 : List AQInterval := [⟨3,196,2,3120494,3580229,70180878,0,0⟩,⟨0,208,2,3580230,3935256,14672614442,14515664462,0⟩,⟨0,212,2,3935257,4322136,4696114442,4541804909,0⟩,⟨0,217,2,4322137,4663454,0,0,0⟩,⟨0,221,2,4663455,4770000,0,0,0⟩]
private def mask_Up_10_1_24 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (195789, 23242978, 8241838, 3274321006)
  | 3 => (152055, 16768055, 5811415, 2199580355)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_24 : checkProfileFor 3301 true 24 10 1 ivs_Up_10_1_24 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_24) (mask := mask_Up_10_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Up_10_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_24_0.symm | inr hi => subst hi; exact hst_Up_10_1_24_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_25_0 : statsWU 205 65 32 = (194667, 23011846, 8193405, 3226707814) := by decide +kernel
private theorem hst_Up_10_1_25_3 : statsWU 191 59 32 = (151125, 16589495, 5774990, 2165296835) := by decide +kernel
private def ivs_Up_10_1_25 : List AQInterval := [⟨3,197,2,3251565,3607801,0,0,0⟩,⟨0,208,2,3607802,3994924,8209120150,8056146919,0⟩,⟨0,213,2,3994925,4423596,0,0,0⟩,⟨0,218,2,4423597,4699754,0,0,0⟩,⟨0,221,2,4699755,4770000,0,0,0⟩]
private def mask_Up_10_1_25 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (194667, 23011846, 8193405, 3226707814)
  | 3 => (151125, 16589495, 5774990, 2165296835)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_25 : checkProfileFor 3301 true 25 10 1 ivs_Up_10_1_25 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_25) (mask := mask_Up_10_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Up_10_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_25_0.symm | inr hi => subst hi; exact hst_Up_10_1_25_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_26_0 : statsWU 204 65 32 = (193545, 22781836, 8144972, 3179555764) := by decide +kernel
private theorem hst_Up_10_1_26_3 : statsWU 190 59 32 = (150195, 16411865, 5738565, 2131369505) := by decide +kernel
private def ivs_Up_10_1_26 : List AQInterval := [⟨3,199,2,3382636,3634777,0,0,0⟩,⟨0,208,2,3634778,3983674,8155120150,8002161211,0⟩,⟨0,213,2,3983675,4412836,0,0,0⟩,⟨0,218,2,4412837,4688389,0,0,0⟩,⟨0,221,2,4688390,4770000,0,0,0⟩]
private def mask_Up_10_1_26 (i : Nat) : Bool := (i == 0) || ((i == 3))
private def pSt_Up_10_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (193545, 22781836, 8144972, 3179555764)
  | 3 => (150195, 16411865, 5738565, 2131369505)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_26 : checkProfileFor 3301 true 26 10 1 ivs_Up_10_1_26 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_26) (mask := mask_Up_10_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_184.symm | inr hi => subst hi; exact hyWU_222.symm)
    (by intro i hi; unfold mask_Up_10_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_26_0.symm | inr hi => subst hi; exact hst_Up_10_1_26_3.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_27_0 : statsWU 203 65 32 = (192423, 22552948, 8096539, 3132862612) := by decide +kernel
private def ivs_Up_10_1_27 : List AQInterval := [⟨0,209,2,3513707,3960080,15028111603,14869940451,0⟩,⟨0,212,2,3960081,4334097,0,0,0⟩,⟨0,217,2,4334098,4630122,0,0,0⟩,⟨0,221,2,4630123,4770000,0,0,0⟩]
private def mask_Up_10_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_Up_10_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (192423, 22552948, 8096539, 3132862612)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_27 : checkProfileFor 3301 true 27 10 1 ivs_Up_10_1_27 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_27) (mask := mask_Up_10_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_10_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_1_27_0.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_28_0 : statsWU 202 65 32 = (191301, 22325182, 8048106, 3086626114) := by decide +kernel
private def ivs_Up_10_1_28 : List AQInterval := [⟨0,211,2,3644778,4146761,9979111603,9822276753,0⟩,⟨0,215,2,4146762,4515904,0,0,0⟩,⟨0,219,2,4515905,4705248,0,0,0⟩,⟨0,221,2,4705249,4770000,0,0,0⟩]
private def mask_Up_10_1_28 (i : Nat) : Bool := (i == 0)
private def pSt_Up_10_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (191301, 22325182, 8048106, 3086626114)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_28 : checkProfileFor 3301 true 28 10 1 ivs_Up_10_1_28 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_28) (mask := mask_Up_10_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_184.symm)
    (by intro i hi; unfold mask_Up_10_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_1_28_0.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_29_6 : statsWU 226 72 37 = (261479, 34097683, 12196458, 5271056593) := by decide +kernel
private theorem hst_Up_10_1_29_16 : statsWU 217 63 33 = (196944, 24377408, 8053056, 3605504848) := by decide +kernel
private def ivs_Up_10_1_29 : List AQInterval := [⟨16,223,2,3775849,4240681,1126096866,965754521,0⟩,⟨6,233,2,4240682,4694838,16580489630,16373484302,0⟩,⟨6,238,2,4694839,4770000,0,0,0⟩]
private def mask_Up_10_1_29 (i : Nat) : Bool := (i == 6) || ((i == 16))
private def pSt_Up_10_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (261479, 34097683, 12196458, 5271056593)
  | 16 => (196944, 24377408, 8053056, 3605504848)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_29 : checkProfileFor 3301 true 29 10 1 ivs_Up_10_1_29 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_29) (mask := mask_Up_10_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_144.symm | inr hi => subst hi; exact hyWU_195.symm)
    (by intro i hi; unfold mask_Up_10_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_29_6.symm | inr hi => subst hi; exact hst_Up_10_1_29_16.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_30_6 : statsWU 225 72 37 = (260110, 33788289, 12130968, 5201133549) := by decide +kernel
private theorem hst_Up_10_1_30_15 : statsWU 216 65 33 = (207009, 25616008, 8726168, 3776309416) := by decide +kernel
private def ivs_Up_10_1_30 : List AQInterval := [⟨15,224,2,3906920,4318493,8708576806,8538263806,0⟩,⟨6,234,2,4318494,4770000,9494493075,9290730840,0⟩]
private def mask_Up_10_1_30 (i : Nat) : Bool := (i == 6) || ((i == 15))
private def pSt_Up_10_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (260110, 33788289, 12130968, 5201133549)
  | 15 => (207009, 25616008, 8726168, 3776309416)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_30 : checkProfileFor 3301 true 30 10 1 ivs_Up_10_1_30 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_30) (mask := mask_Up_10_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hyWU_144.symm | inr hi => subst hi; exact hyWU_183.symm)
    (by intro i hi; unfold mask_Up_10_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_Up_10_1_30_6.symm | inr hi => subst hi; exact hst_Up_10_1_30_15.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_31_6 : statsWU 224 72 37 = (258741, 33480264, 12065478, 5131827924) := by decide +kernel
private def ivs_Up_10_1_31 : List AQInterval := [⟨6,232,2,4037991,4534001,23313986195,23103835039,0⟩,⟨6,236,2,4534002,4770000,3333993075,3131861319,0⟩]
private def mask_Up_10_1_31 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (258741, 33480264, 12065478, 5131827924)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_31 : checkProfileFor 3301 true 31 10 1 ivs_Up_10_1_31 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_31) (mask := mask_Up_10_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Up_10_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_1_31_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_32_6 : statsWU 223 72 37 = (257372, 33173608, 11999988, 5063136980) := by decide +kernel
private def ivs_Up_10_1_32 : List AQInterval := [⟨6,233,2,4169062,4664841,16281989630,16075063305,0⟩,⟨6,238,2,4664842,4770000,0,0,0⟩]
private def mask_Up_10_1_32 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (257372, 33173608, 11999988, 5063136980)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_32 : checkProfileFor 3301 true 32 10 1 ivs_Up_10_1_32 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_32) (mask := mask_Up_10_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Up_10_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_1_32_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_33_6 : statsWU 222 72 37 = (256003, 32868321, 11934498, 4995057979) := by decide +kernel
private def ivs_Up_10_1_33 : List AQInterval := [⟨6,235,2,4300133,4770000,17838982770,17628920939,0⟩]
private def mask_Up_10_1_33 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (256003, 32868321, 11934498, 4995057979)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_33 : checkProfileFor 3301 true 33 10 1 ivs_Up_10_1_33 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_33) (mask := mask_Up_10_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Up_10_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_1_33_6.symm)
    (by decide +kernel)

private theorem hst_Up_10_1_34_6 : statsWU 221 72 37 = (254634, 32564403, 11869008, 4927588183) := by decide +kernel
private def ivs_Up_10_1_34 : List AQInterval := [⟨6,237,2,4431204,4770000,11678482770,11470051418,0⟩]
private def mask_Up_10_1_34 (i : Nat) : Bool := (i == 6)
private def pSt_Up_10_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (254634, 32564403, 11869008, 4927588183)
  | _ => (0, 0, 0, 0)
private theorem hpr_Up_10_1_34 : checkProfileFor 3301 true 34 10 1 ivs_Up_10_1_34 = true :=
  checkProfileFor_of_cache (yTbl := yTblLit) (pTbl := pTbl_Up_10_1) (ySt := yStLit) (pSt := pSt_Up_10_1_34) (mask := mask_Up_10_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_Up_10_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hyWU_144.symm)
    (by intro i hi; unfold mask_Up_10_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_Up_10_1_34_6.symm)
    (by decide +kernel)

theorem groupUp_10_1_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 34) :
    ∃ ivs : List AQInterval, checkProfileFor 3301 true d 10 1 ivs = true := by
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
  | 9 => exact ⟨ivs_Up_10_1_9, hpr_Up_10_1_9⟩
  | 10 => exact ⟨ivs_Up_10_1_10, hpr_Up_10_1_10⟩
  | 11 => exact ⟨ivs_Up_10_1_11, hpr_Up_10_1_11⟩
  | 12 => exact ⟨ivs_Up_10_1_12, hpr_Up_10_1_12⟩
  | 13 => exact ⟨ivs_Up_10_1_13, hpr_Up_10_1_13⟩
  | 14 => exact ⟨ivs_Up_10_1_14, hpr_Up_10_1_14⟩
  | 15 => exact ⟨ivs_Up_10_1_15, hpr_Up_10_1_15⟩
  | 16 => exact ⟨ivs_Up_10_1_16, hpr_Up_10_1_16⟩
  | 17 => exact ⟨ivs_Up_10_1_17, hpr_Up_10_1_17⟩
  | 18 => exact ⟨ivs_Up_10_1_18, hpr_Up_10_1_18⟩
  | 19 => exact ⟨ivs_Up_10_1_19, hpr_Up_10_1_19⟩
  | 20 => exact ⟨ivs_Up_10_1_20, hpr_Up_10_1_20⟩
  | 21 => exact ⟨ivs_Up_10_1_21, hpr_Up_10_1_21⟩
  | 22 => exact ⟨ivs_Up_10_1_22, hpr_Up_10_1_22⟩
  | 23 => exact ⟨ivs_Up_10_1_23, hpr_Up_10_1_23⟩
  | 24 => exact ⟨ivs_Up_10_1_24, hpr_Up_10_1_24⟩
  | 25 => exact ⟨ivs_Up_10_1_25, hpr_Up_10_1_25⟩
  | 26 => exact ⟨ivs_Up_10_1_26, hpr_Up_10_1_26⟩
  | 27 => exact ⟨ivs_Up_10_1_27, hpr_Up_10_1_27⟩
  | 28 => exact ⟨ivs_Up_10_1_28, hpr_Up_10_1_28⟩
  | 29 => exact ⟨ivs_Up_10_1_29, hpr_Up_10_1_29⟩
  | 30 => exact ⟨ivs_Up_10_1_30, hpr_Up_10_1_30⟩
  | 31 => exact ⟨ivs_Up_10_1_31, hpr_Up_10_1_31⟩
  | 32 => exact ⟨ivs_Up_10_1_32, hpr_Up_10_1_32⟩
  | 33 => exact ⟨ivs_Up_10_1_33, hpr_Up_10_1_33⟩
  | 34 => exact ⟨ivs_Up_10_1_34, hpr_Up_10_1_34⟩
  | _ + 35 => omega


end Koala7000.Anchor25QCert
