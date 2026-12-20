import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private abbrev pB_g8_1_0 := baseRank_63_31
private abbrev pT_g8_1_0 := tailRank_63_31
private theorem hpT_g8_1_0 : buildWUTables 63 31 = (pB_g8_1_0, pT_g8_1_0) := rank_eq_63_31
private abbrev pB_g8_1_2 := baseRank_62_33
private abbrev pT_g8_1_2 := tailRank_62_33
private theorem hpT_g8_1_2 : buildWUTables 62 33 = (pB_g8_1_2, pT_g8_1_2) := rank_eq_62_33
private abbrev pB_g8_1_4 := baseRank_66_35
private abbrev pT_g8_1_4 := tailRank_66_35
private theorem hpT_g8_1_4 : buildWUTables 66 35 = (pB_g8_1_4, pT_g8_1_4) := rank_eq_66_35
private abbrev pB_g8_1_5 := baseRank_80_42
private abbrev pT_g8_1_5 := tailRank_80_42
private theorem hpT_g8_1_5 : buildWUTables 80 42 = (pB_g8_1_5, pT_g8_1_5) := rank_eq_80_42
private abbrev pB_g8_1_6 := baseRank_69_37
private abbrev pT_g8_1_6 := tailRank_69_37
private theorem hpT_g8_1_6 : buildWUTables 69 37 = (pB_g8_1_6, pT_g8_1_6) := rank_eq_69_37
private abbrev pB_g8_1_13 := baseRank_72_35
private abbrev pT_g8_1_13 := tailRank_72_35
private theorem hpT_g8_1_13 : buildWUTables 72 35 = (pB_g8_1_13, pT_g8_1_13) := rank_eq_72_35
private abbrev pB_g8_1_14 := baseRank_71_35
private abbrev pT_g8_1_14 := tailRank_71_35
private theorem hpT_g8_1_14 : buildWUTables 71 35 = (pB_g8_1_14, pT_g8_1_14) := rank_eq_71_35
private abbrev pB_g8_1_16 := baseRank_52_26
private abbrev pT_g8_1_16 := tailRank_52_26
private theorem hpT_g8_1_16 : buildWUTables 52 26 = (pB_g8_1_16, pT_g8_1_16) := rank_eq_52_26
private abbrev pB_g8_1_18 := baseRank_58_29
private abbrev pT_g8_1_18 := tailRank_58_29
private theorem hpT_g8_1_18 : buildWUTables 58 29 = (pB_g8_1_18, pT_g8_1_18) := rank_eq_58_29
private abbrev pB_g8_1_19 := baseRank_76_37
private abbrev pT_g8_1_19 := tailRank_76_37
private theorem hpT_g8_1_19 : buildWUTables 76 37 = (pB_g8_1_19, pT_g8_1_19) := rank_eq_76_37
private abbrev pB_g8_1_20 := baseRank_75_37
private abbrev pT_g8_1_20 := tailRank_75_37
private theorem hpT_g8_1_20 : buildWUTables 75 37 = (pB_g8_1_20, pT_g8_1_20) := rank_eq_75_37
private abbrev pB_g8_1_36 := baseRank_92_46
private abbrev pT_g8_1_36 := tailRank_92_46
private theorem hpT_g8_1_36 : buildWUTables 92 46 = (pB_g8_1_36, pT_g8_1_36) := rank_eq_92_46
private abbrev pB_g8_1_51 := baseRank_85_42
private abbrev pT_g8_1_51 := tailRank_85_42
private theorem hpT_g8_1_51 : buildWUTables 85 42 = (pB_g8_1_51, pT_g8_1_51) := rank_eq_85_42
private abbrev pB_g8_1_54 := baseRank_83_42
private abbrev pT_g8_1_54 := tailRank_83_42
private theorem hpT_g8_1_54 : buildWUTables 83 42 = (pB_g8_1_54, pT_g8_1_54) := rank_eq_83_42
private abbrev pB_g8_1_58 := baseRank_83_41
private abbrev pT_g8_1_58 := tailRank_83_41
private theorem hpT_g8_1_58 : buildWUTables 83 41 = (pB_g8_1_58, pT_g8_1_58) := rank_eq_83_41
private def pTbl_g8_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_1_0, pT_g8_1_0)
  | 2 => (pB_g8_1_2, pT_g8_1_2)
  | 4 => (pB_g8_1_4, pT_g8_1_4)
  | 5 => (pB_g8_1_5, pT_g8_1_5)
  | 6 => (pB_g8_1_6, pT_g8_1_6)
  | 13 => (pB_g8_1_13, pT_g8_1_13)
  | 14 => (pB_g8_1_14, pT_g8_1_14)
  | 16 => (pB_g8_1_16, pT_g8_1_16)
  | 18 => (pB_g8_1_18, pT_g8_1_18)
  | 19 => (pB_g8_1_19, pT_g8_1_19)
  | 20 => (pB_g8_1_20, pT_g8_1_20)
  | 36 => (pB_g8_1_36, pT_g8_1_36)
  | 51 => (pB_g8_1_51, pT_g8_1_51)
  | 54 => (pB_g8_1_54, pT_g8_1_54)
  | 58 => (pB_g8_1_58, pT_g8_1_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_1_7_5 : statsWU 277 80 42 = (400078, 63177023, 20801760, 11920735855) := groupStats_277_80_42
private theorem hst_g8_1_7_51 : statsWU 293 85 42 = (475838, 79523598, 26288394, 15873172392) := groupStats_293_85_42
private def ivs_g8_1_7 : List AQInterval := [⟨51, 261, 5, 904489, 1474797, 0, 0, 0⟩, ⟨5, 245, 4, 1474798, 1835264, 22210633918, 20835549069, 0⟩, ⟨51, 264, 4, 1835265, 2182698, 40457533380, 38369224909, 0⟩, ⟨51, 273, 4, 2182699, 2559100, 6797256210, 5646518702, 0⟩, ⟨51, 264, 3, 2559101, 3163952, 110918832537, 110020380580, 0⟩, ⟨5, 243, 2, 3163953, 6000000, 0, 0, 0⟩]
private def mask_g8_1_7 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (400078, 63177023, 20801760, 11920735855)
  | 51 => (475838, 79523598, 26288394, 15873172392)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_7 : checkProfileCanon false 7 8 1 ivs_g8_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_7) (mask := mask_g8_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_7_5.symm | inr hi => subst hi; exact hst_g8_1_7_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_8_5 : statsWU 276 80 42 = (398397, 62711386, 20712380, 11791754406) := groupStats_276_80_42
private theorem hst_g8_1_8_36 : statsWU 297 92 46 = (556668, 95062106, 33238588, 19281711554) := groupStats_297_92_46
private theorem hst_g8_1_8_51 : statsWU 292 85 42 = (473946, 78969242, 26181496, 15710746084) := groupStats_292_85_42
private def ivs_g8_1_8 : List AQInterval := [⟨51, 261, 5, 1035560, 1462638, 0, 0, 0⟩, ⟨5, 245, 4, 1462639, 1827218, 23372877598, 22031655520, 0⟩, ⟨51, 264, 4, 1827219, 2157371, 54643417182, 52606755322, 0⟩, ⟨51, 272, 4, 2157372, 2528089, 0, 0, 0⟩, ⟨36, 284, 4, 2528090, 2896565, 0, 0, 0⟩, ⟨5, 244, 2, 2896566, 6000000, 0, 0, 0⟩]
private def mask_g8_1_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (398397, 62711386, 20712380, 11791754406)
  | 36 => (556668, 95062106, 33238588, 19281711554)
  | 51 => (473946, 78969242, 26181496, 15710746084)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_8 : checkProfileCanon false 8 8 1 ivs_g8_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_8) (mask := mask_g8_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_36.symm | inr hi => subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_8_36.symm | inr hi => subst hi; exact hst_g8_1_8_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_9_5 : statsWU 275 80 42 = (396716, 62247430, 20623000, 11663702550) := groupStats_275_80_42
private theorem hst_g8_1_9_36 : statsWU 296 92 46 = (554459, 94406033, 33103463, 19086857873) := groupStats_296_92_46
private theorem hst_g8_1_9_51 : statsWU 291 85 42 = (472054, 78416778, 26074598, 15549426596) := groupStats_291_85_42
private def ivs_g8_1_9 : List AQInterval := [⟨5, 242, 4, 1166631, 1650805, 53891477161, 52513502189, 0⟩, ⟨5, 250, 4, 1650806, 2009655, 14627897178, 13652021404, 0⟩, ⟨51, 268, 4, 2009656, 2367349, 9852729547, 8245573276, 0⟩, ⟨36, 280, 4, 2367350, 2706109, 31450148676, 29566959945, 0⟩, ⟨5, 255, 3, 2706110, 3098706, 64011969007, 63011903306, 0⟩, ⟨5, 246, 2, 3098707, 6000000, 0, 0, 0⟩]
private def mask_g8_1_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396716, 62247430, 20623000, 11663702550)
  | 36 => (554459, 94406033, 33103463, 19086857873)
  | 51 => (472054, 78416778, 26074598, 15549426596)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_9 : checkProfileCanon false 9 8 1 ivs_g8_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_9) (mask := mask_g8_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_36.symm | inr hi => subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_9_36.symm | inr hi => subst hi; exact hst_g8_1_9_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_10_5 : statsWU 274 80 42 = (395035, 61785155, 20533620, 11536576925) := groupStats_274_80_42
private theorem hst_g8_1_10_36 : statsWU 295 92 46 = (552250, 93752169, 32968338, 18893314129) := groupStats_295_92_46
private theorem hst_g8_1_10_51 : statsWU 290 85 42 = (470162, 77866206, 25967700, 15389210144) := groupStats_290_85_42
private def ivs_g8_1_10 : List AQInterval := [⟨5, 247, 4, 1297702, 1838000, 40416055531, 38655513275, 0⟩, ⟨51, 264, 4, 1838001, 2150372, 51577515857, 49466820431, 0⟩, ⟨51, 271, 4, 2150373, 2482388, 0, 0, 0⟩, ⟨36, 282, 4, 2482389, 2813368, 0, 0, 0⟩, ⟨5, 257, 3, 2813369, 3204322, 55870157392, 53983978244, 0⟩, ⟨5, 247, 2, 3204323, 6000000, 0, 0, 0⟩]
private def mask_g8_1_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (395035, 61785155, 20533620, 11536576925)
  | 36 => (552250, 93752169, 32968338, 18893314129)
  | 51 => (470162, 77866206, 25967700, 15389210144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_10 : checkProfileCanon false 10 8 1 ivs_g8_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_10) (mask := mask_g8_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_36.symm | inr hi => subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_10_36.symm | inr hi => subst hi; exact hst_g8_1_10_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_11_5 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_42
private theorem hst_g8_1_11_36 : statsWU 294 92 46 = (550041, 93100514, 32833213, 18701075904) := groupStats_294_92_46
private theorem hst_g8_1_11_51 : statsWU 289 85 42 = (468270, 77317526, 25860802, 15230092944) := groupStats_289_85_42
private def ivs_g8_1_11 : List AQInterval := [⟨5, 250, 4, 1428773, 1987145, 17889758864, 16635252157, 0⟩, ⟨51, 268, 4, 1987146, 2323476, 34114594809, 32570639777, 0⟩, ⟨36, 278, 4, 2323477, 2628940, 20502049148, 18770025116, 0⟩, ⟨36, 286, 4, 2628941, 2948980, 0, 0, 0⟩, ⟨5, 259, 3, 2948981, 3350751, 31112148691, 30239026420, 0⟩, ⟨5, 224, 1, 3350752, 6000000, 349475770943, 349129143610, 0⟩]
private def mask_g8_1_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393354, 61324561, 20444240, 11410374169)
  | 36 => (550041, 93100514, 32833213, 18701075904)
  | 51 => (468270, 77317526, 25860802, 15230092944)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_11 : checkProfileCanon false 11 8 1 ivs_g8_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_11) (mask := mask_g8_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_36.symm | inr hi => subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_11_36.symm | inr hi => subst hi; exact hst_g8_1_11_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_12_2 : statsWU 247 62 33 = (222208, 30799616, 8974128, 5159899904) := groupStats_247_62_33
private theorem hst_g8_1_12_4 : statsWU 247 66 35 = (248540, 34684335, 10673025, 5821527855) := groupStats_247_66_35
private theorem hst_g8_1_12_5 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_42
private theorem hst_g8_1_12_6 : statsWU 257 69 37 = (281610, 40912410, 12642630, 7145496960) := groupStats_257_69_37
private theorem hst_g8_1_12_16 : statsWU 179 52 26 = (112266, 11463039, 3785418, 1399104819) := groupStats_179_52_26
private def ivs_g8_1_12 : List AQInterval := [⟨2, 222, 3, 1559844, 2137508, 20589893424, 19970659975, 0⟩, ⟨4, 228, 3, 2137509, 2563970, 7868569153, 7264763632, 0⟩, ⟨6, 243, 3, 2563971, 3009760, 2937246616, 2423654881, 0⟩, ⟨16, 176, 2, 3009761, 3574252, 4454604154, 4307393622, 0⟩, ⟨5, 250, 2, 3574253, 6000000, 0, 0, 0⟩]
private def mask_g8_1_12 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 6) || ((i == 16)))))
private def pSt_g8_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (222208, 30799616, 8974128, 5159899904)
  | 4 => (248540, 34684335, 10673025, 5821527855)
  | 5 => (391673, 60865648, 20354860, 11285090920)
  | 6 => (281610, 40912410, 12642630, 7145496960)
  | 16 => (112266, 11463039, 3785418, 1399104819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_12 : checkProfileCanon false 12 8 1 ivs_g8_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_12) (mask := mask_g8_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_6.symm | inr hi => subst hi; exact hpT_g8_1_16.symm)
    (by intro i hi; unfold mask_g8_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_12_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_12_6.symm | inr hi => subst hi; exact hst_g8_1_12_16.symm)
    (by decide +kernel)

private theorem hst_g8_1_13_2 : statsWU 246 62 33 = (221184, 30546688, 8931968, 5097426688) := groupStats_246_62_33
private theorem hst_g8_1_13_4 : statsWU 246 66 35 = (247384, 34398803, 10622348, 5751001451) := groupStats_246_66_35
private theorem hst_g8_1_13_5 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_42
private theorem hst_g8_1_13_14 : statsWU 261 71 35 = (301698, 44578932, 13934496, 7910182122) := groupStats_261_71_35
private theorem hst_g8_1_13_18 : statsWU 178 58 29 = (135000, 13905075, 5063400, 1695424275) := groupStats_178_58_29
private theorem hst_g8_1_13_36 : statsWU 292 92 46 = (545623, 91803831, 32562963, 18320498339) := groupStats_292_92_46
private def ivs_g8_1_13 : List AQInterval := [⟨2, 225, 3, 1690915, 2261610, 15497795742, 14998789646, 0⟩, ⟨4, 230, 3, 2261611, 2668044, 0, 0, 0⟩, ⟨14, 247, 3, 2668045, 3089632, 12593570126, 11874558200, 0⟩, ⟨18, 176, 2, 3089633, 3653298, 12665722302, 12347417782, 0⟩, ⟨36, 265, 2, 3653299, 5099719, 270937527908, 270162794787, 0⟩, ⟨5, 251, 2, 5099720, 6000000, 0, 0, 0⟩]
private def mask_g8_1_13 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 14) || ((i == 18) || ((i == 36))))))
private def pSt_g8_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (221184, 30546688, 8931968, 5097426688)
  | 4 => (247384, 34398803, 10622348, 5751001451)
  | 5 => (389992, 60408416, 20265480, 11160723816)
  | 14 => (301698, 44578932, 13934496, 7910182122)
  | 18 => (135000, 13905075, 5063400, 1695424275)
  | 36 => (545623, 91803831, 32562963, 18320498339)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_13 : checkProfileCanon false 13 8 1 ivs_g8_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_13) (mask := mask_g8_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_18.symm | inr hi => subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_13_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_13_18.symm | inr hi => subst hi; exact hst_g8_1_13_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_14_2 : statsWU 245 62 33 = (220160, 30294784, 8889808, 5035458304) := groupStats_245_62_33
private theorem hst_g8_1_14_5 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_42
private theorem hst_g8_1_14_6 : statsWU 255 69 37 = (279090, 40266030, 12527130, 6979699860) := groupStats_255_69_37
private theorem hst_g8_1_14_14 : statsWU 260 71 35 = (300366, 44231280, 13871670, 7819444950) := groupStats_260_71_35
private theorem hst_g8_1_14_18 : statsWU 177 58 29 = (134100, 13744875, 5028745, 1666908675) := groupStats_177_58_29
private theorem hst_g8_1_14_20 : statsWU 209 75 37 = (255645, 31325281, 12373712, 4503750329) := groupStats_209_75_37
private def ivs_g8_1_14 : List AQInterval := [⟨2, 227, 3, 1821986, 2358195, 7772696181, 7223223077, 0⟩, ⟨6, 238, 3, 2358196, 2743113, 7539058395, 7015737397, 0⟩, ⟨14, 248, 3, 2743114, 3145132, 4816741971, 4260079651, 0⟩, ⟨18, 176, 2, 3145133, 3692593, 5804175895, 5594836553, 0⟩, ⟨20, 207, 2, 3692594, 4711338, 48761228283, 48450209991, 0⟩, ⟨5, 253, 2, 4711339, 6000000, 0, 0, 0⟩]
private def mask_g8_1_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 14) || ((i == 18) || ((i == 20))))))
private def pSt_g8_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220160, 30294784, 8889808, 5035458304)
  | 5 => (388311, 59952865, 20176100, 11037269495)
  | 6 => (279090, 40266030, 12527130, 6979699860)
  | 14 => (300366, 44231280, 13871670, 7819444950)
  | 18 => (134100, 13744875, 5028745, 1666908675)
  | 20 => (255645, 31325281, 12373712, 4503750329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_14 : checkProfileCanon false 14 8 1 ivs_g8_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_14) (mask := mask_g8_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_18.symm | inr hi => subst hi; exact hpT_g8_1_20.symm)
    (by intro i hi; unfold mask_g8_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_14_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_14_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_14_18.symm | inr hi => subst hi; exact hst_g8_1_14_20.symm)
    (by decide +kernel)

private theorem hst_g8_1_15_5 : statsWU 269 80 42 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_42
private theorem hst_g8_1_15_6 : statsWU 254 69 37 = (277830, 39944730, 12469380, 6897768360) := groupStats_254_69_37
private theorem hst_g8_1_15_14 : statsWU 259 71 35 = (299034, 43884960, 13808844, 7729401750) := groupStats_259_71_35
private theorem hst_g8_1_15_18 : statsWU 176 58 29 = (133200, 13585575, 4994090, 1638712575) := groupStats_176_58_29
private theorem hst_g8_1_15_20 : statsWU 208 75 37 = (254163, 31015543, 12299859, 4439015087) := groupStats_208_75_37
private theorem hst_g8_1_15_51 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) := groupStats_285_85_42
private def ivs_g8_1_15 : List AQInterval := [⟨51, 273, 4, 1953057, 2445519, 32718678495, 31258258113, 0⟩, ⟨6, 240, 3, 2445520, 2825230, 8789277206, 8265146994, 0⟩, ⟨14, 250, 3, 2825231, 3226222, 7756761937, 7198561640, 0⟩, ⟨18, 177, 2, 3226223, 3787293, 1684749427, 1513541339, 0⟩, ⟨20, 208, 2, 3787294, 4749656, 47111315753, 46798177852, 0⟩, ⟨5, 254, 2, 4749657, 6000000, 0, 0, 0⟩]
private def mask_g8_1_15 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 14) || ((i == 18) || ((i == 20) || ((i == 51))))))
private def pSt_g8_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (386630, 59498995, 20086720, 10914724595)
  | 6 => (277830, 39944730, 12469380, 6897768360)
  | 14 => (299034, 43884960, 13808844, 7729401750)
  | 18 => (133200, 13585575, 4994090, 1638712575)
  | 20 => (254163, 31015543, 12299859, 4439015087)
  | 51 => (460702, 75141726, 25433210, 14604540984)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_15 : checkProfileCanon false 15 8 1 ivs_g8_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_15) (mask := mask_g8_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_20.symm | inr hi => subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_15_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_15_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_15_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_15_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_15_20.symm | inr hi => subst hi; exact hst_g8_1_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_16_5 : statsWU 268 80 42 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_42
private theorem hst_g8_1_16_6 : statsWU 253 69 37 = (276570, 39624690, 12411630, 6816478200) := groupStats_253_69_37
private theorem hst_g8_1_16_18 : statsWU 175 58 29 = (132300, 13427175, 4959435, 1610834175) := groupStats_175_58_29
private theorem hst_g8_1_16_19 : statsWU 251 76 37 = (325280, 46810300, 16037254, 8018828020) := groupStats_251_76_37
private theorem hst_g8_1_16_20 : statsWU 207 75 37 = (252681, 30707287, 12226006, 4374897839) := groupStats_207_75_37
private theorem hst_g8_1_16_51 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) := groupStats_284_85_42
private def ivs_g8_1_16 : List AQInterval := [⟨51, 276, 4, 2084128, 2582712, 9841271718, 8712201000, 0⟩, ⟨6, 242, 3, 2582713, 2925395, 0, 0, 0⟩, ⟨19, 246, 3, 2925396, 3339057, 12546534533, 11935727828, 0⟩, ⟨18, 179, 2, 3339058, 3934813, 87691146, 0, 0⟩, ⟨20, 210, 2, 3934814, 4934337, 35912684229, 35600408885, 0⟩, ⟨5, 256, 2, 4934338, 6000000, 0, 0, 0⟩]
private def mask_g8_1_16 (i : Nat) : Bool := (i == 5) || ((i == 6) || ((i == 18) || ((i == 19) || ((i == 20) || ((i == 51))))))
private def pSt_g8_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (384949, 59046806, 19997340, 10793085754)
  | 6 => (276570, 39624690, 12411630, 6816478200)
  | 18 => (132300, 13427175, 4959435, 1610834175)
  | 19 => (325280, 46810300, 16037254, 8018828020)
  | 20 => (252681, 30707287, 12226006, 4374897839)
  | 51 => (458810, 74602506, 25326312, 14450863284)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_16 : checkProfileCanon false 16 8 1 ivs_g8_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_16) (mask := mask_g8_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_20.symm | inr hi => subst hi; exact hpT_g8_1_51.symm)
    (by intro i hi; unfold mask_g8_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_16_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_16_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_16_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_16_20.symm | inr hi => subst hi; exact hst_g8_1_16_51.symm)
    (by decide +kernel)

private theorem hst_g8_1_17_4 : statsWU 242 66 35 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_35
private theorem hst_g8_1_17_5 : statsWU 267 80 42 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_42
private theorem hst_g8_1_17_6 : statsWU 252 69 37 = (275310, 39305910, 12353880, 6735826860) := groupStats_252_69_37
private theorem hst_g8_1_17_18 : statsWU 174 58 29 = (131400, 13269675, 4924780, 1583271675) := groupStats_174_58_29
private theorem hst_g8_1_17_19 : statsWU 250 76 37 = (323760, 46428780, 15960513, 7923066500) := groupStats_250_76_37
private theorem hst_g8_1_17_20 : statsWU 206 75 37 = (251199, 30400513, 12152153, 4311395621) := groupStats_206_75_37
private def ivs_g8_1_17 : List AQInterval := [⟨4, 232, 3, 2215199, 2674286, 4111238435, 3645315164, 0⟩, ⟨6, 244, 3, 2674287, 2995413, 0, 0, 0⟩, ⟨19, 248, 3, 2995414, 3404553, 22122897234, 20753032481, 0⟩, ⟨18, 180, 2, 3404554, 3992174, 0, 0, 0⟩, ⟨20, 211, 2, 3992175, 4954939, 40878401564, 40507468200, 0⟩, ⟨5, 257, 2, 4954940, 6000000, 0, 0, 0⟩]
private def mask_g8_1_17 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6) || ((i == 18) || ((i == 19) || ((i == 20))))))
private def pSt_g8_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (242760, 33268235, 10419640, 5474571795)
  | 5 => (383268, 58596298, 19907960, 10672349610)
  | 6 => (275310, 39305910, 12353880, 6735826860)
  | 18 => (131400, 13269675, 4924780, 1583271675)
  | 19 => (323760, 46428780, 15960513, 7923066500)
  | 20 => (251199, 30400513, 12152153, 4311395621)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_17 : checkProfileCanon false 17 8 1 ivs_g8_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_17) (mask := mask_g8_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_19.symm | inr hi => subst hi; exact hpT_g8_1_20.symm)
    (by intro i hi; unfold mask_g8_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_17_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_17_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_17_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_17_19.symm | inr hi => subst hi; exact hst_g8_1_17_20.symm)
    (by decide +kernel)

private theorem hst_g8_1_18_0 : statsWU 173 63 31 = (150480, 15293696, 6109312, 1822146832) := groupStats_173_63_31
private theorem hst_g8_1_18_5 : statsWU 266 80 42 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_42
private theorem hst_g8_1_18_13 : statsWU 199 72 35 = (224352, 26205294, 10416420, 3589208034) := groupStats_199_72_35
private theorem hst_g8_1_18_14 : statsWU 256 71 35 = (295038, 42853992, 13620366, 7463409342) := groupStats_256_71_35
private theorem hst_g8_1_18_19 : statsWU 249 76 37 = (322240, 46048780, 15883772, 7828066500) := groupStats_249_76_37
private theorem hst_g8_1_18_36 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) := groupStats_287_92_46
private def ivs_g8_1_18 : List AQInterval := [⟨36, 284, 4, 2346270, 2755325, 34594440036, 32788662820, 0⟩, ⟨14, 248, 3, 2755326, 3037196, 22788631884, 21941648213, 0⟩, ⟨19, 248, 3, 3037197, 3434940, 6385293258, 5768186368, 0⟩, ⟨0, 180, 2, 3434941, 3994334, 13316471325, 13059066027, 0⟩, ⟨13, 206, 2, 3994335, 4909198, 18598567908, 18234291437, 0⟩, ⟨5, 259, 2, 4909199, 6000000, 0, 0, 0⟩]
private def mask_g8_1_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 36))))))
private def pSt_g8_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150480, 15293696, 6109312, 1822146832)
  | 5 => (381587, 58147471, 19818580, 10552512801)
  | 13 => (224352, 26205294, 10416420, 3589208034)
  | 14 => (295038, 42853992, 13620366, 7463409342)
  | 19 => (322240, 46048780, 15883772, 7828066500)
  | 36 => (534578, 88600781, 31887338, 17391591749)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_18 : checkProfileCanon false 18 8 1 ivs_g8_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_18) (mask := mask_g8_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_19.symm | inr hi => subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_18_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_18_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_18_19.symm | inr hi => subst hi; exact hst_g8_1_18_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_19_0 : statsWU 172 63 31 = (149424, 15111008, 6065136, 1790541808) := groupStats_172_63_31
private theorem hst_g8_1_19_5 : statsWU 265 80 42 = (379906, 57700325, 19729200, 10433571965) := groupStats_265_80_42
private theorem hst_g8_1_19_13 : statsWU 198 72 35 = (222984, 25933062, 10351002, 3535033866) := groupStats_198_72_35
private theorem hst_g8_1_19_19 : statsWU 248 76 37 = (320720, 45670300, 15807031, 7733824980) := groupStats_248_76_37
private theorem hst_g8_1_19_36 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) := groupStats_286_92_46
private def ivs_g8_1_19 : List AQInterval := [⟨36, 287, 4, 2477341, 2911364, 4027007890, 2695925445, 0⟩, ⟨19, 245, 3, 2911365, 3210990, 24130136714, 23250091565, 0⟩, ⟨19, 251, 3, 3210991, 3588422, 0, 0, 0⟩, ⟨0, 182, 2, 3588423, 4237969, 0, 0, 0⟩, ⟨13, 210, 2, 4237970, 5264249, 5200630716, 4920225440, 0⟩, ⟨5, 260, 2, 5264250, 6000000, 0, 0, 0⟩]
private def mask_g8_1_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36)))))
private def pSt_g8_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149424, 15111008, 6065136, 1790541808)
  | 5 => (379906, 57700325, 19729200, 10433571965)
  | 13 => (222984, 25933062, 10351002, 3535033866)
  | 19 => (320720, 45670300, 15807031, 7733824980)
  | 36 => (532369, 87966798, 31752213, 17209638628)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_19 : checkProfileCanon false 19 8 1 ivs_g8_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_19) (mask := mask_g8_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_19.symm | inr hi => subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_19_19.symm | inr hi => subst hi; exact hst_g8_1_19_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_20_0 : statsWU 171 63 31 = (148368, 14929376, 6020960, 1759301104) := groupStats_171_63_31
private theorem hst_g8_1_20_5 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) := groupStats_264_80_42
private theorem hst_g8_1_20_13 : statsWU 197 72 35 = (221616, 25662198, 10285584, 3481402794) := groupStats_197_72_35
private theorem hst_g8_1_20_19 : statsWU 247 76 37 = (319200, 45293340, 15730290, 7640338900) := groupStats_247_76_37
private theorem hst_g8_1_20_36 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) := groupStats_285_92_46
private theorem hst_g8_1_20_54 : statsWU 254 83 42 = (385581, 56697865, 20727763, 9859580983) := groupStats_254_83_42
private def ivs_g8_1_20 : List AQInterval := [⟨36, 289, 4, 2608412, 2944780, 0, 0, 0⟩, ⟨19, 246, 3, 2944781, 3220625, 33441495683, 32463176628, 0⟩, ⟨54, 256, 3, 3220626, 3578367, 17997073792, 17033161297, 0⟩, ⟨0, 182, 2, 3578368, 4175875, 5878245304, 5632740717, 0⟩, ⟨13, 209, 2, 4175876, 5154693, 10991484033, 10662430231, 0⟩, ⟨5, 261, 2, 5154694, 6000000, 0, 0, 0⟩]
private def mask_g8_1_20 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 54))))))
private def pSt_g8_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148368, 14929376, 6020960, 1759301104)
  | 5 => (378225, 57254860, 19639820, 10315523740)
  | 13 => (221616, 25662198, 10285584, 3481402794)
  | 19 => (319200, 45293340, 15730290, 7640338900)
  | 36 => (530160, 87335024, 31617088, 17028951264)
  | 54 => (385581, 56697865, 20727763, 9859580983)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_20 : checkProfileCanon false 20 8 1 ivs_g8_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_20) (mask := mask_g8_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_36.symm | inr hi => subst hi; exact hpT_g8_1_54.symm)
    (by intro i hi; unfold mask_g8_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_20_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_20_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_20_36.symm | inr hi => subst hi; exact hst_g8_1_20_54.symm)
    (by decide +kernel)

private theorem hst_g8_1_21_0 : statsWU 170 63 31 = (147312, 14748800, 5976784, 1728422608) := groupStats_170_63_31
private theorem hst_g8_1_21_6 : statsWU 248 69 37 = (270270, 38043390, 12122880, 6419559300) := groupStats_248_69_37
private theorem hst_g8_1_21_13 : statsWU 196 72 35 = (220248, 25392702, 10220166, 3428312082) := groupStats_196_72_35
private theorem hst_g8_1_21_19 : statsWU 246 76 37 = (317680, 44917900, 15653549, 7547605220) := groupStats_246_76_37
private def ivs_g8_1_21 : List AQInterval := [⟨6, 245, 3, 2739483, 2929174, 0, 0, 0⟩, ⟨19, 245, 3, 2929175, 3152531, 31669021038, 30745665405, 0⟩, ⟨19, 250, 3, 3152532, 3504994, 4184461108, 3057674771, 0⟩, ⟨0, 180, 2, 3504995, 3993365, 7323588673, 7138026528, 0⟩, ⟨13, 206, 2, 3993366, 4816172, 28926515928, 28541244147, 0⟩, ⟨0, 162, 1, 4816173, 6000000, 58501191435, 58415033319, 0⟩]
private def mask_g8_1_21 (i : Nat) : Bool := (i == 0) || ((i == 6) || ((i == 13) || ((i == 19))))
private def pSt_g8_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147312, 14748800, 5976784, 1728422608)
  | 6 => (270270, 38043390, 12122880, 6419559300)
  | 13 => (220248, 25392702, 10220166, 3428312082)
  | 19 => (317680, 44917900, 15653549, 7547605220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_21 : checkProfileCanon false 21 8 1 ivs_g8_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_21) (mask := mask_g8_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_19.symm)
    (by intro i hi; unfold mask_g8_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_21_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_21_13.symm | inr hi => subst hi; exact hst_g8_1_21_19.symm)
    (by decide +kernel)

private theorem hst_g8_1_22_0 : statsWU 169 63 31 = (146256, 14569280, 5932608, 1697904208) := groupStats_169_63_31
private theorem hst_g8_1_22_5 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) := groupStats_262_80_42
private theorem hst_g8_1_22_13 : statsWU 195 72 35 = (218880, 25124574, 10154748, 3375758994) := groupStats_195_72_35
private theorem hst_g8_1_22_14 : statsWU 252 71 35 = (289710, 41498016, 13369062, 7118306790) := groupStats_252_71_35
private theorem hst_g8_1_22_19 : statsWU 245 76 37 = (316160, 44543980, 15576808, 7455620900) := groupStats_245_76_37
private theorem hst_g8_1_22_54 : statsWU 252 83 42 = (381969, 55782223, 20528501, 9627464833) := groupStats_252_83_42
private def ivs_g8_1_22 : List AQInterval := [⟨14, 249, 3, 2870554, 3042485, 10390564705, 10613467205, 0⟩, ⟨19, 247, 3, 3042486, 3304614, 12465970231, 11850491995, 0⟩, ⟨54, 258, 3, 3304615, 3667616, 19301225905, 18117249592, 0⟩, ⟨0, 183, 2, 3667617, 4243037, 2778138911, 2487673715, 0⟩, ⟨13, 210, 2, 4243038, 5205067, 11138347631, 10856840779, 0⟩, ⟨5, 264, 2, 5205068, 6000000, 54491435, 0, 0⟩]
private def mask_g8_1_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 54))))))
private def pSt_g8_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (146256, 14569280, 5932608, 1697904208)
  | 5 => (374863, 56368973, 19461060, 10082091675)
  | 13 => (218880, 25124574, 10154748, 3375758994)
  | 14 => (289710, 41498016, 13369062, 7118306790)
  | 19 => (316160, 44543980, 15576808, 7455620900)
  | 54 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_22 : checkProfileCanon false 22 8 1 ivs_g8_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_22) (mask := mask_g8_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_19.symm | inr hi => subst hi; exact hpT_g8_1_54.symm)
    (by intro i hi; unfold mask_g8_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_22_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_22_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_22_19.symm | inr hi => subst hi; exact hst_g8_1_22_54.symm)
    (by decide +kernel)

private theorem hst_g8_1_23_0 : statsWU 168 63 31 = (145200, 14390816, 5888432, 1667743792) := groupStats_168_63_31
private theorem hst_g8_1_23_5 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) := groupStats_261_80_42
private theorem hst_g8_1_23_13 : statsWU 194 72 35 = (217512, 24857814, 10089330, 3323740794) := groupStats_194_72_35
private theorem hst_g8_1_23_19 : statsWU 244 76 37 = (314640, 44171580, 15500067, 7364382900) := groupStats_244_76_37
private def ivs_g8_1_23 : List AQInterval := [⟨19, 248, 3, 3001625, 3247030, 31400876828, 29915995862, 0⟩, ⟨19, 252, 3, 3247031, 3570024, 2762384651, 2142321645, 0⟩, ⟨0, 180, 2, 3570025, 3969862, 3819171716, 3640528414, 0⟩, ⟨13, 205, 2, 3969863, 4708063, 30268743395, 29677868004, 0⟩, ⟨13, 217, 2, 4708064, 5714276, 0, 0, 0⟩, ⟨5, 265, 2, 5714277, 6000000, 0, 0, 0⟩]
private def mask_g8_1_23 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19))))
private def pSt_g8_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (145200, 14390816, 5888432, 1667743792)
  | 5 => (373182, 55928551, 19371680, 9966701111)
  | 13 => (217512, 24857814, 10089330, 3323740794)
  | 19 => (314640, 44171580, 15500067, 7364382900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_23 : checkProfileCanon false 23 8 1 ivs_g8_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_23) (mask := mask_g8_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_19.symm)
    (by intro i hi; unfold mask_g8_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_23_13.symm | inr hi => subst hi; exact hst_g8_1_23_19.symm)
    (by decide +kernel)

private theorem hst_g8_1_24_0 : statsWU 167 63 31 = (144144, 14213408, 5844256, 1637939248) := groupStats_167_63_31
private theorem hst_g8_1_24_5 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) := groupStats_260_80_42
private theorem hst_g8_1_24_13 : statsWU 193 72 35 = (216144, 24592422, 10023912, 3272254746) := groupStats_193_72_35
private theorem hst_g8_1_24_19 : statsWU 243 76 37 = (313120, 43800700, 15423326, 7273888180) := groupStats_243_76_37
private theorem hst_g8_1_24_54 : statsWU 250 83 42 = (378357, 54873805, 20329239, 9398996803) := groupStats_250_83_42
private def ivs_g8_1_24 : List AQInterval := [⟨19, 251, 3, 3132696, 3467660, 10914451498, 9900178754, 0⟩, ⟨54, 262, 3, 3467661, 3858587, 13488597894, 12729770708, 0⟩, ⟨0, 185, 2, 3858588, 4364303, 0, 0, 0⟩, ⟨13, 211, 2, 4364304, 5317091, 0, 0, 0⟩, ⟨5, 268, 2, 5317092, 6000000, 52710699142, 52097706186, 0⟩]
private def mask_g8_1_24 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 54)))))
private def pSt_g8_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144144, 14213408, 5844256, 1637939248)
  | 5 => (371501, 55489810, 19282300, 9852189710)
  | 13 => (216144, 24592422, 10023912, 3272254746)
  | 19 => (313120, 43800700, 15423326, 7273888180)
  | 54 => (378357, 54873805, 20329239, 9398996803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_24 : checkProfileCanon false 24 8 1 ivs_g8_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_24) (mask := mask_g8_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_19.symm | inr hi => subst hi; exact hpT_g8_1_54.symm)
    (by intro i hi; unfold mask_g8_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_24_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_24_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_24_19.symm | inr hi => subst hi; exact hst_g8_1_24_54.symm)
    (by decide +kernel)

private theorem hst_g8_1_25_5 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) := groupStats_259_80_42
private theorem hst_g8_1_25_13 : statsWU 192 72 35 = (214776, 24328398, 9958494, 3221298114) := groupStats_192_72_35
private theorem hst_g8_1_25_54 : statsWU 249 83 42 = (376551, 54422305, 20229608, 9286121803) := groupStats_249_83_42
private def ivs_g8_1_25 : List AQInterval := [⟨54, 259, 3, 3263767, 3648043, 29898391601, 28844465947, 0⟩, ⟨54, 265, 3, 3648044, 4021201, 0, 0, 0⟩, ⟨13, 205, 2, 4021202, 4721233, 23130377605, 22741247328, 0⟩, ⟨13, 217, 2, 4721234, 5693525, 0, 0, 0⟩, ⟨5, 267, 2, 5693526, 6000000, 0, 0, 0⟩]
private def mask_g8_1_25 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369820, 55052750, 19192920, 9738554110)
  | 13 => (214776, 24328398, 9958494, 3221298114)
  | 54 => (376551, 54422305, 20229608, 9286121803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_25 : checkProfileCanon false 25 8 1 ivs_g8_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_25) (mask := mask_g8_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_54.symm)
    (by intro i hi; unfold mask_g8_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_25_13.symm | inr hi => subst hi; exact hst_g8_1_25_54.symm)
    (by decide +kernel)

private theorem hst_g8_1_26_0 : statsWU 165 63 31 = (142032, 13861760, 5755904, 1579389328) := groupStats_165_63_31
private theorem hst_g8_1_26_13 : statsWU 191 72 35 = (213408, 24065742, 9893076, 3170868162) := groupStats_191_72_35
private theorem hst_g8_1_26_54 : statsWU 248 83 42 = (374745, 53972611, 20129977, 9174147997) := groupStats_248_83_42
private def ivs_g8_1_26 : List AQInterval := [⟨54, 263, 3, 3394838, 3871692, 14593288013, 13846891174, 0⟩, ⟨0, 185, 2, 3871693, 4320573, 0, 0, 0⟩, ⟨13, 210, 2, 4320574, 5217620, 1172639725, 895690407, 0⟩, ⟨0, 166, 1, 5217621, 6000000, 56962398051, 56751949991, 0⟩]
private def mask_g8_1_26 (i : Nat) : Bool := (i == 0) || ((i == 13) || ((i == 54)))
private def pSt_g8_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (142032, 13861760, 5755904, 1579389328)
  | 13 => (213408, 24065742, 9893076, 3170868162)
  | 54 => (374745, 53972611, 20129977, 9174147997)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_26 : checkProfileCanon false 26 8 1 ivs_g8_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_26) (mask := mask_g8_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_54.symm)
    (by intro i hi; unfold mask_g8_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_26_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_26_13.symm | inr hi => subst hi; exact hst_g8_1_26_54.symm)
    (by decide +kernel)

private theorem hst_g8_1_27_5 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) := groupStats_257_80_42
private theorem hst_g8_1_27_13 : statsWU 190 72 35 = (212040, 23804454, 9827658, 3120962154) := groupStats_190_72_35
private theorem hst_g8_1_27_54 : statsWU 247 83 42 = (372939, 53524723, 20030346, 9063071773) := groupStats_247_83_42
private def ivs_g8_1_27 : List AQInterval := [⟨54, 266, 3, 3525909, 4032418, 0, 0, 0⟩, ⟨13, 205, 2, 4032419, 4665496, 27957805986, 27563659320, 0⟩, ⟨13, 216, 2, 4665497, 5611139, 0, 0, 0⟩, ⟨5, 268, 2, 5611140, 6000000, 10562993225, 10041414667, 0⟩]
private def mask_g8_1_27 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366458, 54183673, 19014160, 9513896865)
  | 13 => (212040, 23804454, 9827658, 3120962154)
  | 54 => (372939, 53524723, 20030346, 9063071773)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_27 : checkProfileCanon false 27 8 1 ivs_g8_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_27) (mask := mask_g8_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_54.symm)
    (by intro i hi; unfold mask_g8_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_27_13.symm | inr hi => subst hi; exact hst_g8_1_27_54.symm)
    (by decide +kernel)

private theorem hst_g8_1_28_5 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) := groupStats_256_80_42
private theorem hst_g8_1_28_13 : statsWU 189 72 35 = (210672, 23544534, 9762240, 3071577354) := groupStats_189_72_35
private theorem hst_g8_1_28_58 : statsWU 246 83 41 = (371133, 53078641, 19930715, 8952889519) := groupStats_246_83_41
private def ivs_g8_1_28 : List AQInterval := [⟨58, 269, 3, 3656980, 4117728, 0, 0, 0⟩, ⟨13, 206, 2, 4117729, 4795575, 17489657518, 17044512237, 0⟩, ⟨13, 218, 2, 4795576, 5717758, 0, 0, 0⟩, ⟨5, 268, 2, 5717759, 6000000, 0, 0, 0⟩]
private def mask_g8_1_28 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 58)))
private def pSt_g8_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364777, 53751656, 18924780, 9402868496)
  | 13 => (210672, 23544534, 9762240, 3071577354)
  | 58 => (371133, 53078641, 19930715, 8952889519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_28 : checkProfileCanon false 28 8 1 ivs_g8_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_28) (mask := mask_g8_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_28_13.symm | inr hi => subst hi; exact hst_g8_1_28_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_29_5 : statsWU 255 80 42 = (363096, 53321320, 18835400, 9292702480) := groupStats_255_80_42
private theorem hst_g8_1_29_13 : statsWU 188 72 35 = (209304, 23285982, 9696822, 3022711026) := groupStats_188_72_35
private theorem hst_g8_1_29_36 : statsWU 276 92 46 = (510279, 81748463, 30400963, 15458995083) := groupStats_276_92_46
private def ivs_g8_1_29 : List AQInterval := [⟨36, 289, 3, 3788051, 4159104, 69130022200, 67376051342, 0⟩, ⟨13, 207, 2, 4159105, 4839075, 20601683468, 20103660427, 0⟩, ⟨13, 218, 2, 4839076, 5704535, 0, 0, 0⟩, ⟨5, 268, 2, 5704536, 6000000, 2338139681, 1822347804, 0⟩]
private def mask_g8_1_29 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g8_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (363096, 53321320, 18835400, 9292702480)
  | 13 => (209304, 23285982, 9696822, 3022711026)
  | 36 => (510279, 81748463, 30400963, 15458995083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_29 : checkProfileCanon false 29 8 1 ivs_g8_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_29) (mask := mask_g8_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_29_13.symm | inr hi => subst hi; exact hst_g8_1_29_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_30_13 : statsWU 187 72 35 = (207936, 23028798, 9631404, 2974360434) := groupStats_187_72_35
private theorem hst_g8_1_30_36 : statsWU 275 92 46 = (508070, 81138779, 30265838, 15290722299) := groupStats_275_92_46
private theorem hst_g8_1_30_58 : statsWU 244 83 41 = (367521, 52191895, 19731453, 8735192473) := groupStats_244_83_41
private def ivs_g8_1_30 : List AQInterval := [⟨36, 294, 3, 3919122, 4445430, 53745140754, 52190697830, 0⟩, ⟨13, 212, 2, 4445431, 5313470, 1379272614, 1027899488, 0⟩, ⟨58, 261, 2, 5313471, 6000000, 52810823733, 52190672269, 0⟩]
private def mask_g8_1_30 (i : Nat) : Bool := (i == 13) || ((i == 36) || ((i == 58)))
private def pSt_g8_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (207936, 23028798, 9631404, 2974360434)
  | 36 => (508070, 81138779, 30265838, 15290722299)
  | 58 => (367521, 52191895, 19731453, 8735192473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_30 : checkProfileCanon false 30 8 1 ivs_g8_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_30) (mask := mask_g8_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_36.symm | inr hi => subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_30_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_30_36.symm | inr hi => subst hi; exact hst_g8_1_30_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_31_5 : statsWU 253 80 42 = (359734, 52465691, 18656640, 9074944059) := groupStats_253_80_42
private theorem hst_g8_1_31_13 : statsWU 186 72 35 = (206568, 22772982, 9565986, 2926522842) := groupStats_186_72_35
private theorem hst_g8_1_31_36 : statsWU 274 92 46 = (505861, 80531304, 30130713, 15123666674) := groupStats_274_92_46
private def ivs_g8_1_31 : List AQInterval := [⟨36, 297, 3, 4050193, 4638363, 29666434191, 28432361817, 0⟩, ⟨13, 215, 2, 4638364, 5498999, 0, 0, 0⟩, ⟨5, 269, 2, 5499000, 6000000, 43438502706, 42603540726, 0⟩]
private def mask_g8_1_31 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g8_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359734, 52465691, 18656640, 9074944059)
  | 13 => (206568, 22772982, 9565986, 2926522842)
  | 36 => (505861, 80531304, 30130713, 15123666674)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_31 : checkProfileCanon false 31 8 1 ivs_g8_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_31) (mask := mask_g8_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_36.symm)
    (by intro i hi; unfold mask_g8_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_1_31_13.symm | inr hi => subst hi; exact hst_g8_1_31_36.symm)
    (by decide +kernel)

private theorem hst_g8_1_32_5 : statsWU 252 80 42 = (358053, 52040398, 18567260, 8967344930) := groupStats_252_80_42
private theorem hst_g8_1_32_13 : statsWU 185 72 35 = (205200, 22518534, 9500568, 2879195514) := groupStats_185_72_35
private def ivs_g8_1_32 : List AQInterval := [⟨13, 209, 2, 4181264, 4850928, 29963368845, 29413939043, 0⟩, ⟨13, 218, 2, 4850929, 5658381, 0, 0, 0⟩, ⟨5, 268, 2, 5658382, 6000000, 13065801073, 12539036793, 0⟩]
private def mask_g8_1_32 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (358053, 52040398, 18567260, 8967344930)
  | 13 => (205200, 22518534, 9500568, 2879195514)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_32 : checkProfileCanon false 32 8 1 ivs_g8_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_32) (mask := mask_g8_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_32_5.symm | inr hi => subst hi; exact hst_g8_1_32_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_33_5 : statsWU 251 80 42 = (356372, 51616786, 18477880, 8860594706) := groupStats_251_80_42
private theorem hst_g8_1_33_13 : statsWU 184 72 35 = (203832, 22265454, 9435150, 2832375714) := groupStats_184_72_35
private def ivs_g8_1_33 : List AQInterval := [⟨13, 212, 2, 4312335, 5151219, 16598186357, 16223259871, 0⟩, ⟨13, 222, 2, 5151220, 5826923, 0, 0, 0⟩, ⟨5, 269, 2, 5826924, 6000000, 0, 0, 0⟩]
private def mask_g8_1_33 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356372, 51616786, 18477880, 8860594706)
  | 13 => (203832, 22265454, 9435150, 2832375714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_33 : checkProfileCanon false 33 8 1 ivs_g8_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_33) (mask := mask_g8_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_33_5.symm | inr hi => subst hi; exact hst_g8_1_33_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_34_13 : statsWU 183 72 35 = (202464, 22013742, 9369732, 2786060706) := groupStats_183_72_35
private theorem hst_g8_1_34_58 : statsWU 240 83 41 = (360297, 50440075, 19332929, 8310367093) := groupStats_240_83_41
private def ivs_g8_1_34 : List AQInterval := [⟨13, 214, 2, 4443406, 5372866, 2819221436, 2465720228, 0⟩, ⟨58, 261, 2, 5372867, 6000000, 41204745786, 40565861836, 0⟩]
private def mask_g8_1_34 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g8_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (202464, 22013742, 9369732, 2786060706)
  | 58 => (360297, 50440075, 19332929, 8310367093)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_34 : checkProfileCanon false 34 8 1 ivs_g8_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_34) (mask := mask_g8_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_34_13.symm | inr hi => subst hi; exact hst_g8_1_34_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_35_5 : statsWU 249 80 42 = (353010, 50774605, 18299120, 8649627525) := groupStats_249_80_42
private theorem hst_g8_1_35_13 : statsWU 182 72 35 = (201096, 21763398, 9304314, 2740247754) := groupStats_182_72_35
private def ivs_g8_1_35 : List AQInterval := [⟨13, 217, 2, 4574477, 5546030, 0, 0, 0⟩, ⟨5, 269, 2, 5546031, 6000000, 41879961952, 40955344083, 0⟩]
private def mask_g8_1_35 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (353010, 50774605, 18299120, 8649627525)
  | 13 => (201096, 21763398, 9304314, 2740247754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_35 : checkProfileCanon false 35 8 1 ivs_g8_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_35) (mask := mask_g8_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_35_5.symm | inr hi => subst hi; exact hst_g8_1_35_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_36_5 : statsWU 248 80 42 = (351329, 50356036, 18209740, 8545403844) := groupStats_248_80_42
private theorem hst_g8_1_36_13 : statsWU 181 72 35 = (199728, 21514422, 9238896, 2694934122) := groupStats_181_72_35
private def ivs_g8_1_36 : List AQInterval := [⟨13, 220, 2, 4705548, 5667657, 0, 0, 0⟩, ⟨5, 269, 2, 5667658, 6000000, 19067919681, 18533783451, 0⟩]
private def mask_g8_1_36 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (351329, 50356036, 18209740, 8545403844)
  | 13 => (199728, 21514422, 9238896, 2694934122)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_36 : checkProfileCanon false 36 8 1 ivs_g8_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_36) (mask := mask_g8_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_36_5.symm | inr hi => subst hi; exact hst_g8_1_36_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_37_5 : statsWU 247 80 42 = (349648, 49939148, 18120360, 8442015620) := groupStats_247_80_42
private theorem hst_g8_1_37_13 : statsWU 180 72 35 = (198360, 21266814, 9173478, 2650117074) := groupStats_180_72_35
private def ivs_g8_1_37 : List AQInterval := [⟨13, 222, 2, 4836619, 5700270, 0, 0, 0⟩, ⟨5, 269, 2, 5700271, 6000000, 16840270543, 16302112887, 0⟩]
private def mask_g8_1_37 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (349648, 49939148, 18120360, 8442015620)
  | 13 => (198360, 21266814, 9173478, 2650117074)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_37 : checkProfileCanon false 37 8 1 ivs_g8_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_37) (mask := mask_g8_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_37_5.symm | inr hi => subst hi; exact hst_g8_1_37_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_38_5 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) := groupStats_246_80_42
private theorem hst_g8_1_38_13 : statsWU 179 72 35 = (196992, 21020574, 9108060, 2605793874) := groupStats_179_72_35
private def ivs_g8_1_38 : List AQInterval := [⟨13, 222, 2, 4967690, 5638018, 0, 0, 0⟩, ⟨5, 269, 2, 5638019, 6000000, 29662419800, 28988075637, 0⟩]
private def mask_g8_1_38 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347967, 49523941, 18030980, 8339459491)
  | 13 => (196992, 21020574, 9108060, 2605793874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_38 : checkProfileCanon false 38 8 1 ivs_g8_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_38) (mask := mask_g8_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_13.symm)
    (by intro i hi; unfold mask_g8_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_38_5.symm | inr hi => subst hi; exact hst_g8_1_38_13.symm)
    (by decide +kernel)

private theorem hst_g8_1_39_13 : statsWU 178 72 35 = (195624, 20775702, 9042642, 2561961786) := groupStats_178_72_35
private theorem hst_g8_1_39_58 : statsWU 235 83 41 = (351267, 48290935, 18834774, 7798853713) := groupStats_235_83_41
private def ivs_g8_1_39 : List AQInterval := [⟨13, 221, 2, 5098761, 5551096, 0, 0, 0⟩, ⟨58, 261, 2, 5551097, 6000000, 9654072645, 9183279539, 0⟩]
private def mask_g8_1_39 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g8_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (195624, 20775702, 9042642, 2561961786)
  | 58 => (351267, 48290935, 18834774, 7798853713)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_39 : checkProfileCanon false 39 8 1 ivs_g8_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_39) (mask := mask_g8_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_13.symm | inr hi => subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_39_13.symm | inr hi => subst hi; exact hst_g8_1_39_58.symm)
    (by decide +kernel)

private theorem hst_g8_1_40_5 : statsWU 244 80 42 = (344605, 48698570, 17852220, 8136830070) := groupStats_244_80_42
private theorem hst_g8_1_40_20 : statsWU 183 75 37 = (217113, 23753743, 10453534, 3013775687) := groupStats_183_75_37
private def ivs_g8_1_40 : List AQInterval := [⟨20, 230, 2, 5229832, 5922989, 0, 0, 0⟩, ⟨5, 269, 2, 5922990, 6000000, 17796533686, 17058316405, 0⟩]
private def mask_g8_1_40 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g8_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344605, 48698570, 17852220, 8136830070)
  | 20 => (217113, 23753743, 10453534, 3013775687)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_40 : checkProfileCanon false 40 8 1 ivs_g8_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_40) (mask := mask_g8_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_1_5.symm | inr hi => subst hi; exact hpT_g8_1_20.symm)
    (by intro i hi; unfold mask_g8_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_1_40_5.symm | inr hi => subst hi; exact hst_g8_1_40_20.symm)
    (by decide +kernel)

private theorem hst_g8_1_41_58 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) := groupStats_233_83_41
private def ivs_g8_1_41 : List AQInterval := [⟨58, 262, 2, 5360903, 6000000, 66106351235, 65034836327, 0⟩]
private def mask_g8_1_41 (i : Nat) : Bool := (i == 58)
private def pSt_g8_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (347655, 47443921, 18635512, 7600228027)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_1_41 : checkProfileCanon false 41 8 1 ivs_g8_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_1) (ySt := yStLit) (pSt := pSt_g8_1_41) (mask := mask_g8_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_1_58.symm)
    (by intro i hi; unfold mask_g8_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_1_41_58.symm)
    (by decide +kernel)

theorem groupLo_8_1_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g8_1_7, hpr_g8_1_7⟩
  | 8 => exact ⟨ivs_g8_1_8, hpr_g8_1_8⟩
  | 9 => exact ⟨ivs_g8_1_9, hpr_g8_1_9⟩
  | 10 => exact ⟨ivs_g8_1_10, hpr_g8_1_10⟩
  | 11 => exact ⟨ivs_g8_1_11, hpr_g8_1_11⟩
  | 12 => exact ⟨ivs_g8_1_12, hpr_g8_1_12⟩
  | 13 => exact ⟨ivs_g8_1_13, hpr_g8_1_13⟩
  | 14 => exact ⟨ivs_g8_1_14, hpr_g8_1_14⟩
  | 15 => exact ⟨ivs_g8_1_15, hpr_g8_1_15⟩
  | 16 => exact ⟨ivs_g8_1_16, hpr_g8_1_16⟩
  | 17 => exact ⟨ivs_g8_1_17, hpr_g8_1_17⟩
  | 18 => exact ⟨ivs_g8_1_18, hpr_g8_1_18⟩
  | 19 => exact ⟨ivs_g8_1_19, hpr_g8_1_19⟩
  | 20 => exact ⟨ivs_g8_1_20, hpr_g8_1_20⟩
  | 21 => exact ⟨ivs_g8_1_21, hpr_g8_1_21⟩
  | 22 => exact ⟨ivs_g8_1_22, hpr_g8_1_22⟩
  | 23 => exact ⟨ivs_g8_1_23, hpr_g8_1_23⟩
  | 24 => exact ⟨ivs_g8_1_24, hpr_g8_1_24⟩
  | 25 => exact ⟨ivs_g8_1_25, hpr_g8_1_25⟩
  | 26 => exact ⟨ivs_g8_1_26, hpr_g8_1_26⟩
  | 27 => exact ⟨ivs_g8_1_27, hpr_g8_1_27⟩
  | 28 => exact ⟨ivs_g8_1_28, hpr_g8_1_28⟩
  | 29 => exact ⟨ivs_g8_1_29, hpr_g8_1_29⟩
  | 30 => exact ⟨ivs_g8_1_30, hpr_g8_1_30⟩
  | 31 => exact ⟨ivs_g8_1_31, hpr_g8_1_31⟩
  | 32 => exact ⟨ivs_g8_1_32, hpr_g8_1_32⟩
  | 33 => exact ⟨ivs_g8_1_33, hpr_g8_1_33⟩
  | 34 => exact ⟨ivs_g8_1_34, hpr_g8_1_34⟩
  | 35 => exact ⟨ivs_g8_1_35, hpr_g8_1_35⟩
  | 36 => exact ⟨ivs_g8_1_36, hpr_g8_1_36⟩
  | 37 => exact ⟨ivs_g8_1_37, hpr_g8_1_37⟩
  | 38 => exact ⟨ivs_g8_1_38, hpr_g8_1_38⟩
  | 39 => exact ⟨ivs_g8_1_39, hpr_g8_1_39⟩
  | 40 => exact ⟨ivs_g8_1_40, hpr_g8_1_40⟩
  | 41 => exact ⟨ivs_g8_1_41, hpr_g8_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
