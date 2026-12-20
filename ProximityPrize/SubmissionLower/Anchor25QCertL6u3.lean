import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g6_3_0 := baseRank_94_44
private abbrev pT_g6_3_0 := tailRank_94_44
private theorem hpT_g6_3_0 : buildWUTables 94 44 = (pB_g6_3_0, pT_g6_3_0) := rank_eq_94_44
private abbrev pB_g6_3_1 := baseRank_65_28
private abbrev pT_g6_3_1 := tailRank_65_28
private theorem hpT_g6_3_1 : buildWUTables 65 28 = (pB_g6_3_1, pT_g6_3_1) := rank_eq_65_28
private abbrev pB_g6_3_2 := baseRank_87_40
private abbrev pT_g6_3_2 := tailRank_87_40
private theorem hpT_g6_3_2 : buildWUTables 87 40 = (pB_g6_3_2, pT_g6_3_2) := rank_eq_87_40
private abbrev pB_g6_3_10 := baseRank_52_22
private abbrev pT_g6_3_10 := tailRank_52_22
private theorem hpT_g6_3_10 : buildWUTables 52 22 = (pB_g6_3_10, pT_g6_3_10) := rank_eq_52_22
private abbrev pB_g6_3_11 := baseRank_82_40
private abbrev pT_g6_3_11 := tailRank_82_40
private theorem hpT_g6_3_11 : buildWUTables 82 40 = (pB_g6_3_11, pT_g6_3_11) := rank_eq_82_40
private def pTbl_g6_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_3_0, pT_g6_3_0)
  | 1 => (pB_g6_3_1, pT_g6_3_1)
  | 2 => (pB_g6_3_2, pT_g6_3_2)
  | 10 => (pB_g6_3_10, pT_g6_3_10)
  | 11 => (pB_g6_3_11, pT_g6_3_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_3_3_2 : statsWU 297 87 40 = (500856, 84944128, 28229484, 17192593304) := groupStats_297_87_40
private theorem hst_g6_3_3_11 : statsWU 281 82 40 = (424883, 68147002, 22632861, 13048833922) := groupStats_281_82_40
private def ivs_g6_3_3 : List AQInterval := [⟨2, 252, 7, 385407, 920714, 2832028721, 1231092266, 0⟩, ⟨11, 243, 6, 920715, 1229945, 0, 0, 0⟩, ⟨11, 244, 5, 1229946, 1559501, 48038149612, 46786976993, 0⟩, ⟨11, 212, 1, 1559502, 6000000, 361961185214, 361663866341, 0⟩]
private def mask_g6_3_3 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (500856, 84944128, 28229484, 17192593304)
  | 11 => (424883, 68147002, 22632861, 13048833922)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_3 : checkProfileCanon false 3 6 3 ivs_g6_3_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_3) (mask := mask_g6_3_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_3_2.symm | inr hi => subst hi; exact hst_g6_3_3_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_4_2 : statsWU 296 87 40 = (498888, 84359632, 28115996, 17018997992) := groupStats_296_87_40
private theorem hst_g6_3_4_11 : statsWU 280 82 40 = (423120, 67651599, 22536798, 12909625679) := groupStats_280_82_40
private def ivs_g6_3_4 : List AQInterval := [⟨11, 237, 6, 516478, 971854, 58598173556, 56758880154, 0⟩, ⟨2, 256, 6, 971855, 1272320, 39457120859, 37288928255, 0⟩, ⟨11, 245, 5, 1272321, 1587638, 42845858729, 41195558466, 0⟩, ⟨11, 245, 4, 1587639, 2060354, 125812713100, 123003468990, 0⟩, ⟨11, 227, 2, 2060355, 6000000, 0, 0, 0⟩]
private def mask_g6_3_4 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (498888, 84359632, 28115996, 17018997992)
  | 11 => (423120, 67651599, 22536798, 12909625679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_4 : checkProfileCanon false 4 6 3 ivs_g6_3_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_4) (mask := mask_g6_3_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_4_2.symm | inr hi => subst hi; exact hst_g6_3_4_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_5_2 : statsWU 295 87 40 = (496920, 83777104, 28002508, 16846569704) := groupStats_295_87_40
private theorem hst_g6_3_5_11 : statsWU 279 82 40 = (421357, 67157959, 22440735, 12771406479) := groupStats_279_82_40
private def ivs_g6_3_5 : List AQInterval := [⟨11, 243, 6, 647549, 1143875, 34924609833, 33063151693, 0⟩, ⟨2, 262, 6, 1143876, 1442914, 0, 0, 0⟩, ⟨11, 251, 5, 1442915, 1797885, 30848859946, 29534328461, 0⟩, ⟨11, 237, 3, 1797886, 2460861, 206648356775, 206011068897, 0⟩, ⟨11, 229, 2, 2460862, 6000000, 0, 0, 0⟩]
private def mask_g6_3_5 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (496920, 83777104, 28002508, 16846569704)
  | 11 => (421357, 67157959, 22440735, 12771406479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_5 : checkProfileCanon false 5 6 3 ivs_g6_3_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_5) (mask := mask_g6_3_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_5_2.symm | inr hi => subst hi; exact hst_g6_3_5_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_6_2 : statsWU 294 87 40 = (494952, 83196544, 27889020, 16675304504) := groupStats_294_87_40
private theorem hst_g6_3_6_11 : statsWU 278 82 40 = (419594, 66666082, 22344672, 12634172796) := groupStats_278_82_40
private def ivs_g6_3_6 : List AQInterval := [⟨11, 247, 6, 778620, 1278632, 6924331776, 5748766103, 0⟩, ⟨2, 267, 6, 1278633, 1551470, 0, 0, 0⟩, ⟨11, 254, 5, 1551471, 1913014, 9081216144, 8100161887, 0⟩, ⟨11, 252, 4, 1913015, 2386289, 75427134297, 74626400928, 0⟩, ⟨11, 230, 2, 2386290, 6000000, 0, 0, 0⟩]
private def mask_g6_3_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (494952, 83196544, 27889020, 16675304504)
  | 11 => (419594, 66666082, 22344672, 12634172796)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_6 : checkProfileCanon false 6 6 3 ivs_g6_3_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_6) (mask := mask_g6_3_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_6_2.symm | inr hi => subst hi; exact hst_g6_3_6_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_7_2 : statsWU 293 87 40 = (492984, 82617952, 27775532, 16505198456) := groupStats_293_87_40
private theorem hst_g6_3_7_11 : statsWU 277 82 40 = (417831, 66175968, 22248609, 12497921104) := groupStats_277_82_40
private def ivs_g6_3_7 : List AQInterval := [⟨2, 262, 6, 909691, 1374377, 51942976442, 50086188324, 0⟩, ⟨11, 248, 5, 1374378, 1658984, 41398752438, 38513274061, 0⟩, ⟨11, 257, 5, 1658985, 2006835, 0, 0, 0⟩, ⟨11, 254, 4, 2006836, 2435745, 75452113435, 74332617893, 0⟩, ⟨11, 232, 2, 2435746, 6000000, 0, 0, 0⟩]
private def mask_g6_3_7 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (492984, 82617952, 27775532, 16505198456)
  | 11 => (417831, 66175968, 22248609, 12497921104)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_7 : checkProfileCanon false 7 6 3 ivs_g6_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_7) (mask := mask_g6_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_7_2.symm | inr hi => subst hi; exact hst_g6_3_7_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_8_2 : statsWU 292 87 40 = (491016, 82041328, 27662044, 16336247624) := groupStats_292_87_40
private theorem hst_g6_3_8_11 : statsWU 276 82 40 = (416068, 65687617, 22152546, 12362647877) := groupStats_276_82_40
private def ivs_g6_3_8 : List AQInterval := [⟨2, 268, 6, 1040762, 1516416, 21200355027, 19827308459, 0⟩, ⟨11, 253, 5, 1516417, 1828570, 29702949327, 28113684046, 0⟩, ⟨2, 274, 5, 1828571, 2187894, 40036584179, 38406298219, 0⟩, ⟨11, 259, 4, 2187895, 2647481, 63663595491, 62537331622, 0⟩, ⟨11, 233, 2, 2647482, 6000000, 0, 0, 0⟩]
private def mask_g6_3_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (491016, 82041328, 27662044, 16336247624)
  | 11 => (416068, 65687617, 22152546, 12362647877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_8 : checkProfileCanon false 8 6 3 ivs_g6_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_8) (mask := mask_g6_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_8_2.symm | inr hi => subst hi; exact hst_g6_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_9_2 : statsWU 291 87 40 = (489048, 81466672, 27548556, 16168448072) := groupStats_291_87_40
private theorem hst_g6_3_9_11 : statsWU 275 82 40 = (414305, 65201029, 22056483, 12228349589) := groupStats_275_82_40
private def ivs_g6_3_9 : List AQInterval := [⟨2, 271, 6, 1171833, 1564063, 0, 0, 0⟩, ⟨11, 254, 5, 1564064, 1878814, 10318480025, 9336577741, 0⟩, ⟨2, 275, 5, 1878815, 2236911, 5623491433, 3720463683, 0⟩, ⟨11, 259, 4, 2236912, 2663479, 41906101780, 40961254931, 0⟩, ⟨11, 235, 2, 2663480, 6000000, 0, 0, 0⟩]
private def mask_g6_3_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (489048, 81466672, 27548556, 16168448072)
  | 11 => (414305, 65201029, 22056483, 12228349589)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_9 : checkProfileCanon false 9 6 3 ivs_g6_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_9) (mask := mask_g6_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_9_2.symm | inr hi => subst hi; exact hst_g6_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_10_0 : statsWU 295 94 44 = (571455, 97276635, 34766235, 19621311345) := groupStats_295_94_44
private theorem hst_g6_3_10_2 : statsWU 290 87 40 = (487080, 80893984, 27435068, 16001795864) := groupStats_290_87_40
private theorem hst_g6_3_10_11 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) := groupStats_274_82_40
private def ivs_g6_3_10 : List AQInterval := [⟨0, 276, 6, 1302904, 1650428, 47581913010, 45242582907, 0⟩, ⟨11, 257, 5, 1650429, 1965840, 5896417636, 4896286223, 0⟩, ⟨2, 278, 5, 1965841, 2298805, 24883795193, 8853187896, 0⟩, ⟨11, 261, 4, 2298806, 2729715, 46853122351, 45648577565, 0⟩, ⟨0, 253, 2, 2729716, 4437312, 616609882631, 615950992258, 0⟩, ⟨0, 294, 3, 4437313, 6000000, 0, 0, 0⟩]
private def mask_g6_3_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (571455, 97276635, 34766235, 19621311345)
  | 2 => (487080, 80893984, 27435068, 16001795864)
  | 11 => (412542, 64716204, 21960420, 12095022714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_10 : checkProfileCanon false 10 6 3 ivs_g6_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_10) (mask := mask_g6_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_10_2.symm | inr hi => subst hi; exact hst_g6_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_11_0 : statsWU 294 94 44 = (569160, 96599610, 34623060, 19421588970) := groupStats_294_94_44
private theorem hst_g6_3_11_2 : statsWU 289 87 40 = (485112, 80323264, 27321580, 15836287064) := groupStats_289_87_40
private theorem hst_g6_3_11_11 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) := groupStats_273_82_40
private def ivs_g6_3_11 : List AQInterval := [⟨11, 255, 5, 1433975, 1825964, 37397445986, 36090441781, 0⟩, ⟨2, 274, 5, 1825965, 2150277, 48357974723, 46757622414, 0⟩, ⟨0, 286, 5, 2150278, 2501034, 14312995800, 12951760808, 0⟩, ⟨11, 266, 4, 2501035, 2979856, 15159882221, 14129074856, 0⟩, ⟨11, 238, 2, 2979857, 6000000, 14116430237, 13685384887, 0⟩]
private def mask_g6_3_11 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (569160, 96599610, 34623060, 19421588970)
  | 2 => (485112, 80323264, 27321580, 15836287064)
  | 11 => (410779, 64233142, 21864357, 11962663726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_11 : checkProfileCanon false 11 6 3 ivs_g6_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_11) (mask := mask_g6_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_11_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_11_2.symm | inr hi => subst hi; exact hst_g6_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_12_2 : statsWU 288 87 40 = (483144, 79754512, 27208092, 15671917736) := groupStats_288_87_40
private theorem hst_g6_3_12_11 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) := groupStats_272_82_40
private def ivs_g6_3_12 : List AQInterval := [⟨11, 260, 5, 1565046, 1998797, 17167822141, 16177946250, 0⟩, ⟨2, 279, 5, 1998798, 2325459, 6729186250, 5552812273, 0⟩, ⟨11, 261, 4, 2325460, 2704797, 46186564451, 44920345412, 0⟩, ⟨11, 271, 4, 2704798, 3191567, 0, 0, 0⟩, ⟨11, 239, 2, 3191568, 6000000, 0, 0, 0⟩]
private def mask_g6_3_12 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g6_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (483144, 79754512, 27208092, 15671917736)
  | 11 => (409016, 63751843, 21768294, 11831269099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_12 : checkProfileCanon false 12 6 3 ivs_g6_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_12) (mask := mask_g6_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_12_2.symm | inr hi => subst hi; exact hst_g6_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_13_0 : statsWU 292 94 44 = (564570, 95252445, 34336710, 19026194895) := groupStats_292_94_44
private theorem hst_g6_3_13_11 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) := groupStats_271_82_40
private def ivs_g6_3_13 : List AQInterval := [⟨11, 264, 5, 1696117, 2119159, 0, 0, 0⟩, ⟨0, 285, 5, 2119160, 2439027, 32839126158, 31487038829, 0⟩, ⟨11, 264, 4, 2439028, 2842645, 33957108464, 31846340930, 0⟩, ⟨0, 289, 4, 2842646, 3347569, 92400193457, 90729002422, 0⟩, ⟨0, 254, 2, 3347570, 6000000, 80242102503, 79714419576, 0⟩]
private def mask_g6_3_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (564570, 95252445, 34336710, 19026194895)
  | 11 => (407253, 63272307, 21672231, 11700835307)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_13 : checkProfileCanon false 13 6 3 ivs_g6_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_13) (mask := mask_g6_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_13_0.symm | inr hi => subst hi; exact hst_g6_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_14_0 : statsWU 291 94 44 = (562275, 94582305, 34193535, 18830514015) := groupStats_291_94_44
private theorem hst_g6_3_14_2 : statsWU 286 87 40 = (479208, 78622912, 26981116, 15346581752) := groupStats_286_87_40
private theorem hst_g6_3_14_11 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private def ivs_g6_3_14 : List AQInterval := [⟨2, 279, 5, 1827188, 2239598, 44769571522, 43143456910, 0⟩, ⟨0, 289, 5, 2239599, 2567745, 12034570451, 10612336539, 0⟩, ⟨11, 267, 4, 2567746, 2992033, 12600201530, 11672082223, 0⟩, ⟨0, 293, 4, 2992034, 3537516, 55660628202, 54316739373, 0⟩, ⟨0, 255, 2, 3537517, 6000000, 9919528562, 9457815401, 0⟩]
private def mask_g6_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (562275, 94582305, 34193535, 18830514015)
  | 2 => (479208, 78622912, 26981116, 15346581752)
  | 11 => (405490, 62794534, 21576168, 11571358824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_14 : checkProfileCanon false 14 6 3 ivs_g6_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_14) (mask := mask_g6_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_14_2.symm | inr hi => subst hi; exact hst_g6_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_15_0 : statsWU 290 94 44 = (559980, 93914460, 34050360, 18636171120) := groupStats_290_94_44
private theorem hst_g6_3_15_2 : statsWU 285 87 40 = (477240, 78060064, 26867628, 15185607224) := groupStats_285_87_40
private theorem hst_g6_3_15_11 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) := groupStats_269_82_40
private def ivs_g6_3_15 : List AQInterval := [⟨2, 283, 5, 1958259, 2379624, 7803810443, 6641472998, 0⟩, ⟨0, 294, 5, 2379625, 2717401, 0, 0, 0⟩, ⟨11, 271, 4, 2717402, 3147810, 5920102981, 5115177210, 0⟩, ⟨0, 297, 4, 3147811, 3723913, 16494028649, 15408742265, 0⟩, ⟨0, 256, 2, 3723914, 6000000, 49441442511, 49061649990, 0⟩]
private def mask_g6_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g6_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (559980, 93914460, 34050360, 18636171120)
  | 2 => (477240, 78060064, 26867628, 15185607224)
  | 11 => (403727, 62318524, 21480105, 11442836124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_15 : checkProfileCanon false 15 6 3 ivs_g6_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_15) (mask := mask_g6_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_2.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_15_2.symm | inr hi => subst hi; exact hst_g6_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_16_0 : statsWU 289 94 44 = (557685, 93248910, 33907185, 18443161620) := groupStats_289_94_44
private theorem hst_g6_3_16_11 : statsWU 268 82 40 = (401964, 61844277, 21384042, 11315263681) := groupStats_268_82_40
private def ivs_g6_3_16 : List AQInterval := [⟨0, 288, 5, 2089330, 2479101, 46480297218, 43763724414, 0⟩, ⟨11, 264, 4, 2479102, 2805373, 31360876919, 30362704969, 0⟩, ⟨11, 273, 4, 2805374, 3223348, 0, 0, 0⟩, ⟨0, 299, 4, 3223349, 3804891, 7154224038, 5722273914, 0⟩, ⟨0, 263, 2, 3804892, 6000000, 239574475749, 238979943296, 0⟩]
private def mask_g6_3_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (557685, 93248910, 33907185, 18443161620)
  | 11 => (401964, 61844277, 21384042, 11315263681)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_16 : checkProfileCanon false 16 6 3 ivs_g6_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_16) (mask := mask_g6_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_16_0.symm | inr hi => subst hi; exact hst_g6_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_17_0 : statsWU 288 94 44 = (555390, 92585655, 33764010, 18251480925) := groupStats_288_94_44
private theorem hst_g6_3_17_10 : statsWU 163 52 22 = (98394, 9254027, 3272854, 1032571591) := groupStats_163_52_22
private theorem hst_g6_3_17_11 : statsWU 267 82 40 = (400201, 61371793, 21287979, 11188637969) := groupStats_267_82_40
private def ivs_g6_3_17 : List AQInterval := [⟨0, 294, 5, 2220401, 2658460, 19179281311, 17798241249, 0⟩, ⟨11, 269, 4, 2658461, 3030609, 13603920582, 12810199370, 0⟩, ⟨0, 293, 4, 3030610, 3524252, 37439812009, 36041418980, 0⟩, ⟨10, 173, 2, 3524253, 4119926, 0, 0, 0⟩, ⟨10, 149, 1, 4119927, 6000000, 0, 0, 0⟩]
private def mask_g6_3_17 (i : Nat) : Bool := (i == 0) || ((i == 10) || ((i == 11)))
private def pSt_g6_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (555390, 92585655, 33764010, 18251480925)
  | 10 => (98394, 9254027, 3272854, 1032571591)
  | 11 => (400201, 61371793, 21287979, 11188637969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_17 : checkProfileCanon false 17 6 3 ivs_g6_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_17) (mask := mask_g6_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_10.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_17_10.symm | inr hi => subst hi; exact hst_g6_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_18_0 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) := groupStats_287_94_44
private theorem hst_g6_3_18_11 : statsWU 266 82 40 = (398438, 60901072, 21191916, 11062955462) := groupStats_266_82_40
private def ivs_g6_3_18 : List AQInterval := [⟨0, 299, 5, 2351472, 2761497, 0, 0, 0⟩, ⟨11, 272, 4, 2761498, 3122375, 15704511119, 14883860967, 0⟩, ⟨0, 296, 4, 3122376, 3636583, 43389964788, 42307856662, 0⟩, ⟨11, 270, 3, 3636584, 4236946, 64426359993, 63025490278, 0⟩, ⟨11, 248, 2, 4236947, 6000000, 0, 0, 0⟩]
private def mask_g6_3_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g6_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (553095, 91924695, 33620835, 18061124445)
  | 11 => (398438, 60901072, 21191916, 11062955462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_18 : checkProfileCanon false 18 6 3 ivs_g6_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_18) (mask := mask_g6_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_18_0.symm | inr hi => subst hi; exact hst_g6_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_19_0 : statsWU 286 94 44 = (550800, 91266030, 33477660, 17872087590) := groupStats_286_94_44
private theorem hst_g6_3_19_1 : statsWU 191 65 28 = (175769, 19537358, 7316033, 2560924576) := groupStats_191_65_28
private theorem hst_g6_3_19_10 : statsWU 161 52 22 = (96968, 9022302, 3224140, 994915922) := groupStats_161_52_22
private theorem hst_g6_3_19_11 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) := groupStats_265_82_40
private def ivs_g6_3_19 : List AQInterval := [⟨0, 297, 5, 2482543, 2707291, 0, 0, 0⟩, ⟨11, 270, 4, 2707292, 3043751, 9841538802, 9039943177, 0⟩, ⟨0, 294, 4, 3043752, 3500595, 87721109629, 86285196852, 0⟩, ⟨10, 173, 2, 3500596, 4059904, 4442177989, 4266344349, 0⟩, ⟨1, 202, 2, 4059905, 4994738, 32464095054, 32234626288, 0⟩, ⟨1, 213, 2, 4994739, 6000000, 0, 0, 0⟩]
private def mask_g6_3_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550800, 91266030, 33477660, 17872087590)
  | 1 => (175769, 19537358, 7316033, 2560924576)
  | 10 => (96968, 9022302, 3224140, 994915922)
  | 11 => (396675, 60432114, 21095853, 10938212634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_19 : checkProfileCanon false 19 6 3 ivs_g6_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_19) (mask := mask_g6_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_10.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_19_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_19_10.symm | inr hi => subst hi; exact hst_g6_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_20_0 : statsWU 285 94 44 = (548505, 90609660, 33334485, 17684365770) := groupStats_285_94_44
private theorem hst_g6_3_20_1 : statsWU 190 65 28 = (174667, 19326876, 7268850, 2520722514) := groupStats_190_65_28
private theorem hst_g6_3_20_11 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private def ivs_g6_3_20 : List AQInterval := [⟨11, 269, 4, 2613614, 2929368, 29076183163, 27631471552, 0⟩, ⟨0, 290, 4, 2929369, 3289681, 113553681329, 111408593323, 0⟩, ⟨0, 300, 4, 3289682, 3812023, 0, 0, 0⟩, ⟨1, 197, 2, 3812024, 4481672, 52235818070, 51738923961, 0⟩, ⟨1, 173, 1, 4481673, 6000000, 150207511440, 150122500951, 0⟩]
private def mask_g6_3_20 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (548505, 90609660, 33334485, 17684365770)
  | 1 => (174667, 19326876, 7268850, 2520722514)
  | 11 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_20 : checkProfileCanon false 20 6 3 ivs_g6_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_20) (mask := mask_g6_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_20_1.symm | inr hi => subst hi; exact hst_g6_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_21_0 : statsWU 284 94 44 = (546210, 89955585, 33191310, 17497954395) := groupStats_284_94_44
private theorem hst_g6_3_21_1 : statsWU 189 65 28 = (173565, 19117496, 7221667, 2480940314) := groupStats_189_65_28
private theorem hst_g6_3_21_10 : statsWU 159 52 22 = (95542, 8793429, 3175426, 958181449) := groupStats_159_52_22
private theorem hst_g6_3_21_11 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g6_3_21 : List AQInterval := [⟨11, 274, 4, 2744685, 3127694, 16165667430, 15353744795, 0⟩, ⟨0, 296, 4, 3127695, 3592192, 54653862972, 52879661993, 0⟩, ⟨10, 174, 2, 3592193, 4105110, 3078502268, 2974377864, 0⟩, ⟨1, 202, 2, 4105111, 4990869, 27411169528, 27173084386, 0⟩, ⟨1, 216, 2, 4990870, 6000000, 0, 0, 0⟩]
private def mask_g6_3_21 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10) || ((i == 11))))
private def pSt_g6_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (546210, 89955585, 33191310, 17497954395)
  | 1 => (173565, 19117496, 7221667, 2480940314)
  | 10 => (95542, 8793429, 3175426, 958181449)
  | 11 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_21 : checkProfileCanon false 21 6 3 ivs_g6_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_21) (mask := mask_g6_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_10.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_21_1.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_21_10.symm | inr hi => subst hi; exact hst_g6_3_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_22_0 : statsWU 283 94 44 = (543915, 89303805, 33048135, 17312848875) := groupStats_283_94_44
private theorem hst_g6_3_22_1 : statsWU 188 65 28 = (172463, 18909218, 7174484, 2441575772) := groupStats_188_65_28
private theorem hst_g6_3_22_11 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g6_3_22 : List AQInterval := [⟨11, 277, 4, 2875756, 3258047, 0, 0, 0⟩, ⟨0, 299, 4, 3258048, 3752668, 1519484758, 449798542, 0⟩, ⟨11, 271, 3, 3752669, 4292413, 46741147996, 45792649408, 0⟩, ⟨1, 205, 2, 4292414, 5240492, 17914134634, 17702026898, 0⟩, ⟨1, 216, 2, 5240493, 6000000, 0, 0, 0⟩]
private def mask_g6_3_22 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 11)))
private def pSt_g6_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543915, 89303805, 33048135, 17312848875)
  | 1 => (172463, 18909218, 7174484, 2441575772)
  | 11 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_22 : checkProfileCanon false 22 6 3 ivs_g6_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_22) (mask := mask_g6_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g6_3_1.symm | inr hi => subst hi; exact hpT_g6_3_11.symm)
    (by intro i hi; unfold mask_g6_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g6_3_22_1.symm | inr hi => subst hi; exact hst_g6_3_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_3_23_0 : statsWU 282 94 44 = (541620, 88654320, 32904960, 17129044620) := groupStats_282_94_44
private theorem hst_g6_3_23_1 : statsWU 187 65 28 = (171361, 18702042, 7127301, 2402626684) := groupStats_187_65_28
private def ivs_g6_3_23 : List AQInterval := [⟨0, 294, 4, 3006827, 3445866, 88602299038, 84128661352, 0⟩, ⟨0, 305, 4, 3445867, 3954696, 9488112951, 8365632585, 0⟩, ⟨1, 199, 2, 3954697, 4682963, 39493894760, 39134956771, 0⟩, ⟨1, 211, 2, 4682964, 5708181, 701725814, 518806574, 0⟩, ⟨1, 217, 2, 5708182, 6000000, 0, 0, 0⟩]
private def mask_g6_3_23 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541620, 88654320, 32904960, 17129044620)
  | 1 => (171361, 18702042, 7127301, 2402626684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_23 : checkProfileCanon false 23 6 3 ivs_g6_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_23) (mask := mask_g6_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_23_0.symm | inr hi => subst hi; exact hst_g6_3_23_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_24_0 : statsWU 281 94 44 = (539325, 88007130, 32761785, 16946537040) := groupStats_281_94_44
private theorem hst_g6_3_24_1 : statsWU 186 65 28 = (170259, 18495968, 7080118, 2364090846) := groupStats_186_65_28
private def ivs_g6_3_24 : List AQInterval := [⟨0, 299, 4, 3137898, 3678618, 50352694984, 49037427024, 0⟩, ⟨0, 310, 4, 3678619, 4116736, 0, 0, 0⟩, ⟨1, 202, 2, 4116737, 4938771, 32292523885, 31939592485, 0⟩, ⟨0, 274, 2, 4938772, 6000000, 294104916954, 293554439124, 0⟩]
private def mask_g6_3_24 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (539325, 88007130, 32761785, 16946537040)
  | 1 => (170259, 18495968, 7080118, 2364090846)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_24 : checkProfileCanon false 24 6 3 ivs_g6_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_24) (mask := mask_g6_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_24_0.symm | inr hi => subst hi; exact hst_g6_3_24_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_25_0 : statsWU 280 94 44 = (537030, 87362235, 32618610, 16765321545) := groupStats_280_94_44
private theorem hst_g6_3_25_1 : statsWU 185 65 28 = (169157, 18290996, 7032935, 2325966054) := groupStats_185_65_28
private def ivs_g6_3_25 : List AQInterval := [⟨0, 303, 4, 3268969, 3852155, 17283840695, 15714815478, 0⟩, ⟨1, 196, 2, 3852156, 4345587, 49308637274, 48678344336, 0⟩, ⟨1, 205, 2, 4345588, 5266751, 8227021090, 8011473755, 0⟩, ⟨1, 217, 2, 5266752, 6000000, 0, 0, 0⟩]
private def mask_g6_3_25 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (537030, 87362235, 32618610, 16765321545)
  | 1 => (169157, 18290996, 7032935, 2325966054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_25 : checkProfileCanon false 25 6 3 ivs_g6_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_25) (mask := mask_g6_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_25_0.symm | inr hi => subst hi; exact hst_g6_3_25_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_26_0 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) := groupStats_279_94_44
private def ivs_g6_3_26 : List AQInterval := [⟨0, 308, 4, 3400040, 4007902, 10792337449, 9695182022, 0⟩, ⟨0, 289, 3, 4007903, 4462271, 170104562044, 167707620339, 0⟩, ⟨0, 301, 3, 4462272, 5295409, 75020380914, 74087146651, 0⟩, ⟨0, 314, 3, 5295410, 6000000, 0, 0, 0⟩]
private def mask_g6_3_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534735, 86719635, 32475435, 16585393545)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_26 : checkProfileCanon false 26 6 3 ivs_g6_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_26) (mask := mask_g6_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_27_0 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) := groupStats_278_94_44
private def ivs_g6_3_27 : List AQInterval := [⟨0, 312, 4, 3531111, 4117467, 0, 0, 0⟩, ⟨0, 292, 3, 4117468, 4683150, 142435006870, 140881766412, 0⟩, ⟨0, 305, 3, 4683151, 5575438, 11123299346, 10324770598, 0⟩, ⟨0, 314, 3, 5575439, 6000000, 0, 0, 0⟩]
private def mask_g6_3_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532440, 86079330, 32332260, 16406748450)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_27 : checkProfileCanon false 27 6 3 ivs_g6_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_27) (mask := mask_g6_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_28_0 : statsWU 277 94 44 = (530145, 85441320, 32189085, 16229381670) := groupStats_277_94_44
private def ivs_g6_3_28 : List AQInterval := [⟨0, 314, 4, 3662182, 4115118, 0, 0, 0⟩, ⟨0, 292, 3, 4115119, 4636298, 164497606780, 162951234084, 0⟩, ⟨0, 304, 3, 4636299, 5491565, 29405618004, 28479827822, 0⟩, ⟨0, 314, 3, 5491566, 6000000, 0, 0, 0⟩]
private def mask_g6_3_28 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530145, 85441320, 32189085, 16229381670)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_28 : checkProfileCanon false 28 6 3 ivs_g6_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_28) (mask := mask_g6_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_28_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_29_0 : statsWU 276 94 44 = (527850, 84805605, 32045910, 16053288615) := groupStats_276_94_44
private theorem hst_g6_3_29_1 : statsWU 181 65 28 = (164749, 17482128, 6844203, 2177533266) := groupStats_181_65_28
private def ivs_g6_3_29 : List AQInterval := [⟨0, 312, 4, 3793253, 4051199, 0, 0, 0⟩, ⟨1, 199, 2, 4051200, 4647715, 31847380698, 31585016426, 0⟩, ⟨1, 209, 2, 4647716, 5542139, 0, 0, 0⟩, ⟨1, 218, 2, 5542140, 6000000, 0, 0, 0⟩]
private def mask_g6_3_29 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (527850, 84805605, 32045910, 16053288615)
  | 1 => (164749, 17482128, 6844203, 2177533266)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_29 : checkProfileCanon false 29 6 3 ivs_g6_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_29) (mask := mask_g6_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_29_0.symm | inr hi => subst hi; exact hst_g6_3_29_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_30_0 : statsWU 275 94 44 = (525555, 84172185, 31902735, 15878464695) := groupStats_275_94_44
private theorem hst_g6_3_30_1 : statsWU 180 65 28 = (163647, 17282666, 6797020, 2141430644) := groupStats_180_65_28
private def ivs_g6_3_30 : List AQInterval := [⟨0, 313, 4, 3924324, 3996637, 0, 0, 0⟩, ⟨1, 198, 2, 3996638, 4456501, 47005775309, 46579318716, 0⟩, ⟨1, 206, 2, 4456502, 5314708, 3109140527, 2927604326, 0⟩, ⟨1, 218, 2, 5314709, 6000000, 0, 0, 0⟩]
private def mask_g6_3_30 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g6_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525555, 84172185, 31902735, 15878464695)
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_30 : checkProfileCanon false 30 6 3 ivs_g6_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_30) (mask := mask_g6_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_3_0.symm | inr hi => subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_3_30_0.symm | inr hi => subst hi; exact hst_g6_3_30_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_31_1 : statsWU 179 65 28 = (162545, 17084306, 6749837, 2105725844) := groupStats_179_65_28
private def ivs_g6_3_31 : List AQInterval := [⟨1, 199, 2, 4055395, 4596238, 36576281760, 36312021477, 0⟩, ⟨1, 209, 2, 4596239, 5472916, 8481761033, 8254738451, 0⟩, ⟨1, 219, 2, 5472917, 6000000, 0, 0, 0⟩]
private def mask_g6_3_31 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (162545, 17084306, 6749837, 2105725844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_31 : checkProfileCanon false 31 6 3 ivs_g6_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_31) (mask := mask_g6_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_31_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_32_1 : statsWU 178 65 28 = (161443, 16887048, 6702654, 2070416662) := groupStats_178_65_28
private def ivs_g6_3_32 : List AQInterval := [⟨1, 203, 2, 4186466, 4899454, 34729986467, 34269393588, 0⟩, ⟨1, 213, 2, 4899455, 5745467, 0, 0, 0⟩, ⟨1, 219, 2, 5745468, 6000000, 0, 0, 0⟩]
private def mask_g6_3_32 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (161443, 16887048, 6702654, 2070416662)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_32 : checkProfileCanon false 32 6 3 ivs_g6_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_32) (mask := mask_g6_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_32_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_33_1 : statsWU 177 65 28 = (160341, 16690892, 6655471, 2035500894) := groupStats_177_65_28
private def ivs_g6_3_33 : List AQInterval := [⟨1, 205, 2, 4317537, 5132013, 18381913462, 18167739374, 0⟩, ⟨1, 216, 2, 5132014, 5887231, 0, 0, 0⟩, ⟨1, 219, 2, 5887232, 6000000, 0, 0, 0⟩]
private def mask_g6_3_33 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (160341, 16690892, 6655471, 2035500894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_33 : checkProfileCanon false 33 6 3 ivs_g6_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_33) (mask := mask_g6_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_33_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_34_1 : statsWU 176 65 28 = (159239, 16495838, 6608288, 2000976336) := groupStats_176_65_28
private def ivs_g6_3_34 : List AQInterval := [⟨1, 208, 2, 4448608, 5344420, 13681066258, 13446694081, 0⟩, ⟨1, 218, 2, 5344421, 5950649, 0, 0, 0⟩, ⟨1, 220, 2, 5950650, 6000000, 0, 0, 0⟩]
private def mask_g6_3_34 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (159239, 16495838, 6608288, 2000976336)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_34 : checkProfileCanon false 34 6 3 ivs_g6_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_34) (mask := mask_g6_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_34_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_35_1 : statsWU 175 65 28 = (158137, 16301886, 6561105, 1966840784) := groupStats_175_65_28
private def ivs_g6_3_35 : List AQInterval := [⟨1, 210, 2, 4579679, 5526592, 2559326049, 2335717851, 0⟩, ⟨1, 220, 2, 5526593, 5986676, 0, 0, 0⟩, ⟨1, 221, 2, 5986677, 6000000, 0, 0, 0⟩]
private def mask_g6_3_35 (i : Nat) : Bool := (i == 1)
private def pSt_g6_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (158137, 16301886, 6561105, 1966840784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_35 : checkProfileCanon false 35 6 3 ivs_g6_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_35) (mask := mask_g6_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_1.symm)
    (by intro i hi; unfold mask_g6_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_35_1.symm)
    (by decide +kernel)

private theorem hst_g6_3_36_0 : statsWU 269 94 44 = (511785, 80419860, 31043685, 14855915970) := groupStats_269_94_44
private def ivs_g6_3_36 : List AQInterval := [⟨0, 309, 3, 4710750, 5599269, 64141708705, 63166111750, 0⟩, ⟨0, 316, 3, 5599270, 6000000, 0, 0, 0⟩]
private def mask_g6_3_36 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (511785, 80419860, 31043685, 14855915970)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_36 : checkProfileCanon false 36 6 3 ivs_g6_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_36) (mask := mask_g6_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_36_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_37_0 : statsWU 268 94 44 = (509490, 79802505, 30900510, 14689847475) := groupStats_268_94_44
private def ivs_g6_3_37 : List AQInterval := [⟨0, 312, 3, 4841821, 5780748, 34260378183, 33331028036, 0⟩, ⟨0, 316, 3, 5780749, 6000000, 0, 0, 0⟩]
private def mask_g6_3_37 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (509490, 79802505, 30900510, 14689847475)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_37 : checkProfileCanon false 37 6 3 ivs_g6_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_37) (mask := mask_g6_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_37_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_38_0 : statsWU 267 94 44 = (507195, 79187445, 30757335, 14525011395) := groupStats_267_94_44
private def ivs_g6_3_38 : List AQInterval := [⟨0, 315, 3, 4972892, 5945824, 9877175755, 9062750913, 0⟩, ⟨0, 316, 3, 5945825, 6000000, 0, 0, 0⟩]
private def mask_g6_3_38 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (507195, 79187445, 30757335, 14525011395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_38 : checkProfileCanon false 38 6 3 ivs_g6_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_38) (mask := mask_g6_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_38_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_39_0 : statsWU 266 94 44 = (504900, 78574680, 30614160, 14361403140) := groupStats_266_94_44
private def ivs_g6_3_39 : List AQInterval := [⟨0, 317, 3, 5103963, 6000000, 0, 0, 0⟩]
private def mask_g6_3_39 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504900, 78574680, 30614160, 14361403140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_39 : checkProfileCanon false 39 6 3 ivs_g6_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_39) (mask := mask_g6_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_39_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_40_0 : statsWU 265 94 44 = (502605, 77964210, 30470985, 14199018120) := groupStats_265_94_44
private def ivs_g6_3_40 : List AQInterval := [⟨0, 317, 3, 5235034, 6000000, 0, 0, 0⟩]
private def mask_g6_3_40 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502605, 77964210, 30470985, 14199018120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_40 : checkProfileCanon false 40 6 3 ivs_g6_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_40) (mask := mask_g6_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_40_0.symm)
    (by decide +kernel)

private theorem hst_g6_3_41_0 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) := groupStats_264_94_44
private def ivs_g6_3_41 : List AQInterval := [⟨0, 317, 3, 5366105, 6000000, 0, 0, 0⟩]
private def mask_g6_3_41 (i : Nat) : Bool := (i == 0)
private def pSt_g6_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500310, 77356035, 30327810, 14037851745)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_3_41 : checkProfileCanon false 41 6 3 ivs_g6_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_3) (ySt := yStLit) (pSt := pSt_g6_3_41) (mask := mask_g6_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_3_0.symm)
    (by intro i hi; unfold mask_g6_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_3_41_0.symm)
    (by decide +kernel)

theorem groupLo_6_3_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g6_3_3, hpr_g6_3_3⟩
  | 4 => exact ⟨ivs_g6_3_4, hpr_g6_3_4⟩
  | 5 => exact ⟨ivs_g6_3_5, hpr_g6_3_5⟩
  | 6 => exact ⟨ivs_g6_3_6, hpr_g6_3_6⟩
  | 7 => exact ⟨ivs_g6_3_7, hpr_g6_3_7⟩
  | 8 => exact ⟨ivs_g6_3_8, hpr_g6_3_8⟩
  | 9 => exact ⟨ivs_g6_3_9, hpr_g6_3_9⟩
  | 10 => exact ⟨ivs_g6_3_10, hpr_g6_3_10⟩
  | 11 => exact ⟨ivs_g6_3_11, hpr_g6_3_11⟩
  | 12 => exact ⟨ivs_g6_3_12, hpr_g6_3_12⟩
  | 13 => exact ⟨ivs_g6_3_13, hpr_g6_3_13⟩
  | 14 => exact ⟨ivs_g6_3_14, hpr_g6_3_14⟩
  | 15 => exact ⟨ivs_g6_3_15, hpr_g6_3_15⟩
  | 16 => exact ⟨ivs_g6_3_16, hpr_g6_3_16⟩
  | 17 => exact ⟨ivs_g6_3_17, hpr_g6_3_17⟩
  | 18 => exact ⟨ivs_g6_3_18, hpr_g6_3_18⟩
  | 19 => exact ⟨ivs_g6_3_19, hpr_g6_3_19⟩
  | 20 => exact ⟨ivs_g6_3_20, hpr_g6_3_20⟩
  | 21 => exact ⟨ivs_g6_3_21, hpr_g6_3_21⟩
  | 22 => exact ⟨ivs_g6_3_22, hpr_g6_3_22⟩
  | 23 => exact ⟨ivs_g6_3_23, hpr_g6_3_23⟩
  | 24 => exact ⟨ivs_g6_3_24, hpr_g6_3_24⟩
  | 25 => exact ⟨ivs_g6_3_25, hpr_g6_3_25⟩
  | 26 => exact ⟨ivs_g6_3_26, hpr_g6_3_26⟩
  | 27 => exact ⟨ivs_g6_3_27, hpr_g6_3_27⟩
  | 28 => exact ⟨ivs_g6_3_28, hpr_g6_3_28⟩
  | 29 => exact ⟨ivs_g6_3_29, hpr_g6_3_29⟩
  | 30 => exact ⟨ivs_g6_3_30, hpr_g6_3_30⟩
  | 31 => exact ⟨ivs_g6_3_31, hpr_g6_3_31⟩
  | 32 => exact ⟨ivs_g6_3_32, hpr_g6_3_32⟩
  | 33 => exact ⟨ivs_g6_3_33, hpr_g6_3_33⟩
  | 34 => exact ⟨ivs_g6_3_34, hpr_g6_3_34⟩
  | 35 => exact ⟨ivs_g6_3_35, hpr_g6_3_35⟩
  | 36 => exact ⟨ivs_g6_3_36, hpr_g6_3_36⟩
  | 37 => exact ⟨ivs_g6_3_37, hpr_g6_3_37⟩
  | 38 => exact ⟨ivs_g6_3_38, hpr_g6_3_38⟩
  | 39 => exact ⟨ivs_g6_3_39, hpr_g6_3_39⟩
  | 40 => exact ⟨ivs_g6_3_40, hpr_g6_3_40⟩
  | 41 => exact ⟨ivs_g6_3_41, hpr_g6_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
