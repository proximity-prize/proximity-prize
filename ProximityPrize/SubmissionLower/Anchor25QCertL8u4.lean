import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g8_4_0 := baseRank_63_28
private abbrev pT_g8_4_0 := tailRank_63_28
private theorem hpT_g8_4_0 : buildWUTables 63 28 = (pB_g8_4_0, pT_g8_4_0) := rank_eq_63_28
private abbrev pB_g8_4_2 := baseRank_62_30
private abbrev pT_g8_4_2 := tailRank_62_30
private theorem hpT_g8_4_2 : buildWUTables 62 30 = (pB_g8_4_2, pT_g8_4_2) := rank_eq_62_30
private abbrev pB_g8_4_4 := baseRank_66_32
private abbrev pT_g8_4_4 := tailRank_66_32
private theorem hpT_g8_4_4 : buildWUTables 66 32 = (pB_g8_4_4, pT_g8_4_4) := rank_eq_66_32
private abbrev pB_g8_4_5 := baseRank_80_39
private abbrev pT_g8_4_5 := tailRank_80_39
private theorem hpT_g8_4_5 : buildWUTables 80 39 = (pB_g8_4_5, pT_g8_4_5) := rank_eq_80_39
private abbrev pB_g8_4_6 := baseRank_69_34
private abbrev pT_g8_4_6 := tailRank_69_34
private theorem hpT_g8_4_6 : buildWUTables 69 34 = (pB_g8_4_6, pT_g8_4_6) := rank_eq_69_34
private abbrev pB_g8_4_13 := baseRank_72_32
private abbrev pT_g8_4_13 := tailRank_72_32
private theorem hpT_g8_4_13 : buildWUTables 72 32 = (pB_g8_4_13, pT_g8_4_13) := rank_eq_72_32
private abbrev pB_g8_4_14 := baseRank_71_32
private abbrev pT_g8_4_14 := tailRank_71_32
private theorem hpT_g8_4_14 : buildWUTables 71 32 = (pB_g8_4_14, pT_g8_4_14) := rank_eq_71_32
private abbrev pB_g8_4_17 := baseRank_61_27
private abbrev pT_g8_4_17 := tailRank_61_27
private theorem hpT_g8_4_17 : buildWUTables 61 27 = (pB_g8_4_17, pT_g8_4_17) := rank_eq_61_27
private abbrev pB_g8_4_18 := baseRank_58_26
private abbrev pT_g8_4_18 := tailRank_58_26
private theorem hpT_g8_4_18 : buildWUTables 58 26 = (pB_g8_4_18, pT_g8_4_18) := rank_eq_58_26
private abbrev pB_g8_4_19 := baseRank_76_34
private abbrev pT_g8_4_19 := tailRank_76_34
private theorem hpT_g8_4_19 : buildWUTables 76 34 = (pB_g8_4_19, pT_g8_4_19) := rank_eq_76_34
private abbrev pB_g8_4_20 := baseRank_75_34
private abbrev pT_g8_4_20 := tailRank_75_34
private theorem hpT_g8_4_20 : buildWUTables 75 34 = (pB_g8_4_20, pT_g8_4_20) := rank_eq_75_34
private abbrev pB_g8_4_36 := baseRank_92_43
private abbrev pT_g8_4_36 := tailRank_92_43
private theorem hpT_g8_4_36 : buildWUTables 92 43 = (pB_g8_4_36, pT_g8_4_36) := rank_eq_92_43
private abbrev pB_g8_4_40 := baseRank_66_30
private abbrev pT_g8_4_40 := tailRank_66_30
private theorem hpT_g8_4_40 : buildWUTables 66 30 = (pB_g8_4_40, pT_g8_4_40) := rank_eq_66_30
private abbrev pB_g8_4_51 := baseRank_85_39
private abbrev pT_g8_4_51 := tailRank_85_39
private theorem hpT_g8_4_51 : buildWUTables 85 39 = (pB_g8_4_51, pT_g8_4_51) := rank_eq_85_39
private abbrev pB_g8_4_54 := baseRank_83_39
private abbrev pT_g8_4_54 := tailRank_83_39
private theorem hpT_g8_4_54 : buildWUTables 83 39 = (pB_g8_4_54, pT_g8_4_54) := rank_eq_83_39
private abbrev pB_g8_4_58 := baseRank_83_38
private abbrev pT_g8_4_58 := tailRank_83_38
private theorem hpT_g8_4_58 : buildWUTables 83 38 = (pB_g8_4_58, pT_g8_4_58) := rank_eq_83_38
private def pTbl_g8_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g8_4_0, pT_g8_4_0)
  | 2 => (pB_g8_4_2, pT_g8_4_2)
  | 4 => (pB_g8_4_4, pT_g8_4_4)
  | 5 => (pB_g8_4_5, pT_g8_4_5)
  | 6 => (pB_g8_4_6, pT_g8_4_6)
  | 13 => (pB_g8_4_13, pT_g8_4_13)
  | 14 => (pB_g8_4_14, pT_g8_4_14)
  | 17 => (pB_g8_4_17, pT_g8_4_17)
  | 18 => (pB_g8_4_18, pT_g8_4_18)
  | 19 => (pB_g8_4_19, pT_g8_4_19)
  | 20 => (pB_g8_4_20, pT_g8_4_20)
  | 36 => (pB_g8_4_36, pT_g8_4_36)
  | 40 => (pB_g8_4_40, pT_g8_4_40)
  | 51 => (pB_g8_4_51, pT_g8_4_51)
  | 54 => (pB_g8_4_54, pT_g8_4_54)
  | 58 => (pB_g8_4_58, pT_g8_4_58)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_4_4_14 : statsWU 270 71 32 = (310860, 47336080, 14304488, 8679487300) := groupStats_270_71_32
private def ivs_g8_4_4 : List AQInterval := [⟨14, 227, 4, 511276, 1328570, 29607761035, 28523509906, 0⟩, ⟨14, 235, 4, 1328571, 1627134, 0, 0, 0⟩, ⟨14, 228, 3, 1627135, 1978215, 73625195107, 72676811527, 0⟩, ⟨14, 223, 2, 1978216, 3082828, 190022382694, 189615343663, 0⟩, ⟨14, 235, 2, 3082829, 6000000, 0, 0, 0⟩]
private def mask_g8_4_4 (i : Nat) : Bool := (i == 14)
private def pSt_g8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (310860, 47336080, 14304488, 8679487300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_4 : checkProfileCanon false 4 8 4 ivs_g8_4_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_4) (mask := mask_g8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_14.symm)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_4_14.symm)
    (by decide +kernel)

private theorem hst_g8_4_5_5 : statsWU 279 80 39 = (403200, 64075060, 20961320, 12174243340) := groupStats_279_80_39
private theorem hst_g8_4_5_51 : statsWU 295 85 39 = (476580, 80124660, 26249220, 16098445640) := groupStats_295_85_39
private def ivs_g8_4_5 : List AQInterval := [⟨51, 255, 5, 642347, 1286407, 0, 0, 0⟩, ⟨5, 240, 4, 1286408, 1628634, 36926756602, 35218953251, 0⟩, ⟨5, 249, 4, 1628635, 2005977, 9066261338, 8091950274, 0⟩, ⟨51, 269, 4, 2005978, 2392149, 0, 0, 0⟩, ⟨5, 240, 2, 2392150, 6000000, 0, 0, 0⟩]
private def mask_g8_4_5 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (403200, 64075060, 20961320, 12174243340)
  | 51 => (476580, 80124660, 26249220, 16098445640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_5 : checkProfileCanon false 5 8 4 ivs_g8_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_5) (mask := mask_g8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_5_5.symm | inr hi => subst hi; exact hst_g8_4_5_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_6_5 : statsWU 278 80 39 = (401520, 63606340, 20872020, 12043470460) := groupStats_278_80_39
private theorem hst_g8_4_6_51 : statsWU 294 85 39 = (474700, 79570060, 26143320, 15934838640) := groupStats_294_85_39
private def ivs_g8_4_6 : List AQInterval := [⟨51, 256, 5, 773418, 1284500, 0, 0, 0⟩, ⟨5, 240, 4, 1284501, 1619318, 39001433663, 37302842658, 0⟩, ⟨5, 248, 4, 1619319, 1977849, 0, 0, 0⟩, ⟨51, 268, 4, 1977850, 2353333, 0, 0, 0⟩, ⟨51, 261, 3, 2353334, 2913076, 135418455308, 134521482309, 0⟩, ⟨5, 241, 2, 2913077, 6000000, 0, 0, 0⟩]
private def mask_g8_4_6 (i : Nat) : Bool := (i == 5) || ((i == 51))
private def pSt_g8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (401520, 63606340, 20872020, 12043470460)
  | 51 => (474700, 79570060, 26143320, 15934838640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_6 : checkProfileCanon false 6 8 4 ivs_g8_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_6) (mask := mask_g8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_6_5.symm | inr hi => subst hi; exact hst_g8_4_6_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_7_5 : statsWU 277 80 39 = (399840, 63139300, 20782720, 11913633340) := groupStats_277_80_39
private theorem hst_g8_4_7_36 : statsWU 298 92 43 = (556600, 95328750, 33167530, 19398371850) := groupStats_298_92_43
private theorem hst_g8_4_7_51 : statsWU 293 85 39 = (472820, 79017340, 26037420, 15772338960) := groupStats_293_85_39
private def ivs_g8_4_7 : List AQInterval := [⟨36, 260, 5, 904489, 1339402, 42681357131, 40480938742, 0⟩, ⟨5, 242, 4, 1339403, 1690200, 39431820422, 37287619220, 0⟩, ⟨51, 261, 4, 1690201, 2052481, 31707670201, 29299812769, 0⟩, ⟨51, 270, 4, 2052482, 2415858, 0, 0, 0⟩, ⟨5, 250, 3, 2415859, 2816310, 92188278489, 90974292110, 0⟩, ⟨5, 243, 2, 2816311, 6000000, 0, 0, 0⟩]
private def mask_g8_4_7 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (399840, 63139300, 20782720, 11913633340)
  | 36 => (556600, 95328750, 33167530, 19398371850)
  | 51 => (472820, 79017340, 26037420, 15772338960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_7 : checkProfileCanon false 7 8 4 ivs_g8_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_7) (mask := mask_g8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_7_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_7_36.symm | inr hi => subst hi; exact hst_g8_4_7_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_8_5 : statsWU 276 80 39 = (398160, 62673940, 20693420, 11784728620) := groupStats_276_80_39
private theorem hst_g8_4_8_36 : statsWU 297 92 43 = (554400, 94673150, 33033220, 19203003050) := groupStats_297_92_43
private theorem hst_g8_4_8_51 : statsWU 292 85 39 = (470940, 78466500, 25931520, 15610942840) := groupStats_292_85_39
private def ivs_g8_4_8 : List AQInterval := [⟨36, 265, 5, 1035560, 1497688, 14734611050, 13095865809, 0⟩, ⟨5, 246, 4, 1497689, 1864822, 20167649738, 18709153229, 0⟩, ⟨51, 265, 4, 1864823, 2232791, 2873227410, 1742582672, 0⟩, ⟨36, 276, 4, 2232792, 2557233, 4418732701, 3103717027, 0⟩, ⟨5, 252, 3, 2557234, 2937640, 72080393289, 71014768698, 0⟩, ⟨5, 244, 2, 2937641, 6000000, 0, 0, 0⟩]
private def mask_g8_4_8 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (398160, 62673940, 20693420, 11784728620)
  | 36 => (554400, 94673150, 33033220, 19203003050)
  | 51 => (470940, 78466500, 25931520, 15610942840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_8 : checkProfileCanon false 8 8 4 ivs_g8_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_8) (mask := mask_g8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_8_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_8_36.symm | inr hi => subst hi; exact hst_g8_4_8_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_9_5 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) := groupStats_275_80_39
private theorem hst_g8_4_9_36 : statsWU 296 92 43 = (552200, 94019750, 32898910, 19008943250) := groupStats_296_92_43
private theorem hst_g8_4_9_51 : statsWU 291 85 39 = (469060, 77917540, 25825620, 15450646520) := groupStats_291_85_39
private def ivs_g8_4_9 : List AQInterval := [⟨5, 243, 4, 1166631, 1674665, 54964871738, 53044799386, 0⟩, ⟨5, 250, 4, 1674666, 2029797, 0, 0, 0⟩, ⟨51, 269, 4, 2029798, 2372693, 0, 0, 0⟩, ⟨36, 280, 4, 2372694, 2715065, 0, 0, 0⟩, ⟨5, 255, 3, 2715066, 3115402, 55690748888, 54676127964, 0⟩, ⟨5, 246, 2, 3115403, 6000000, 0, 0, 0⟩]
private def mask_g8_4_9 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (396480, 62210260, 20604120, 11656752940)
  | 36 => (552200, 94019750, 32898910, 19008943250)
  | 51 => (469060, 77917540, 25825620, 15450646520)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_9 : checkProfileCanon false 9 8 4 ivs_g8_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_9) (mask := mask_g8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_9_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_9_36.symm | inr hi => subst hi; exact hst_g8_4_9_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_10_5 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private theorem hst_g8_4_10_36 : statsWU 295 92 43 = (550000, 93368550, 32764600, 18816188050) := groupStats_295_92_43
private theorem hst_g8_4_10_51 : statsWU 290 85 39 = (467180, 77370460, 25719720, 15291446240) := groupStats_290_85_39
private def ivs_g8_4_10 : List AQInterval := [⟨5, 247, 4, 1297702, 1849037, 35614869261, 33855326422, 0⟩, ⟨51, 265, 4, 1849038, 2204643, 17206343731, 15521416657, 0⟩, ⟨36, 276, 4, 2204644, 2502138, 45475602463, 43512474847, 0⟩, ⟨36, 283, 4, 2502139, 2817900, 0, 0, 0⟩, ⟨5, 257, 3, 2817901, 3213208, 50545777538, 49632376813, 0⟩, ⟨5, 247, 2, 3213209, 6000000, 0, 0, 0⟩]
private def mask_g8_4_10 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (394800, 61748260, 20514820, 11529702940)
  | 36 => (550000, 93368550, 32764600, 18816188050)
  | 51 => (467180, 77370460, 25719720, 15291446240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_10 : checkProfileCanon false 10 8 4 ivs_g8_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_10) (mask := mask_g8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_10_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_10_36.symm | inr hi => subst hi; exact hst_g8_4_10_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_11_5 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) := groupStats_273_80_39
private theorem hst_g8_4_11_36 : statsWU 294 92 43 = (547800, 92719550, 32630290, 18624733050) := groupStats_294_92_43
private theorem hst_g8_4_11_51 : statsWU 289 85 39 = (465300, 76825260, 25613820, 15133338240) := groupStats_289_85_39
private def ivs_g8_4_11 : List AQInterval := [⟨5, 250, 4, 1428773, 1990840, 14474090431, 13220294739, 0⟩, ⟨51, 268, 4, 1990841, 2328102, 0, 0, 0⟩, ⟨36, 279, 4, 2328103, 2649064, 18010101975, 16667148396, 0⟩, ⟨36, 287, 4, 2649065, 2936011, 0, 0, 0⟩, ⟨5, 259, 3, 2936012, 3345923, 33323929528, 32457193126, 0⟩, ⟨5, 224, 1, 3345924, 6000000, 368140799530, 367793378880, 0⟩]
private def mask_g8_4_11 (i : Nat) : Bool := (i == 5) || ((i == 36) || ((i == 51)))
private def pSt_g8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (393120, 61287940, 20425520, 11403575260)
  | 36 => (547800, 92719550, 32630290, 18624733050)
  | 51 => (465300, 76825260, 25613820, 15133338240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_11 : checkProfileCanon false 11 8 4 ivs_g8_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_11) (mask := mask_g8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_11_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_11_36.symm | inr hi => subst hi; exact hst_g8_4_11_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_12_4 : statsWU 247 66 32 = (248325, 34654235, 10658835, 5816485675) := groupStats_247_66_32
private theorem hst_g8_4_12_5 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private theorem hst_g8_4_12_17 : statsWU 227 61 27 = (193550, 24837610, 7630630, 3832598700) := groupStats_227_61_27
private theorem hst_g8_4_12_18 : statsWU 179 58 26 = (134541, 13924845, 5021208, 1706980473) := groupStats_179_58_26
private theorem hst_g8_4_12_19 : statsWU 255 76 34 = (328090, 47872545, 16103150, 8326420025) := groupStats_255_76_34
private def ivs_g8_4_12 : List AQInterval := [⟨17, 209, 3, 1559844, 2161515, 3322754569, 2960787007, 0⟩, ⟨4, 228, 3, 2161516, 2584635, 0, 0, 0⟩, ⟨19, 241, 3, 2584636, 3040121, 25221018677, 24484775052, 0⟩, ⟨18, 176, 2, 3040122, 3633836, 8926339603, 8699612916, 0⟩, ⟨5, 250, 2, 3633837, 6000000, 0, 0, 0⟩]
private def mask_g8_4_12 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 17) || ((i == 18) || ((i == 19)))))
private def pSt_g8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (248325, 34654235, 10658835, 5816485675)
  | 5 => (391440, 60829300, 20336220, 11278366540)
  | 17 => (193550, 24837610, 7630630, 3832598700)
  | 18 => (134541, 13924845, 5021208, 1706980473)
  | 19 => (328090, 47872545, 16103150, 8326420025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_12 : checkProfileCanon false 12 8 4 ivs_g8_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_12) (mask := mask_g8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_17.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_18.symm | inr hi => subst hi; exact hpT_g8_4_19.symm)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_12_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_12_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_12_17.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_12_18.symm | inr hi => subst hi; exact hst_g8_4_12_19.symm)
    (by decide +kernel)

private theorem hst_g8_4_13_2 : statsWU 246 62 30 = (220968, 30516772, 8918576, 5092443532) := groupStats_246_62_30
private theorem hst_g8_4_13_4 : statsWU 246 66 32 = (247170, 34368950, 10608224, 5746020280) := groupStats_246_66_32
private theorem hst_g8_4_13_5 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private theorem hst_g8_4_13_18 : statsWU 178 58 26 = (133650, 13765356, 4987062, 1678431942) := groupStats_178_58_26
private theorem hst_g8_4_13_19 : statsWU 254 76 34 = (326585, 47488770, 16027515, 8228557400) := groupStats_254_76_34
private def ivs_g8_4_13 : List AQInterval := [⟨2, 225, 3, 1690915, 2264696, 13217015080, 12718483805, 0⟩, ⟨4, 230, 3, 2264697, 2662735, 0, 0, 0⟩, ⟨19, 242, 3, 2662736, 3109152, 12853036519, 12067699140, 0⟩, ⟨18, 177, 2, 3109153, 3704259, 7456692125, 7200023204, 0⟩, ⟨5, 226, 1, 3704260, 6000000, 331713635745, 331373634969, 0⟩]
private def mask_g8_4_13 (i : Nat) : Bool := (i == 2) || ((i == 4) || ((i == 5) || ((i == 18) || ((i == 19)))))
private def pSt_g8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (220968, 30516772, 8918576, 5092443532)
  | 4 => (247170, 34368950, 10608224, 5746020280)
  | 5 => (389760, 60372340, 20246920, 11154073420)
  | 18 => (133650, 13765356, 4987062, 1678431942)
  | 19 => (326585, 47488770, 16027515, 8228557400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_13 : checkProfileCanon false 13 8 4 ivs_g8_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_13) (mask := mask_g8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_18.symm | inr hi => subst hi; exact hpT_g8_4_19.symm)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_13_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_13_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_13_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_13_18.symm | inr hi => subst hi; exact hst_g8_4_13_19.symm)
    (by decide +kernel)

private theorem hst_g8_4_14_2 : statsWU 245 62 30 = (219945, 30265114, 8876478, 5030535664) := groupStats_245_62_30
private theorem hst_g8_4_14_5 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private theorem hst_g8_4_14_6 : statsWU 255 69 34 = (279090, 40266030, 12527130, 6979699860) := groupStats_255_69_34
private theorem hst_g8_4_14_18 : statsWU 177 58 26 = (132759, 13606758, 4952916, 1650201498) := groupStats_177_58_26
private theorem hst_g8_4_14_19 : statsWU 253 76 34 = (325080, 47106500, 15951880, 8131460820) := groupStats_253_76_34
private theorem hst_g8_4_14_36 : statsWU 291 92 43 = (541200, 90785750, 32227360, 18058125250) := groupStats_291_92_43
private def ivs_g8_4_14 : List AQInterval := [⟨2, 227, 3, 1821986, 2364206, 5309481260, 4760521135, 0⟩, ⟨6, 238, 3, 2364207, 2744181, 6230532960, 5707634829, 0⟩, ⟨19, 244, 3, 2744182, 3198106, 14617386756, 13705731392, 0⟩, ⟨18, 178, 2, 3198107, 3802356, 2611597613, 2439821275, 0⟩, ⟨36, 267, 2, 3802357, 5054198, 281012595426, 280251073687, 0⟩, ⟨5, 253, 2, 5054199, 6000000, 0, 0, 0⟩]
private def mask_g8_4_14 (i : Nat) : Bool := (i == 2) || ((i == 5) || ((i == 6) || ((i == 18) || ((i == 19) || ((i == 36))))))
private def pSt_g8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (219945, 30265114, 8876478, 5030535664)
  | 5 => (388080, 59917060, 20157620, 11030692540)
  | 6 => (279090, 40266030, 12527130, 6979699860)
  | 18 => (132759, 13606758, 4952916, 1650201498)
  | 19 => (325080, 47106500, 15951880, 8131460820)
  | 36 => (541200, 90785750, 32227360, 18058125250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_14 : checkProfileCanon false 14 8 4 ivs_g8_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_14) (mask := mask_g8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_18.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_14_2.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_14_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_14_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_14_18.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_14_19.symm | inr hi => subst hi; exact hst_g8_4_14_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_15_0 : statsWU 176 63 28 = (151902, 15666960, 6135066, 1897295478) := groupStats_176_63_28
private theorem hst_g8_4_15_14 : statsWU 259 71 32 = (296340, 43488280, 13622532, 7659675100) := groupStats_259_71_32
private theorem hst_g8_4_15_19 : statsWU 252 76 34 = (323575, 46725735, 15876245, 8035127275) := groupStats_252_76_34
private theorem hst_g8_4_15_51 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) := groupStats_285_85_39
private def ivs_g8_4_15 : List AQInterval := [⟨51, 274, 4, 1953057, 2471097, 466895603, 0, 0⟩, ⟨14, 244, 3, 2471098, 2849024, 19829647646, 19122040350, 0⟩, ⟨19, 246, 3, 2849025, 3299422, 8739911252, 8120998652, 0⟩, ⟨0, 179, 2, 3299423, 3917740, 9954530562, 9671328187, 0⟩, ⟨0, 161, 1, 3917741, 6000000, 80863305935, 80768385346, 0⟩]
private def mask_g8_4_15 (i : Nat) : Bool := (i == 0) || ((i == 14) || ((i == 19) || ((i == 51))))
private def pSt_g8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (151902, 15666960, 6135066, 1897295478)
  | 14 => (296340, 43488280, 13622532, 7659675100)
  | 19 => (323575, 46725735, 15876245, 8035127275)
  | 51 => (457780, 74663260, 25190220, 14511753840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_15 : checkProfileCanon false 15 8 4 ivs_g8_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_15) (mask := mask_g8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_15_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_15_19.symm | inr hi => subst hi; exact hst_g8_4_15_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_16_0 : statsWU 175 63 28 = (150858, 15483216, 6091624, 1864956534) := groupStats_175_63_28
private theorem hst_g8_4_16_5 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) := groupStats_268_80_39
private theorem hst_g8_4_16_14 : statsWU 258 71 32 = (295020, 43146400, 13560536, 7571128180) := groupStats_258_71_32
private theorem hst_g8_4_16_19 : statsWU 251 76 34 = (322070, 46346475, 15800610, 7939553755) := groupStats_251_76_34
private theorem hst_g8_4_16_20 : statsWU 207 75 34 = (250635, 30457175, 12076330, 4339364785) := groupStats_207_75_34
private theorem hst_g8_4_16_40 : statsWU 239 66 30 = (237429, 32179085, 10147354, 5232034765) := groupStats_239_66_30
private def ivs_g8_4_16 : List AQInterval := [⟨40, 228, 3, 2084128, 2574979, 9608310747, 9154033121, 0⟩, ⟨14, 245, 3, 2574980, 2927459, 2523923616, 1968001602, 0⟩, ⟨19, 247, 3, 2927460, 3359980, 0, 0, 0⟩, ⟨0, 179, 2, 3359981, 3972982, 132015889, 0, 0⟩, ⟨20, 211, 2, 3972983, 5013928, 23389681677, 23079306487, 0⟩, ⟨5, 256, 2, 5013929, 6000000, 0, 0, 0⟩]
private def mask_g8_4_16 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 14) || ((i == 19) || ((i == 20) || ((i == 40))))))
private def pSt_g8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (150858, 15483216, 6091624, 1864956534)
  | 5 => (384720, 59011540, 19979020, 10786654060)
  | 14 => (295020, 43146400, 13560536, 7571128180)
  | 19 => (322070, 46346475, 15800610, 7939553755)
  | 20 => (250635, 30457175, 12076330, 4339364785)
  | 40 => (237429, 32179085, 10147354, 5232034765)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_16 : checkProfileCanon false 16 8 4 ivs_g8_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_16) (mask := mask_g8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_20.symm | inr hi => subst hi; exact hpT_g8_4_40.symm)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_16_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_16_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_16_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_16_20.symm | inr hi => subst hi; exact hst_g8_4_16_40.symm)
    (by decide +kernel)

private theorem hst_g8_4_17_0 : statsWU 174 63 28 = (149814, 15300516, 6048182, 1832984034) := groupStats_174_63_28
private theorem hst_g8_4_17_5 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) := groupStats_267_80_39
private theorem hst_g8_4_17_13 : statsWU 200 72 32 = (223245, 26186864, 10309288, 3603852604) := groupStats_200_72_32
private theorem hst_g8_4_17_14 : statsWU 257 71 32 = (293700, 42805840, 13498540, 7483263700) := groupStats_257_71_32
private theorem hst_g8_4_17_19 : statsWU 250 76 34 = (320565, 45968720, 15724975, 7844737250) := groupStats_250_76_34
private theorem hst_g8_4_17_40 : statsWU 238 66 30 = (236282, 31904952, 10097258, 5166516978) := groupStats_238_66_30
private def ivs_g8_4_17 : List AQInterval := [⟨40, 230, 3, 2215199, 2676090, 109484379, 0, 0⟩, ⟨14, 247, 3, 2676091, 3015696, 241877816, 0, 0⟩, ⟨19, 249, 3, 3015697, 3441405, 0, 0, 0⟩, ⟨0, 181, 2, 3441406, 4060913, 5991212022, 5729938414, 0⟩, ⟨13, 208, 2, 4060914, 5060085, 5446946214, 5166537892, 0⟩, ⟨5, 257, 2, 5060086, 6000000, 0, 0, 0⟩]
private def mask_g8_4_17 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 40))))))
private def pSt_g8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (149814, 15300516, 6048182, 1832984034)
  | 5 => (383040, 58561300, 19889720, 10665989740)
  | 13 => (223245, 26186864, 10309288, 3603852604)
  | 14 => (293700, 42805840, 13498540, 7483263700)
  | 19 => (320565, 45968720, 15724975, 7844737250)
  | 40 => (236282, 31904952, 10097258, 5166516978)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_17 : checkProfileCanon false 17 8 4 ivs_g8_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_17) (mask := mask_g8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_40.symm)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_17_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_17_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_17_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_17_19.symm | inr hi => subst hi; exact hst_g8_4_17_40.symm)
    (by decide +kernel)

private theorem hst_g8_4_18_0 : statsWU 173 63 28 = (148770, 15118860, 6004740, 1801375890) := groupStats_173_63_28
private theorem hst_g8_4_18_5 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) := groupStats_266_80_39
private theorem hst_g8_4_18_13 : statsWU 199 72 32 = (221892, 25916264, 10244916, 3549732604) := groupStats_199_72_32
private theorem hst_g8_4_18_19 : statsWU 249 76 34 = (319060, 45592470, 15649340, 7750674750) := groupStats_249_76_34
private theorem hst_g8_4_18_36 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) := groupStats_287_92_43
private theorem hst_g8_4_18_54 : statsWU 256 83 39 = (387900, 57428400, 20821220, 10061760900) := groupStats_256_83_39
private def ivs_g8_4_18 : List AQInterval := [⟨36, 284, 4, 2346270, 2783332, 3222043392, 1887435527, 0⟩, ⟨19, 244, 3, 2783333, 3121217, 21696270771, 20637464680, 0⟩, ⟨54, 255, 3, 3121218, 3510059, 26672412133, 25506598702, 0⟩, ⟨0, 182, 2, 3510060, 4126935, 4709222716, 4387919071, 0⟩, ⟨13, 209, 2, 4126936, 5136991, 2874341674, 2548759763, 0⟩, ⟨5, 259, 2, 5136992, 6000000, 0, 0, 0⟩]
private def mask_g8_4_18 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 13) || ((i == 19) || ((i == 36) || ((i == 54))))))
private def pSt_g8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (148770, 15118860, 6004740, 1801375890)
  | 5 => (381360, 58112740, 19800420, 10546224220)
  | 13 => (221892, 25916264, 10244916, 3549732604)
  | 19 => (319060, 45592470, 15649340, 7750674750)
  | 36 => (532400, 88238150, 31690120, 17320584050)
  | 54 => (387900, 57428400, 20821220, 10061760900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_18 : checkProfileCanon false 18 8 4 ivs_g8_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_18) (mask := mask_g8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_18_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_18_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_18_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_18_36.symm | inr hi => subst hi; exact hst_g8_4_18_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_19_0 : statsWU 172 63 28 = (147726, 14938248, 5961298, 1770130014) := groupStats_172_63_28
private theorem hst_g8_4_19_5 : statsWU 265 80 39 = (379680, 57665860, 19711120, 10427354140) := groupStats_265_80_39
private theorem hst_g8_4_19_6 : statsWU 250 69 34 = (272790, 38672130, 12238380, 6576430560) := groupStats_250_69_34
private theorem hst_g8_4_19_13 : statsWU 198 72 32 = (220539, 25647017, 10180544, 3496152451) := groupStats_198_72_32
private theorem hst_g8_4_19_19 : statsWU 248 76 34 = (317555, 45217725, 15573705, 7657363245) := groupStats_248_76_34
private theorem hst_g8_4_19_54 : statsWU 255 83 39 = (386100, 56967600, 20722080, 9943796100) := groupStats_255_83_39
private def ivs_g8_4_19 : List AQInterval := [⟨6, 243, 3, 2477341, 2863931, 11604905034, 11082526021, 0⟩, ⟨19, 245, 3, 2863932, 3208710, 5005127654, 4388059438, 0⟩, ⟨54, 257, 3, 3208711, 3613119, 23597000594, 22641685144, 0⟩, ⟨0, 183, 2, 3613120, 4216571, 0, 0, 0⟩, ⟨13, 210, 2, 4216572, 5210773, 0, 0, 0⟩, ⟨5, 260, 2, 5210774, 6000000, 0, 0, 0⟩]
private def mask_g8_4_19 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 6) || ((i == 13) || ((i == 19) || ((i == 54))))))
private def pSt_g8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (147726, 14938248, 5961298, 1770130014)
  | 5 => (379680, 57665860, 19711120, 10427354140)
  | 6 => (272790, 38672130, 12238380, 6576430560)
  | 13 => (220539, 25647017, 10180544, 3496152451)
  | 19 => (317555, 45217725, 15573705, 7657363245)
  | 54 => (386100, 56967600, 20722080, 9943796100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_19 : checkProfileCanon false 19 8 4 ivs_g8_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_19) (mask := mask_g8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_6.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_19_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_19_6.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_19_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_19_19.symm | inr hi => subst hi; exact hst_g8_4_19_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_20_5 : statsWU 264 80 39 = (378000, 57220660, 19621820, 10309376140) := groupStats_264_80_39
private theorem hst_g8_4_20_13 : statsWU 197 72 32 = (219186, 25379123, 10116172, 3443109439) := groupStats_197_72_32
private theorem hst_g8_4_20_14 : statsWU 254 71 32 = (289740, 41792080, 13312552, 7223738500) := groupStats_254_71_32
private theorem hst_g8_4_20_19 : statsWU 247 76 34 = (316050, 44844485, 15498070, 7564799725) := groupStats_247_76_34
private theorem hst_g8_4_20_54 : statsWU 254 83 39 = (384300, 56508600, 20622940, 9826751100) := groupStats_254_83_39
private def ivs_g8_4_20 : List AQInterval := [⟨14, 248, 3, 2608412, 2953001, 13434281484, 12478130406, 0⟩, ⟨19, 247, 3, 2953002, 3304094, 1679486789, 1050207763, 0⟩, ⟨54, 258, 3, 3304095, 3705490, 0, 0, 0⟩, ⟨13, 201, 2, 3705491, 4327750, 32927437016, 32519085288, 0⟩, ⟨13, 212, 2, 4327751, 5332698, 0, 0, 0⟩, ⟨5, 261, 2, 5332699, 6000000, 0, 0, 0⟩]
private def mask_g8_4_20 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 14) || ((i == 19) || ((i == 54)))))
private def pSt_g8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (378000, 57220660, 19621820, 10309376140)
  | 13 => (219186, 25379123, 10116172, 3443109439)
  | 14 => (289740, 41792080, 13312552, 7223738500)
  | 19 => (316050, 44844485, 15498070, 7564799725)
  | 54 => (384300, 56508600, 20622940, 9826751100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_20 : checkProfileCanon false 20 8 4 ivs_g8_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_20) (mask := mask_g8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_14.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_20_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_20_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_20_14.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_20_19.symm | inr hi => subst hi; exact hst_g8_4_20_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_21_5 : statsWU 263 80 39 = (376320, 56777140, 19532520, 10192286860) := groupStats_263_80_39
private theorem hst_g8_4_21_13 : statsWU 196 72 32 = (217833, 25112582, 10051800, 3390600862) := groupStats_196_72_32
private theorem hst_g8_4_21_19 : statsWU 246 76 34 = (314545, 44472750, 15422435, 7472981180) := groupStats_246_76_34
private theorem hst_g8_4_21_54 : statsWU 253 83 39 = (382500, 56051400, 20523800, 9710622300) := groupStats_253_83_39
private def ivs_g8_4_21 : List AQInterval := [⟨19, 245, 3, 2739483, 3081600, 27855523859, 26951810965, 0⟩, ⟨19, 249, 3, 3081601, 3385479, 0, 0, 0⟩, ⟨54, 260, 3, 3385480, 3798073, 0, 0, 0⟩, ⟨13, 203, 2, 3798074, 4505924, 29414834584, 28808947102, 0⟩, ⟨13, 215, 2, 4505925, 5510092, 0, 0, 0⟩, ⟨5, 263, 2, 5510093, 6000000, 0, 0, 0⟩]
private def mask_g8_4_21 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 54))))
private def pSt_g8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (376320, 56777140, 19532520, 10192286860)
  | 13 => (217833, 25112582, 10051800, 3390600862)
  | 19 => (314545, 44472750, 15422435, 7472981180)
  | 54 => (382500, 56051400, 20523800, 9710622300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_21 : checkProfileCanon false 21 8 4 ivs_g8_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_21) (mask := mask_g8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_21_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_21_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_21_19.symm | inr hi => subst hi; exact hst_g8_4_21_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_22_0 : statsWU 169 63 28 = (144594, 14402676, 5830972, 1678545114) := groupStats_169_63_28
private theorem hst_g8_4_22_5 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) := groupStats_262_80_39
private theorem hst_g8_4_22_19 : statsWU 245 76 34 = (313040, 44102520, 15346800, 7381904600) := groupStats_245_76_34
private theorem hst_g8_4_22_20 : statsWU 201 75 34 = (241815, 28653485, 11638480, 3970484455) := groupStats_201_75_34
private theorem hst_g8_4_22_36 : statsWU 283 92 43 = (523600, 85725750, 31152880, 16603282850) := groupStats_283_92_43
private theorem hst_g8_4_22_54 : statsWU 252 83 39 = (380700, 55596000, 20424660, 9595406100) := groupStats_252_83_39
private def ivs_g8_4_22 : List AQInterval := [⟨19, 248, 3, 2870554, 3269224, 11968889664, 11348385802, 0⟩, ⟨54, 257, 3, 3269225, 3628945, 3901990209, 2847843421, 0⟩, ⟨0, 182, 2, 3628946, 4096263, 0, 0, 0⟩, ⟨20, 212, 2, 4096264, 4997726, 24739337993, 24382639779, 0⟩, ⟨36, 280, 2, 4997727, 5908359, 192620398021, 191710228378, 0⟩, ⟨5, 264, 2, 5908360, 6000000, 0, 0, 0⟩]
private def mask_g8_4_22 (i : Nat) : Bool := (i == 0) || ((i == 5) || ((i == 19) || ((i == 20) || ((i == 36) || ((i == 54))))))
private def pSt_g8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (144594, 14402676, 5830972, 1678545114)
  | 5 => (374640, 56335300, 19443220, 10076082940)
  | 19 => (313040, 44102520, 15346800, 7381904600)
  | 20 => (241815, 28653485, 11638480, 3970484455)
  | 36 => (523600, 85725750, 31152880, 16603282850)
  | 54 => (380700, 55596000, 20424660, 9595406100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_22 : checkProfileCanon false 22 8 4 ivs_g8_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_22) (mask := mask_g8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_22_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_22_19.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_22_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_22_36.symm | inr hi => subst hi; exact hst_g8_4_22_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_23_5 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) := groupStats_261_80_39
private theorem hst_g8_4_23_13 : statsWU 194 72 32 = (215127, 24583559, 9923056, 3287176189) := groupStats_194_72_32
private theorem hst_g8_4_23_19 : statsWU 244 76 34 = (311535, 43733795, 15271165, 7291566975) := groupStats_244_76_34
private theorem hst_g8_4_23_54 : statsWU 251 83 39 = (378900, 55142400, 20325520, 9481098900) := groupStats_251_83_39
private def ivs_g8_4_23 : List AQInterval := [⟨19, 251, 3, 3001625, 3416902, 861698559, 245747556, 0⟩, ⟨54, 261, 3, 3416903, 3811002, 7393427807, 6645952485, 0⟩, ⟨13, 202, 2, 3811003, 4426014, 23706044999, 23355971871, 0⟩, ⟨13, 213, 2, 4426015, 5366766, 0, 0, 0⟩, ⟨5, 265, 2, 5366767, 6000000, 0, 0, 0⟩]
private def mask_g8_4_23 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 19) || ((i == 54))))
private def pSt_g8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (372960, 55895140, 19353920, 9960761020)
  | 13 => (215127, 24583559, 9923056, 3287176189)
  | 19 => (311535, 43733795, 15271165, 7291566975)
  | 54 => (378900, 55142400, 20325520, 9481098900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_23 : checkProfileCanon false 23 8 4 ivs_g8_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_23) (mask := mask_g8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_19.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_23_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_23_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_23_19.symm | inr hi => subst hi; exact hst_g8_4_23_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_24_5 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) := groupStats_260_80_39
private theorem hst_g8_4_24_13 : statsWU 193 72 32 = (213774, 24321077, 9858684, 3236254681) := groupStats_193_72_32
private theorem hst_g8_4_24_54 : statsWU 250 83 39 = (377100, 54690600, 20226380, 9367697100) := groupStats_250_83_39
private def ivs_g8_4_24 : List AQInterval := [⟨54, 256, 3, 3132696, 3446709, 39435194597, 37759194671, 0⟩, ⟨54, 262, 3, 3446710, 3834252, 10260750476, 9507327495, 0⟩, ⟨13, 203, 2, 3834253, 4420789, 34682237263, 33967446445, 0⟩, ⟨13, 213, 2, 4420790, 5356364, 0, 0, 0⟩, ⟨5, 267, 2, 5356365, 6000000, 34832689395, 34349325004, 0⟩]
private def mask_g8_4_24 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (371280, 55456660, 19264620, 9846317740)
  | 13 => (213774, 24321077, 9858684, 3236254681)
  | 54 => (377100, 54690600, 20226380, 9367697100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_24 : checkProfileCanon false 24 8 4 ivs_g8_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_24) (mask := mask_g8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_24_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_24_13.symm | inr hi => subst hi; exact hst_g8_4_24_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_25_5 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) := groupStats_259_80_39
private theorem hst_g8_4_25_13 : statsWU 192 72 32 = (212421, 24059948, 9794312, 3185856784) := groupStats_192_72_32
private theorem hst_g8_4_25_36 : statsWU 280 92 43 = (517000, 83864550, 30749950, 16078420050) := groupStats_280_92_43
private theorem hst_g8_4_25_54 : statsWU 249 83 39 = (375300, 54240600, 20127240, 9255197100) := groupStats_249_83_39
private def ivs_g8_4_25 : List AQInterval := [⟨54, 260, 3, 3263767, 3693424, 20331118588, 19278422010, 0⟩, ⟨36, 287, 3, 3693425, 4059759, 68832180710, 66081360477, 0⟩, ⟨13, 207, 2, 4059760, 4832703, 17241166374, 16895998247, 0⟩, ⟨13, 219, 2, 4832704, 5676869, 0, 0, 0⟩, ⟨5, 267, 2, 5676870, 6000000, 0, 0, 0⟩]
private def mask_g8_4_25 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36) || ((i == 54))))
private def pSt_g8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (369600, 55019860, 19175320, 9732749740)
  | 13 => (212421, 24059948, 9794312, 3185856784)
  | 36 => (517000, 83864550, 30749950, 16078420050)
  | 54 => (375300, 54240600, 20127240, 9255197100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_25 : checkProfileCanon false 25 8 4 ivs_g8_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_25) (mask := mask_g8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_25_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_25_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_25_36.symm | inr hi => subst hi; exact hst_g8_4_25_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_26_5 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) := groupStats_258_80_39
private theorem hst_g8_4_26_13 : statsWU 191 72 32 = (211068, 23800172, 9729940, 3135979792) := groupStats_191_72_32
private theorem hst_g8_4_26_54 : statsWU 248 83 39 = (373500, 53792400, 20028100, 9143595300) := groupStats_248_83_39
private def ivs_g8_4_26 : List AQInterval := [⟨54, 264, 3, 3394838, 3877743, 10331424013, 9588163529, 0⟩, ⟨13, 203, 2, 3877744, 4425564, 29400463101, 28386495089, 0⟩, ⟨13, 213, 2, 4425565, 5321104, 2122405564, 1845662708, 0⟩, ⟨5, 267, 2, 5321105, 5848488, 62334469823, 61493856594, 0⟩, ⟨5, 268, 2, 5848489, 6000000, 0, 0, 0⟩]
private def mask_g8_4_26 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (367920, 54584740, 19086020, 9620053660)
  | 13 => (211068, 23800172, 9729940, 3135979792)
  | 54 => (373500, 53792400, 20028100, 9143595300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_26 : checkProfileCanon false 26 8 4 ivs_g8_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_26) (mask := mask_g8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_26_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_26_13.symm | inr hi => subst hi; exact hst_g8_4_26_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_27_5 : statsWU 257 80 39 = (366240, 54151300, 18996720, 9508226140) := groupStats_257_80_39
private theorem hst_g8_4_27_13 : statsWU 190 72 32 = (209715, 23541749, 9665568, 3086620999) := groupStats_190_72_32
private theorem hst_g8_4_27_54 : statsWU 247 83 39 = (371700, 53346000, 19928960, 9032888100) := groupStats_247_83_39
private def ivs_g8_4_27 : List AQInterval := [⟨54, 267, 3, 3525909, 3992105, 0, 0, 0⟩, ⟨13, 205, 2, 3992106, 4634129, 20182973352, 19665463023, 0⟩, ⟨13, 216, 2, 4634130, 5499483, 0, 0, 0⟩, ⟨5, 268, 2, 5499484, 6000000, 26580439772, 25975991199, 0⟩]
private def mask_g8_4_27 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 54)))
private def pSt_g8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (366240, 54151300, 18996720, 9508226140)
  | 13 => (209715, 23541749, 9665568, 3086620999)
  | 54 => (371700, 53346000, 19928960, 9032888100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_27 : checkProfileCanon false 27 8 4 ivs_g8_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_27) (mask := mask_g8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_54.symm)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_27_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_27_13.symm | inr hi => subst hi; exact hst_g8_4_27_54.symm)
    (by decide +kernel)

private theorem hst_g8_4_28_5 : statsWU 256 80 39 = (364560, 53719540, 18907420, 9397263820) := groupStats_256_80_39
private theorem hst_g8_4_28_13 : statsWU 189 72 32 = (208362, 23284679, 9601196, 3037777699) := groupStats_189_72_32
private theorem hst_g8_4_28_51 : statsWU 272 85 39 = (433340, 67844500, 23813520, 12608977640) := groupStats_272_85_39
private def ivs_g8_4_28 : List AQInterval := [⟨51, 284, 3, 3656980, 4018587, 19407825326, 18056394777, 0⟩, ⟨13, 205, 2, 4018588, 4646901, 15774700380, 15443716088, 0⟩, ⟨13, 216, 2, 4646902, 5485486, 0, 0, 0⟩, ⟨5, 268, 2, 5485487, 6000000, 30776670790, 30175393746, 0⟩]
private def mask_g8_4_28 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 51)))
private def pSt_g8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (364560, 53719540, 18907420, 9397263820)
  | 13 => (208362, 23284679, 9601196, 3037777699)
  | 51 => (433340, 67844500, 23813520, 12608977640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_28 : checkProfileCanon false 28 8 4 ivs_g8_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_28) (mask := mask_g8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_51.symm)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_28_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_28_13.symm | inr hi => subst hi; exact hst_g8_4_28_51.symm)
    (by decide +kernel)

private theorem hst_g8_4_29_5 : statsWU 255 80 39 = (362880, 53289460, 18818120, 9287163340) := groupStats_255_80_39
private theorem hst_g8_4_29_20 : statsWU 194 75 34 = (231525, 26616065, 11127655, 3567034135) := groupStats_194_75_34
private theorem hst_g8_4_29_36 : statsWU 276 92 43 = (508200, 81413750, 30212710, 15395861250) := groupStats_276_92_43
private theorem hst_g8_4_29_58 : statsWU 245 83 38 = (366873, 52282841, 19631924, 8784689069) := groupStats_245_83_38
private def ivs_g8_4_29 : List AQInterval := [⟨36, 291, 3, 3788051, 4263972, 55516891994, 53755296458, 0⟩, ⟨20, 213, 2, 4263973, 5069308, 10061978549, 9756616796, 0⟩, ⟨58, 258, 2, 5069309, 5629453, 80494955970, 79107253744, 0⟩, ⟨5, 268, 2, 5629454, 6000000, 10086505550, 9563332406, 0⟩]
private def mask_g8_4_29 (i : Nat) : Bool := (i == 5) || ((i == 20) || ((i == 36) || ((i == 58))))
private def pSt_g8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (362880, 53289460, 18818120, 9287163340)
  | 20 => (231525, 26616065, 11127655, 3567034135)
  | 36 => (508200, 81413750, 30212710, 15395861250)
  | 58 => (366873, 52282841, 19631924, 8784689069)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_29 : checkProfileCanon false 29 8 4 ivs_g8_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_29) (mask := mask_g8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_20.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_29_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_29_20.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_29_36.symm | inr hi => subst hi; exact hst_g8_4_29_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_30_13 : statsWU 187 72 32 = (205656, 22774598, 9472452, 2941626754) := groupStats_187_72_32
private theorem hst_g8_4_30_36 : statsWU 275 92 43 = (506000, 80806550, 30078400, 15228274050) := groupStats_275_92_43
private theorem hst_g8_4_30_58 : statsWU 244 83 38 = (365079, 51843311, 19533267, 8677004219) := groupStats_244_83_38
private def ivs_g8_4_30 : List AQInterval := [⟨36, 295, 3, 3919122, 4485532, 38932564464, 37635044165, 0⟩, ⟨13, 213, 2, 4485533, 5280505, 0, 0, 0⟩, ⟨58, 261, 2, 5280506, 6000000, 41171568243, 40563157504, 0⟩]
private def mask_g8_4_30 (i : Nat) : Bool := (i == 13) || ((i == 36) || ((i == 58)))
private def pSt_g8_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (205656, 22774598, 9472452, 2941626754)
  | 36 => (506000, 80806550, 30078400, 15228274050)
  | 58 => (365079, 51843311, 19533267, 8677004219)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_30 : checkProfileCanon false 30 8 4 ivs_g8_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_30) (mask := mask_g8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_36.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_30_13.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_30_36.symm | inr hi => subst hi; exact hst_g8_4_30_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_31_5 : statsWU 253 80 39 = (359520, 52434340, 18639520, 9069534460) := groupStats_253_80_39
private theorem hst_g8_4_31_13 : statsWU 186 72 32 = (204303, 22521587, 9408080, 2894313697) := groupStats_186_72_32
private theorem hst_g8_4_31_36 : statsWU 274 92 43 = (503800, 80201550, 29944090, 15061899050) := groupStats_274_92_43
private def ivs_g8_4_31 : List AQInterval := [⟨36, 298, 3, 4050193, 4668978, 17073403597, 16066552477, 0⟩, ⟨13, 216, 2, 4668979, 5435784, 0, 0, 0⟩, ⟨5, 268, 2, 5435785, 5943043, 50001151370, 49245076351, 0⟩, ⟨5, 268, 2, 5943044, 6000000, 1218188146, 779258005, 0⟩]
private def mask_g8_4_31 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 36)))
private def pSt_g8_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (359520, 52434340, 18639520, 9069534460)
  | 13 => (204303, 22521587, 9408080, 2894313697)
  | 36 => (503800, 80201550, 29944090, 15061899050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_31 : checkProfileCanon false 31 8 4 ivs_g8_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_31) (mask := mask_g8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_36.symm)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_31_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_31_13.symm | inr hi => subst hi; exact hst_g8_4_31_36.symm)
    (by decide +kernel)

private theorem hst_g8_4_32_5 : statsWU 252 80 39 = (357840, 52009300, 18550220, 8961999340) := groupStats_252_80_39
private theorem hst_g8_4_32_13 : statsWU 185 72 32 = (202950, 22269929, 9343708, 2847505309) := groupStats_185_72_32
private def ivs_g8_4_32 : List AQInterval := [⟨13, 210, 2, 4181264, 4983599, 9977568137, 9696970121, 0⟩, ⟨13, 220, 2, 4983600, 5593494, 0, 0, 0⟩, ⟨5, 268, 2, 5593495, 6000000, 19799847738, 19160318564, 0⟩]
private def mask_g8_4_32 (i : Nat) : Bool := (i == 5) || ((i == 13))
private def pSt_g8_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (357840, 52009300, 18550220, 8961999340)
  | 13 => (202950, 22269929, 9343708, 2847505309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_32 : checkProfileCanon false 32 8 4 ivs_g8_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_32) (mask := mask_g8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_13.symm)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_32_5.symm | inr hi => subst hi; exact hst_g8_4_32_13.symm)
    (by decide +kernel)

private theorem hst_g8_4_33_5 : statsWU 251 80 39 = (356160, 51585940, 18460920, 8855312620) := groupStats_251_80_39
private theorem hst_g8_4_33_13 : statsWU 184 72 32 = (201597, 22019624, 9279336, 2801198884) := groupStats_184_72_32
private theorem hst_g8_4_33_58 : statsWU 241 83 38 = (359697, 50535485, 19237296, 8359198913) := groupStats_241_83_38
private def ivs_g8_4_33 : List AQInterval := [⟨13, 213, 2, 4312335, 5201197, 3710895349, 3338919607, 0⟩, ⟨58, 260, 2, 5201198, 5879483, 59743497851, 58607635246, 0⟩, ⟨5, 269, 2, 5879484, 6000000, 0, 0, 0⟩]
private def mask_g8_4_33 (i : Nat) : Bool := (i == 5) || ((i == 13) || ((i == 58)))
private def pSt_g8_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (356160, 51585940, 18460920, 8855312620)
  | 13 => (201597, 22019624, 9279336, 2801198884)
  | 58 => (359697, 50535485, 19237296, 8359198913)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_33 : checkProfileCanon false 33 8 4 ivs_g8_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_33) (mask := mask_g8_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_33_5.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_33_13.symm | inr hi => subst hi; exact hst_g8_4_33_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_34_13 : statsWU 183 72 32 = (200244, 21770672, 9214964, 2755391716) := groupStats_183_72_32
private theorem hst_g8_4_34_58 : statsWU 240 83 38 = (357903, 50103131, 19138639, 8255001599) := groupStats_240_83_38
private def ivs_g8_4_34 : List AQInterval := [⟨13, 216, 2, 4443406, 5354372, 1644335518, 1371266192, 0⟩, ⟨58, 260, 2, 5354373, 6000000, 19665748357, 19141537831, 0⟩]
private def mask_g8_4_34 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g8_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (200244, 21770672, 9214964, 2755391716)
  | 58 => (357903, 50103131, 19138639, 8255001599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_34 : checkProfileCanon false 34 8 4 ivs_g8_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_34) (mask := mask_g8_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_34_13.symm | inr hi => subst hi; exact hst_g8_4_34_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_35_13 : statsWU 182 72 32 = (198891, 21523073, 9150592, 2710081099) := groupStats_182_72_32
private theorem hst_g8_4_35_58 : statsWU 239 83 38 = (356109, 49672571, 19039982, 8151667199) := groupStats_239_83_38
private def ivs_g8_4_35 : List AQInterval := [⟨13, 218, 2, 4574477, 5425213, 0, 0, 0⟩, ⟨58, 260, 2, 5425214, 6000000, 8222902366, 7695556750, 0⟩]
private def mask_g8_4_35 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g8_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (198891, 21523073, 9150592, 2710081099)
  | 58 => (356109, 49672571, 19039982, 8151667199)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_35 : checkProfileCanon false 35 8 4 ivs_g8_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_35) (mask := mask_g8_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_35_13.symm | inr hi => subst hi; exact hst_g8_4_35_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_36_13 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) := groupStats_181_72_32
private theorem hst_g8_4_36_58 : statsWU 238 83 38 = (354315, 49243805, 18941325, 8049192125) := groupStats_238_83_38
private def ivs_g8_4_36 : List AQInterval := [⟨13, 220, 2, 4705548, 5413650, 0, 0, 0⟩, ⟨58, 260, 2, 5413651, 6000000, 10987513953, 10460602378, 0⟩]
private def mask_g8_4_36 (i : Nat) : Bool := (i == 13) || ((i == 58))
private def pSt_g8_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 13 => (197538, 21276827, 9086220, 2665264327)
  | 58 => (354315, 49243805, 18941325, 8049192125)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_36 : checkProfileCanon false 36 8 4 ivs_g8_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_36) (mask := mask_g8_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_13.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_36_13.symm | inr hi => subst hi; exact hst_g8_4_36_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_37_5 : statsWU 247 80 39 = (349440, 49909300, 18103720, 8436982540) := groupStats_247_80_39
private theorem hst_g8_4_37_20 : statsWU 186 75 34 = (219765, 24375785, 10543855, 3140199055) := groupStats_186_75_34
private def ivs_g8_4_37 : List AQInterval := [⟨20, 227, 2, 4836619, 5810229, 0, 0, 0⟩, ⟨5, 269, 2, 5810230, 6000000, 2718302720, 2257610581, 0⟩]
private def mask_g8_4_37 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g8_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (349440, 49909300, 18103720, 8436982540)
  | 20 => (219765, 24375785, 10543855, 3140199055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_37 : checkProfileCanon false 37 8 4 ivs_g8_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_37) (mask := mask_g8_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_20.symm)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_37_5.symm | inr hi => subst hi; exact hst_g8_4_37_20.symm)
    (by decide +kernel)

private theorem hst_g8_4_38_5 : statsWU 246 80 39 = (347760, 49494340, 18014420, 8334487420) := groupStats_246_80_39
private theorem hst_g8_4_38_20 : statsWU 185 75 34 = (218295, 24102365, 10470880, 3089342935) := groupStats_185_75_34
private def ivs_g8_4_38 : List AQInterval := [⟨20, 228, 2, 4967690, 5784146, 0, 0, 0⟩, ⟨5, 269, 2, 5784147, 6000000, 7716012174, 7163769571, 0⟩]
private def mask_g8_4_38 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g8_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (347760, 49494340, 18014420, 8334487420)
  | 20 => (218295, 24102365, 10470880, 3089342935)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_38 : checkProfileCanon false 38 8 4 ivs_g8_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_38) (mask := mask_g8_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_20.symm)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_38_5.symm | inr hi => subst hi; exact hst_g8_4_38_20.symm)
    (by decide +kernel)

private theorem hst_g8_4_39_5 : statsWU 245 80 39 = (346080, 49081060, 17925120, 8232820540) := groupStats_245_80_39
private theorem hst_g8_4_39_20 : statsWU 184 75 34 = (216825, 23830415, 10397905, 3039032185) := groupStats_184_75_34
private def ivs_g8_4_39 : List AQInterval := [⟨20, 227, 2, 5098761, 5710294, 0, 0, 0⟩, ⟨5, 269, 2, 5710295, 6000000, 18009435496, 17469502526, 0⟩]
private def mask_g8_4_39 (i : Nat) : Bool := (i == 5) || ((i == 20))
private def pSt_g8_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (346080, 49081060, 17925120, 8232820540)
  | 20 => (216825, 23830415, 10397905, 3039032185)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_39 : checkProfileCanon false 39 8 4 ivs_g8_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_39) (mask := mask_g8_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_20.symm)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_39_5.symm | inr hi => subst hi; exact hst_g8_4_39_20.symm)
    (by decide +kernel)

private theorem hst_g8_4_40_5 : statsWU 244 80 39 = (344400, 48669460, 17835820, 8131978540) := groupStats_244_80_39
private theorem hst_g8_4_40_58 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) := groupStats_234_83_38
private def ivs_g8_4_40 : List AQInterval := [⟨58, 260, 2, 5229832, 5829924, 61405184008, 60138383388, 0⟩, ⟨5, 269, 2, 5829925, 6000000, 16044623994, 15306771692, 0⟩]
private def mask_g8_4_40 (i : Nat) : Bool := (i == 5) || ((i == 58))
private def pSt_g8_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (344400, 48669460, 17835820, 8131978540)
  | 58 => (347139, 47546681, 18546697, 7647813329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_40 : checkProfileCanon false 40 8 4 ivs_g8_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_40) (mask := mask_g8_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_5.symm | inr hi => subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_40_5.symm | inr hi => subst hi; exact hst_g8_4_40_58.symm)
    (by decide +kernel)

private theorem hst_g8_4_41_58 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) := groupStats_233_83_38
private def ivs_g8_4_41 : List AQInterval := [⟨58, 261, 2, 5360903, 6000000, 31980656956, 31348510095, 0⟩]
private def mask_g8_4_41 (i : Nat) : Bool := (i == 58)
private def pSt_g8_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 58 => (345345, 47126885, 18448040, 7549581065)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_41 : checkProfileCanon false 41 8 4 ivs_g8_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_41) (mask := mask_g8_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_58.symm)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_41_58.symm)
    (by decide +kernel)

theorem groupLo_8_4_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 8 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g8_4_4, hpr_g8_4_4⟩
  | 5 => exact ⟨ivs_g8_4_5, hpr_g8_4_5⟩
  | 6 => exact ⟨ivs_g8_4_6, hpr_g8_4_6⟩
  | 7 => exact ⟨ivs_g8_4_7, hpr_g8_4_7⟩
  | 8 => exact ⟨ivs_g8_4_8, hpr_g8_4_8⟩
  | 9 => exact ⟨ivs_g8_4_9, hpr_g8_4_9⟩
  | 10 => exact ⟨ivs_g8_4_10, hpr_g8_4_10⟩
  | 11 => exact ⟨ivs_g8_4_11, hpr_g8_4_11⟩
  | 12 => exact ⟨ivs_g8_4_12, hpr_g8_4_12⟩
  | 13 => exact ⟨ivs_g8_4_13, hpr_g8_4_13⟩
  | 14 => exact ⟨ivs_g8_4_14, hpr_g8_4_14⟩
  | 15 => exact ⟨ivs_g8_4_15, hpr_g8_4_15⟩
  | 16 => exact ⟨ivs_g8_4_16, hpr_g8_4_16⟩
  | 17 => exact ⟨ivs_g8_4_17, hpr_g8_4_17⟩
  | 18 => exact ⟨ivs_g8_4_18, hpr_g8_4_18⟩
  | 19 => exact ⟨ivs_g8_4_19, hpr_g8_4_19⟩
  | 20 => exact ⟨ivs_g8_4_20, hpr_g8_4_20⟩
  | 21 => exact ⟨ivs_g8_4_21, hpr_g8_4_21⟩
  | 22 => exact ⟨ivs_g8_4_22, hpr_g8_4_22⟩
  | 23 => exact ⟨ivs_g8_4_23, hpr_g8_4_23⟩
  | 24 => exact ⟨ivs_g8_4_24, hpr_g8_4_24⟩
  | 25 => exact ⟨ivs_g8_4_25, hpr_g8_4_25⟩
  | 26 => exact ⟨ivs_g8_4_26, hpr_g8_4_26⟩
  | 27 => exact ⟨ivs_g8_4_27, hpr_g8_4_27⟩
  | 28 => exact ⟨ivs_g8_4_28, hpr_g8_4_28⟩
  | 29 => exact ⟨ivs_g8_4_29, hpr_g8_4_29⟩
  | 30 => exact ⟨ivs_g8_4_30, hpr_g8_4_30⟩
  | 31 => exact ⟨ivs_g8_4_31, hpr_g8_4_31⟩
  | 32 => exact ⟨ivs_g8_4_32, hpr_g8_4_32⟩
  | 33 => exact ⟨ivs_g8_4_33, hpr_g8_4_33⟩
  | 34 => exact ⟨ivs_g8_4_34, hpr_g8_4_34⟩
  | 35 => exact ⟨ivs_g8_4_35, hpr_g8_4_35⟩
  | 36 => exact ⟨ivs_g8_4_36, hpr_g8_4_36⟩
  | 37 => exact ⟨ivs_g8_4_37, hpr_g8_4_37⟩
  | 38 => exact ⟨ivs_g8_4_38, hpr_g8_4_38⟩
  | 39 => exact ⟨ivs_g8_4_39, hpr_g8_4_39⟩
  | 40 => exact ⟨ivs_g8_4_40, hpr_g8_4_40⟩
  | 41 => exact ⟨ivs_g8_4_41, hpr_g8_4_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
