import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup2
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

private abbrev pB_g8_4_0 := baseRank_92_43
private abbrev pT_g8_4_0 := tailRank_92_43
private theorem hpT_g8_4_0 : buildWUTables 92 43 = (pB_g8_4_0, pT_g8_4_0) := rank_eq_92_43
private abbrev pB_g8_4_2 := baseRank_85_39
private abbrev pT_g8_4_2 := tailRank_85_39
private theorem hpT_g8_4_2 : buildWUTables 85 39 = (pB_g8_4_2, pT_g8_4_2) := rank_eq_85_39
private abbrev pB_g8_4_8 := baseRank_72_32
private abbrev pT_g8_4_8 := tailRank_72_32
private theorem hpT_g8_4_8 : buildWUTables 72 32 = (pB_g8_4_8, pT_g8_4_8) := rank_eq_72_32
private abbrev pB_g8_4_11 := baseRank_80_39
private abbrev pT_g8_4_11 := tailRank_80_39
private theorem hpT_g8_4_11 : buildWUTables 80 39 = (pB_g8_4_11, pT_g8_4_11) := rank_eq_80_39
private abbrev pB_g8_4_16 := baseRank_76_34
private abbrev pT_g8_4_16 := tailRank_76_34
private theorem hpT_g8_4_16 : buildWUTables 76 34 = (pB_g8_4_16, pT_g8_4_16) := rank_eq_76_34
private abbrev pB_g8_4_21 := baseRank_83_38
private abbrev pT_g8_4_21 := tailRank_83_38
private theorem hpT_g8_4_21 : buildWUTables 83 38 = (pB_g8_4_21, pT_g8_4_21) := rank_eq_83_38
private abbrev pB_g8_4_7 := baseRank_75_34
private abbrev pT_g8_4_7 := tailRank_75_34
private theorem hpT_g8_4_7 : buildWUTables 75 34 = (pB_g8_4_7, pT_g8_4_7) := rank_eq_75_34
private def pTbl_g8_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 7 => (pB_g8_4_7, pT_g8_4_7)
  | 0 => (pB_g8_4_0, pT_g8_4_0)
  | 2 => (pB_g8_4_2, pT_g8_4_2)
  | 8 => (pB_g8_4_8, pT_g8_4_8)
  | 11 => (pB_g8_4_11, pT_g8_4_11)
  | 16 => (pB_g8_4_16, pT_g8_4_16)
  | 21 => (pB_g8_4_21, pT_g8_4_21)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g8_4_4_2 : statsWU 296 85 39 = (478460, 80681140, 26355120, 16263163720) := groupStats_296_85_39
private def ivs_g8_4_4 : List AQInterval := [⟨2, 252, 5, 511276, 1272147, 25466744990, 24647746297, 0⟩, ⟨2, 252, 5, 1272148, 1311868, 0, 0, 0⟩, ⟨2, 251, 4, 1311869, 1691835, 134747230030, 134107234667, 0⟩, ⟨2, 250, 4, 1691836, 1705127, 59985710046, 59386756146, 0⟩, ⟨2, 261, 4, 1705128, 2238932, 0, 0, 0⟩, ⟨2, 262, 4, 2238933, 2280014, 0, 0, 0⟩, ⟨2, 245, 2, 2280015, 6000000, 0, 0, 0⟩]
private def mask_g8_4_4 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (478460, 80681140, 26355120, 16263163720)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_4 : checkProfileCanon false 4 8 4 ivs_g8_4_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_4) (mask := mask_g8_4_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_4_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_5_2 : statsWU 295 85 39 = (476580, 80124660, 26249220, 16098445640) := groupStats_295_85_39
private def ivs_g8_4_5 : List AQInterval := [⟨2, 256, 5, 642347, 1371681, 0, 0, 0⟩, ⟨2, 253, 4, 1371682, 1753796, 138369612442, 137722185239, 0⟩, ⟨2, 253, 4, 1753797, 1841643, 64472083248, 63861933948, 0⟩, ⟨2, 265, 4, 1841644, 2388850, 0, 0, 0⟩, ⟨2, 246, 2, 2388851, 6000000, 0, 0, 0⟩]
private def mask_g8_4_5 (i : Nat) : Bool := (i == 2)
private def pSt_g8_4_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (476580, 80124660, 26249220, 16098445640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_5 : checkProfileCanon false 5 8 4 ivs_g8_4_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_5) (mask := mask_g8_4_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_2.symm)
    (by intro i hi; unfold mask_g8_4_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_5_2.symm)
    (by decide +kernel)

private theorem hst_g8_4_6_2 : statsWU 294 85 39 = (474700, 79570060, 26143320, 15934838640) := groupStats_294_85_39
private theorem hst_g8_4_6_11 : statsWU 278 80 39 = (401520, 63606340, 20872020, 12043470460) := groupStats_278_80_39
private def ivs_g8_4_6 : List AQInterval := [⟨2, 257, 5, 773418, 1353369, 0, 0, 0⟩, ⟨11, 243, 4, 1353370, 1811256, 46654629138, 46101135708, 0⟩, ⟨11, 243, 4, 1811257, 1911589, 0, 0, 0⟩, ⟨2, 266, 4, 1911590, 2417411, 0, 0, 0⟩, ⟨2, 230, 1, 2417412, 6000000, 713055617470, 712815289550, 0⟩]
private def mask_g8_4_6 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (474700, 79570060, 26143320, 15934838640)
  | 11 => (401520, 63606340, 20872020, 12043470460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_6 : checkProfileCanon false 6 8 4 ivs_g8_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_6) (mask := mask_g8_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_6_2.symm | inr hi => subst hi; exact hst_g8_4_6_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_7_0 : statsWU 298 92 43 = (556600, 95328750, 33167530, 19398371850) := groupStats_298_92_43
private theorem hst_g8_4_7_2 : statsWU 293 85 39 = (472820, 79017340, 26037420, 15772338960) := groupStats_293_85_39
private theorem hst_g8_4_7_11 : statsWU 277 80 39 = (399840, 63139300, 20782720, 11913633340) := groupStats_277_80_39
private def ivs_g8_4_7 : List AQInterval := [⟨0, 260, 5, 904489, 1448949, 38560896980, 37641813793, 0⟩, ⟨0, 262, 5, 1448950, 1543199, 0, 0, 0⟩, ⟨11, 246, 4, 1543200, 2020081, 0, 0, 0⟩, ⟨2, 269, 4, 2020082, 2515147, 0, 0, 0⟩, ⟨11, 238, 2, 2515148, 3940775, 223181330391, 222871193991, 0⟩, ⟨11, 236, 2, 3940776, 5544462, 0, 0, 0⟩, ⟨11, 241, 2, 5544463, 6000000, 0, 0, 0⟩]
private def mask_g8_4_7 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (556600, 95328750, 33167530, 19398371850)
  | 2 => (472820, 79017340, 26037420, 15772338960)
  | 11 => (399840, 63139300, 20782720, 11913633340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_7 : checkProfileCanon false 7 8 4 ivs_g8_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_7) (mask := mask_g8_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_7_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_7_2.symm | inr hi => subst hi; exact hst_g8_4_7_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_8_0 : statsWU 297 92 43 = (554400, 94673150, 33033220, 19203003050) := groupStats_297_92_43
private theorem hst_g8_4_8_11 : statsWU 276 80 39 = (398160, 62673940, 20693420, 11784728620) := groupStats_276_80_39
private def ivs_g8_4_8 : List AQInterval := [⟨0, 264, 5, 1035560, 1584354, 0, 0, 0⟩, ⟨0, 266, 5, 1584355, 1634381, 0, 0, 0⟩, ⟨11, 249, 4, 1634382, 2118308, 0, 0, 0⟩, ⟨0, 273, 4, 2118309, 2585628, 0, 0, 0⟩, ⟨0, 274, 4, 2585629, 2628840, 0, 0, 0⟩, ⟨11, 237, 2, 2628841, 3729384, 221067334374, 220759198854, 0⟩, ⟨11, 237, 2, 3729385, 5491352, 0, 0, 0⟩, ⟨11, 242, 2, 5491353, 6000000, 0, 0, 0⟩]
private def mask_g8_4_8 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (554400, 94673150, 33033220, 19203003050)
  | 11 => (398160, 62673940, 20693420, 11784728620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_8 : checkProfileCanon false 8 8 4 ivs_g8_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_8) (mask := mask_g8_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_8_0.symm | inr hi => subst hi; exact hst_g8_4_8_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_9_0 : statsWU 296 92 43 = (552200, 94019750, 32898910, 19008943250) := groupStats_296_92_43
private theorem hst_g8_4_9_2 : statsWU 291 85 39 = (469060, 77917540, 25825620, 15450646520) := groupStats_291_85_39
private theorem hst_g8_4_9_11 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) := groupStats_275_80_39
private def ivs_g8_4_9 : List AQInterval := [⟨11, 244, 4, 1166631, 1655679, 66600590136, 66027653631, 0⟩, ⟨11, 245, 4, 1655680, 1957625, 0, 0, 0⟩, ⟨2, 265, 4, 1957626, 2351239, 0, 0, 0⟩, ⟨0, 280, 4, 2351240, 2859338, 0, 0, 0⟩, ⟨11, 242, 2, 2859339, 4123967, 217387322455, 217075185572, 0⟩, ⟨11, 240, 2, 4123968, 5673811, 0, 0, 0⟩, ⟨11, 243, 2, 5673812, 6000000, 0, 0, 0⟩]
private def mask_g8_4_9 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (552200, 94019750, 32898910, 19008943250)
  | 2 => (469060, 77917540, 25825620, 15450646520)
  | 11 => (396480, 62210260, 20604120, 11656752940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_9 : checkProfileCanon false 9 8 4 ivs_g8_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_9) (mask := mask_g8_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_9_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_9_2.symm | inr hi => subst hi; exact hst_g8_4_9_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_10_0 : statsWU 295 92 43 = (550000, 93368550, 32764600, 18816188050) := groupStats_295_92_43
private theorem hst_g8_4_10_2 : statsWU 290 85 39 = (467180, 77370460, 25719720, 15291446240) := groupStats_290_85_39
private theorem hst_g8_4_10_11 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) := groupStats_274_80_39
private def ivs_g8_4_10 : List AQInterval := [⟨11, 248, 4, 1297702, 1970841, 30122621283, 29569291020, 0⟩, ⟨11, 249, 4, 1970842, 2093940, 0, 0, 0⟩, ⟨2, 269, 4, 2093941, 2485177, 0, 0, 0⟩, ⟨11, 249, 3, 2485178, 2955341, 51671034636, 51277528236, 0⟩, ⟨11, 250, 3, 2955342, 3046651, 35541046731, 35155543851, 0⟩, ⟨0, 259, 2, 3046652, 4546987, 508555896344, 508134052084, 0⟩, ⟨0, 258, 2, 4546988, 6000000, 0, 0, 0⟩]
private def mask_g8_4_10 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (550000, 93368550, 32764600, 18816188050)
  | 2 => (467180, 77370460, 25719720, 15291446240)
  | 11 => (394800, 61748260, 20514820, 11529702940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_10 : checkProfileCanon false 10 8 4 ivs_g8_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_10) (mask := mask_g8_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_10_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_10_2.symm | inr hi => subst hi; exact hst_g8_4_10_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_11_2 : statsWU 289 85 39 = (465300, 76825260, 25613820, 15133338240) := groupStats_289_85_39
private theorem hst_g8_4_11_11 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) := groupStats_273_80_39
private def ivs_g8_4_11 : List AQInterval := [⟨11, 251, 4, 1428773, 2110616, 12494629138, 11947916468, 0⟩, ⟨11, 252, 4, 2110617, 2177964, 0, 0, 0⟩, ⟨2, 272, 4, 2177965, 2571034, 0, 0, 0⟩, ⟨11, 252, 3, 2571035, 3050723, 73620998575, 73208818883, 0⟩, ⟨11, 252, 3, 3050724, 3178664, 20775052788, 20394885588, 0⟩, ⟨11, 245, 2, 3178665, 4363338, 195075326418, 194769191778, 0⟩, ⟨11, 243, 2, 4363339, 5689904, 0, 0, 0⟩, ⟨11, 246, 2, 5689905, 6000000, 0, 0, 0⟩]
private def mask_g8_4_11 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g8_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465300, 76825260, 25613820, 15133338240)
  | 11 => (393120, 61287940, 20425520, 11403575260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_11 : checkProfileCanon false 11 8 4 ivs_g8_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_11) (mask := mask_g8_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_11_2.symm | inr hi => subst hi; exact hst_g8_4_11_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_12_0 : statsWU 293 92 43 = (545600, 92072750, 32495980, 18434573850) := groupStats_293_92_43
private theorem hst_g8_4_12_11 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private def ivs_g8_4_12 : List AQInterval := [⟨11, 254, 4, 1559844, 2217080, 0, 0, 0⟩, ⟨0, 275, 4, 2217081, 2628567, 0, 0, 0⟩, ⟨0, 277, 4, 2628568, 2711627, 0, 0, 0⟩, ⟨11, 255, 3, 2711628, 3310590, 42391016556, 41992174476, 0⟩, ⟨11, 255, 3, 3310591, 3371824, 7335052788, 6957553428, 0⟩, ⟨0, 263, 2, 3371825, 4738989, 497279086284, 496854647232, 0⟩, ⟨0, 260, 2, 4738990, 6000000, 0, 0, 0⟩]
private def mask_g8_4_12 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (545600, 92072750, 32495980, 18434573850)
  | 11 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_12 : checkProfileCanon false 12 8 4 ivs_g8_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_12) (mask := mask_g8_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_12_0.symm | inr hi => subst hi; exact hst_g8_4_12_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_13_0 : statsWU 292 92 43 = (543400, 91428150, 32361670, 18245706050) := groupStats_292_92_43
private theorem hst_g8_4_13_2 : statsWU 287 85 39 = (461540, 75740500, 25402020, 14820384040) := groupStats_287_85_39
private theorem hst_g8_4_13_11 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private def ivs_g8_4_13 : List AQInterval := [⟨2, 267, 4, 1690915, 2187406, 85947160280, 85285528417, 0⟩, ⟨2, 269, 4, 2187407, 2450737, 0, 0, 0⟩, ⟨0, 280, 4, 2450738, 2817392, 0, 0, 0⟩, ⟨11, 256, 3, 2817393, 3394159, 26159028600, 25768190040, 0⟩, ⟨11, 257, 3, 3394160, 3486927, 0, 0, 0⟩, ⟨11, 248, 2, 3486928, 4608487, 172781330391, 172481198391, 0⟩, ⟨11, 247, 2, 4608488, 5827117, 0, 0, 0⟩, ⟨11, 249, 2, 5827118, 6000000, 0, 0, 0⟩]
private def mask_g8_4_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (543400, 91428150, 32361670, 18245706050)
  | 2 => (461540, 75740500, 25402020, 14820384040)
  | 11 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_13 : checkProfileCanon false 13 8 4 ivs_g8_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_13) (mask := mask_g8_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_13_2.symm | inr hi => subst hi; exact hst_g8_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_14_0 : statsWU 291 92 43 = (541200, 90785750, 32227360, 18058125250) := groupStats_291_92_43
private theorem hst_g8_4_14_2 : statsWU 286 85 39 = (459660, 75200940, 25296120, 14665530320) := groupStats_286_85_39
private theorem hst_g8_4_14_11 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private def ivs_g8_4_14 : List AQInterval := [⟨2, 272, 4, 1821986, 2489597, 21719986238, 21076627888, 0⟩, ⟨2, 272, 4, 2489598, 2531442, 0, 0, 0⟩, ⟨0, 283, 4, 2531443, 2913787, 0, 0, 0⟩, ⟨11, 259, 3, 2913788, 3533361, 30379010550, 29980168470, 0⟩, ⟨11, 259, 3, 3533362, 3596344, 0, 0, 0⟩, ⟨11, 247, 2, 3596345, 4634046, 142217350389, 141931224549, 0⟩, ⟨11, 247, 2, 4634047, 5660131, 0, 0, 0⟩, ⟨11, 250, 2, 5660132, 6000000, 0, 0, 0⟩]
private def mask_g8_4_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (541200, 90785750, 32227360, 18058125250)
  | 2 => (459660, 75200940, 25296120, 14665530320)
  | 11 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_14 : checkProfileCanon false 14 8 4 ivs_g8_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_14) (mask := mask_g8_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_14_2.symm | inr hi => subst hi; exact hst_g8_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_15_0 : statsWU 290 92 43 = (539000, 90145550, 32093050, 17871827050) := groupStats_290_92_43
private theorem hst_g8_4_15_2 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) := groupStats_285_85_39
private theorem hst_g8_4_15_11 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) := groupStats_269_80_39
private def ivs_g8_4_15 : List AQInterval := [⟨2, 275, 4, 1953057, 2589076, 0, 0, 0⟩, ⟨2, 276, 4, 2589077, 2606721, 0, 0, 0⟩, ⟨0, 286, 4, 2606722, 2997864, 0, 0, 0⟩, ⟨11, 260, 3, 2997865, 3617098, 14105022573, 13714184013, 0⟩, ⟨11, 261, 3, 3617099, 3698601, 0, 0, 0⟩, ⟨0, 288, 3, 3698602, 4512698, 0, 0, 0⟩, ⟨0, 262, 2, 4512699, 6000000, 0, 0, 0⟩]
private def mask_g8_4_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (539000, 90145550, 32093050, 17871827050)
  | 2 => (457780, 74663260, 25190220, 14511753840)
  | 11 => (386400, 59463460, 20068320, 10908220540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_15 : checkProfileCanon false 15 8 4 ivs_g8_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_15) (mask := mask_g8_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_15_2.symm | inr hi => subst hi; exact hst_g8_4_15_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_16_0 : statsWU 289 92 43 = (536800, 89507550, 31958740, 17686807050) := groupStats_289_92_43
private theorem hst_g8_4_16_11 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) := groupStats_268_80_39
private def ivs_g8_4_16 : List AQInterval := [⟨0, 277, 4, 2084128, 2455254, 105514922834, 104756597254, 0⟩, ⟨0, 279, 4, 2455255, 2741392, 0, 0, 0⟩, ⟨11, 252, 3, 2741393, 3068975, 38231034636, 37840196076, 0⟩, ⟨11, 262, 3, 3068976, 3701017, 16937010550, 16540836707, 0⟩, ⟨0, 289, 3, 3701018, 4505504, 45717063497, 45180799867, 0⟩, ⟨0, 264, 2, 4505505, 6000000, 0, 0, 0⟩]
private def mask_g8_4_16 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (536800, 89507550, 31958740, 17686807050)
  | 11 => (384720, 59011540, 19979020, 10786654060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_16 : checkProfileCanon false 16 8 4 ivs_g8_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_16) (mask := mask_g8_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_16_0.symm | inr hi => subst hi; exact hst_g8_4_16_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_17_0 : statsWU 288 92 43 = (534600, 88871750, 31824430, 17503060850) := groupStats_288_92_43
private theorem hst_g8_4_17_11 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) := groupStats_267_80_39
private def ivs_g8_4_17 : List AQInterval := [⟨0, 281, 4, 2215199, 2655538, 70314922834, 69560964254, 0⟩, ⟨0, 283, 4, 2655539, 2871106, 0, 0, 0⟩, ⟨11, 256, 3, 2871107, 3333477, 26159028600, 25768190040, 0⟩, ⟨11, 256, 3, 3333478, 3355954, 8661046731, 8280879531, 0⟩, ⟨11, 267, 3, 3355955, 3975218, 0, 0, 0⟩, ⟨0, 295, 3, 3975219, 4811327, 29048240740, 28505010554, 0⟩, ⟨0, 295, 3, 4811328, 4852577, 0, 0, 0⟩, ⟨0, 265, 2, 4852578, 6000000, 0, 0, 0⟩]
private def mask_g8_4_17 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (534600, 88871750, 31824430, 17503060850)
  | 11 => (383040, 58561300, 19889720, 10665989740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_17 : checkProfileCanon false 17 8 4 ivs_g8_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_17) (mask := mask_g8_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_17_0.symm | inr hi => subst hi; exact hst_g8_4_17_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_18_0 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) := groupStats_287_92_43
private theorem hst_g8_4_18_2 : statsWU 282 85 39 = (452140, 73061500, 24872520, 14056850240) := groupStats_282_85_39
private theorem hst_g8_4_18_11 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) := groupStats_266_80_39
private def ivs_g8_4_18 : List AQInterval := [⟨0, 285, 4, 2346270, 2916317, 0, 0, 0⟩, ⟨0, 287, 4, 2916318, 2970781, 0, 0, 0⟩, ⟨11, 258, 3, 2970782, 3464613, 11351034636, 10965531756, 0⟩, ⟨11, 259, 3, 3464614, 3536893, 0, 0, 0⟩, ⟨2, 281, 3, 3536894, 4189675, 0, 0, 0⟩, ⟨11, 255, 2, 4189676, 5104572, 130347334374, 130057206774, 0⟩, ⟨11, 255, 2, 5104573, 5970790, 0, 0, 0⟩, ⟨11, 256, 2, 5970791, 6000000, 0, 0, 0⟩]
private def mask_g8_4_18 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532400, 88238150, 31690120, 17320584050)
  | 2 => (452140, 73061500, 24872520, 14056850240)
  | 11 => (381360, 58112740, 19800420, 10546224220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_18 : checkProfileCanon false 18 8 4 ivs_g8_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_18) (mask := mask_g8_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_18_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_18_2.symm | inr hi => subst hi; exact hst_g8_4_18_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_19_0 : statsWU 286 92 43 = (530200, 87606750, 31555810, 17139372250) := groupStats_286_92_43
private theorem hst_g8_4_19_2 : statsWU 281 85 39 = (450260, 72531340, 24766620, 13907345120) := groupStats_281_85_39
private theorem hst_g8_4_19_11 : statsWU 265 80 39 = (379680, 57665860, 19711120, 10427354140) := groupStats_265_80_39
private def ivs_g8_4_19 : List AQInterval := [⟨0, 289, 4, 2477341, 2968774, 0, 0, 0⟩, ⟨11, 259, 3, 2968775, 3389851, 47870992608, 47461555392, 0⟩, ⟨11, 259, 3, 3389852, 3519816, 0, 0, 0⟩, ⟨2, 281, 3, 3519817, 4169263, 9515652414, 9058880094, 0⟩, ⟨0, 298, 3, 4169264, 4976731, 0, 0, 0⟩, ⟨0, 268, 2, 4976732, 6000000, 0, 0, 0⟩]
private def mask_g8_4_19 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530200, 87606750, 31555810, 17139372250)
  | 2 => (450260, 72531340, 24766620, 13907345120)
  | 11 => (379680, 57665860, 19711120, 10427354140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_19 : checkProfileCanon false 19 8 4 ivs_g8_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_19) (mask := mask_g8_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_19_2.symm | inr hi => subst hi; exact hst_g8_4_19_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_20_0 : statsWU 285 92 43 = (528000, 86977550, 31421500, 16959421050) := groupStats_285_92_43
private theorem hst_g8_4_20_2 : statsWU 280 85 39 = (448380, 72003060, 24660720, 13758898440) := groupStats_280_85_39
private theorem hst_g8_4_20_11 : statsWU 264 80 39 = (378000, 57220660, 19621820, 10309376140) := groupStats_264_80_39
private def ivs_g8_4_20 : List AQInterval := [⟨0, 287, 4, 2608412, 2902774, 0, 0, 0⟩, ⟨11, 257, 3, 2902775, 3278973, 44995004556, 44590881582, 0⟩, ⟨11, 258, 3, 3278974, 3432865, 0, 0, 0⟩, ⟨2, 278, 3, 3432866, 3966298, 33566852414, 33107096242, 0⟩, ⟨2, 278, 3, 3966299, 4000586, 0, 0, 0⟩, ⟨0, 294, 3, 4000587, 4775965, 0, 0, 0⟩, ⟨0, 275, 2, 4775966, 5771953, 308635906459, 308242880429, 0⟩, ⟨0, 272, 2, 5771954, 6000000, 0, 0, 0⟩]
private def mask_g8_4_20 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (528000, 86977550, 31421500, 16959421050)
  | 2 => (448380, 72003060, 24660720, 13758898440)
  | 11 => (378000, 57220660, 19621820, 10309376140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_20 : checkProfileCanon false 20 8 4 ivs_g8_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_20) (mask := mask_g8_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_20_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_20_2.symm | inr hi => subst hi; exact hst_g8_4_20_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_21_0 : statsWU 284 92 43 = (525800, 86350550, 31287190, 16780726050) := groupStats_284_92_43
private theorem hst_g8_4_21_11 : statsWU 263 80 39 = (376320, 56777140, 19532520, 10192286860) := groupStats_263_80_39
private def ivs_g8_4_21 : List AQInterval := [⟨0, 290, 4, 2739483, 2868360, 0, 0, 0⟩, ⟨11, 255, 3, 2868361, 3142601, 42201016556, 41802212191, 0⟩, ⟨11, 257, 3, 3142602, 3329830, 0, 0, 0⟩, ⟨11, 257, 3, 3329831, 3341390, 9997040680, 9614206037, 0⟩, ⟨11, 265, 3, 3341391, 3826331, 0, 0, 0⟩, ⟨0, 290, 3, 3826332, 4552084, 9989078760, 9463307046, 0⟩, ⟨0, 291, 3, 4552085, 4612947, 0, 0, 0⟩, ⟨11, 259, 2, 4612948, 5587097, 81737350389, 81463229829, 0⟩, ⟨11, 259, 2, 5587098, 6000000, 0, 0, 0⟩]
private def mask_g8_4_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (525800, 86350550, 31287190, 16780726050)
  | 11 => (376320, 56777140, 19532520, 10192286860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_21 : checkProfileCanon false 21 8 4 ivs_g8_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_21) (mask := mask_g8_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_21_0.symm | inr hi => subst hi; exact hst_g8_4_21_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_22_0 : statsWU 283 92 43 = (523600, 85725750, 31152880, 16603282850) := groupStats_283_92_43
private theorem hst_g8_4_22_11 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) := groupStats_262_80_39
private theorem hst_g8_4_22_16 : statsWU 245 76 34 = (313040, 44102520, 15346800, 7381904600) := groupStats_245_76_34
private def ivs_g8_4_22 : List AQInterval := [⟨16, 248, 3, 2870554, 3518208, 0, 0, 0⟩, ⟨11, 270, 3, 3518209, 4035412, 0, 0, 0⟩, ⟨0, 295, 3, 4035413, 4805911, 0, 0, 0⟩, ⟨0, 277, 2, 4805912, 5970030, 256709516623, 256326967820, 0⟩, ⟨11, 260, 2, 5970031, 6000000, 0, 0, 0⟩]
private def mask_g8_4_22 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 16))))
private def pSt_g8_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (523600, 85725750, 31152880, 16603282850)
  | 11 => (374640, 56335300, 19443220, 10076082940)
  | 16 => (313040, 44102520, 15346800, 7381904600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_22 : checkProfileCanon false 22 8 4 ivs_g8_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_22) (mask := mask_g8_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_11.symm | inr hi => subst hi; exact hpT_g8_4_16.symm)
    (by intro i hi; unfold mask_g8_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_22_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_22_11.symm | inr hi => subst hi; exact hst_g8_4_22_16.symm)
    (by decide +kernel)

private theorem hst_g8_4_23_0 : statsWU 282 92 43 = (521400, 85103150, 31018570, 16427087050) := groupStats_282_92_43
private theorem hst_g8_4_23_2 : statsWU 277 85 39 = (442740, 70429500, 24343020, 13319871440) := groupStats_277_85_39
private theorem hst_g8_4_23_11 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) := groupStats_261_80_39
private def ivs_g8_4_23 : List AQInterval := [⟨11, 262, 3, 3001625, 3398550, 50958974801, 50541855238, 0⟩, ⟨11, 262, 3, 3398551, 3633082, 0, 0, 0⟩, ⟨2, 281, 3, 3633083, 4126911, 0, 0, 0⟩, ⟨0, 297, 3, 4126912, 4891783, 0, 0, 0⟩, ⟨11, 264, 2, 4891784, 5928007, 77851338366, 77573216046, 0⟩, ⟨11, 263, 2, 5928008, 6000000, 0, 0, 0⟩]
private def mask_g8_4_23 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g8_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (521400, 85103150, 31018570, 16427087050)
  | 2 => (442740, 70429500, 24343020, 13319871440)
  | 11 => (372960, 55895140, 19353920, 9960761020)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_23 : checkProfileCanon false 23 8 4 ivs_g8_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_23) (mask := mask_g8_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g8_4_2.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_23_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g8_4_23_2.symm | inr hi => subst hi; exact hst_g8_4_23_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_24_0 : statsWU 281 92 43 = (519200, 84482750, 30884260, 16252134250) := groupStats_281_92_43
private theorem hst_g8_4_24_11 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) := groupStats_260_80_39
private def ivs_g8_4_24 : List AQInterval := [⟨11, 266, 3, 3132696, 3609288, 38770968900, 38353925958, 0⟩, ⟨11, 265, 3, 3609289, 3775722, 0, 0, 0⟩, ⟨0, 288, 3, 3775723, 4374243, 41153871120, 40621199943, 0⟩, ⟨0, 288, 3, 4374244, 4414638, 0, 0, 0⟩, ⟨0, 302, 3, 4414639, 5093843, 0, 0, 0⟩, ⟨0, 277, 2, 5093844, 5995082, 195448737078, 195081909078, 0⟩, ⟨0, 277, 2, 5995083, 6000000, 0, 0, 0⟩]
private def mask_g8_4_24 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (519200, 84482750, 30884260, 16252134250)
  | 11 => (371280, 55456660, 19264620, 9846317740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_24 : checkProfileCanon false 24 8 4 ivs_g8_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_24) (mask := mask_g8_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_24_0.symm | inr hi => subst hi; exact hst_g8_4_24_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_25_0 : statsWU 280 92 43 = (517000, 83864550, 30749950, 16078420050) := groupStats_280_92_43
private theorem hst_g8_4_25_11 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) := groupStats_259_80_39
private def ivs_g8_4_25 : List AQInterval := [⟨11, 267, 3, 3263767, 3835312, 5748998575, 5350291475, 0⟩, ⟨11, 268, 3, 3835313, 3897595, 0, 0, 0⟩, ⟨0, 291, 3, 3897596, 4558113, 12993871120, 12464693543, 0⟩, ⟨0, 291, 3, 4558114, 4569434, 0, 0, 0⟩, ⟨0, 305, 3, 4569435, 5195308, 0, 0, 0⟩, ⟨0, 278, 2, 5195309, 6000000, 200159131950, 199789683750, 0⟩]
private def mask_g8_4_25 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (517000, 83864550, 30749950, 16078420050)
  | 11 => (369600, 55019860, 19175320, 9732749740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_25 : checkProfileCanon false 25 8 4 ivs_g8_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_25) (mask := mask_g8_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_25_0.symm | inr hi => subst hi; exact hst_g8_4_25_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_26_0 : statsWU 279 92 43 = (514800, 83248550, 30615640, 15905940050) := groupStats_279_92_43
private theorem hst_g8_4_26_11 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) := groupStats_258_80_39
private def ivs_g8_4_26 : List AQInterval := [⟨11, 270, 3, 3394838, 3958416, 0, 0, 0⟩, ⟨0, 293, 3, 3958417, 4639185, 19656255892, 19120206245, 0⟩, ⟨0, 294, 3, 4639186, 4713498, 0, 0, 0⟩, ⟨0, 307, 3, 4713499, 5250170, 0, 0, 0⟩, ⟨0, 279, 2, 5250171, 6000000, 204895126831, 204523058828, 0⟩]
private def mask_g8_4_26 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514800, 83248550, 30615640, 15905940050)
  | 11 => (367920, 54584740, 19086020, 9620053660)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_26 : checkProfileCanon false 26 8 4 ivs_g8_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_26) (mask := mask_g8_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_26_0.symm | inr hi => subst hi; exact hst_g8_4_26_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_27_0 : statsWU 278 92 43 = (512600, 82634750, 30481330, 15734689850) := groupStats_278_92_43
private def ivs_g8_4_27 : List AQInterval := [⟨0, 283, 3, 3525909, 3869663, 135749040740, 135192572986, 0⟩, ⟨0, 284, 3, 3869664, 4093448, 0, 0, 0⟩, ⟨0, 293, 3, 4093449, 4651133, 0, 0, 0⟩, ⟨0, 306, 3, 4651134, 5202770, 0, 0, 0⟩, ⟨0, 279, 2, 5202771, 5908597, 235480716623, 235100801518, 0⟩, ⟨0, 279, 2, 5908598, 6000000, 143864747358, 143508400158, 0⟩]
private def mask_g8_4_27 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512600, 82634750, 30481330, 15734689850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_27 : checkProfileCanon false 27 8 4 ivs_g8_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_27) (mask := mask_g8_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_27_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_28_0 : statsWU 277 92 43 = (510400, 82023150, 30347020, 15564665050) := groupStats_277_92_43
private def ivs_g8_4_28 : List AQInterval := [⟨0, 289, 3, 3656980, 4212308, 116747418172, 116184348308, 0⟩, ⟨0, 289, 3, 4212309, 4419843, 0, 0, 0⟩, ⟨0, 302, 3, 4419844, 5046187, 0, 0, 0⟩, ⟨0, 312, 3, 5046188, 5313354, 0, 0, 0⟩, ⟨0, 279, 2, 5313355, 6000000, 174328737078, 173964529278, 0⟩]
private def mask_g8_4_28 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510400, 82023150, 30347020, 15564665050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_28 : checkProfileCanon false 28 8 4 ivs_g8_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_28) (mask := mask_g8_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_28_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_29_0 : statsWU 276 92 43 = (508200, 81413750, 30212710, 15395861250) := groupStats_276_92_43
private def ivs_g8_4_29 : List AQInterval := [⟨0, 294, 3, 3788051, 4469107, 94577803245, 94011557778, 0⟩, ⟨0, 293, 3, 4469108, 4625588, 0, 0, 0⟩, ⟨0, 306, 3, 4625589, 5170883, 0, 0, 0⟩, ⟨0, 311, 3, 5170884, 5282011, 0, 0, 0⟩, ⟨0, 279, 2, 5282012, 5825099, 235323916623, 234944020971, 0⟩, ⟨0, 280, 2, 5825100, 6000000, 148523942214, 148164974814, 0⟩]
private def mask_g8_4_29 (i : Nat) : Bool := (i == 0)
private def pSt_g8_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508200, 81413750, 30212710, 15395861250)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_29 : checkProfileCanon false 29 8 4 ivs_g8_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_29) (mask := mask_g8_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_0.symm)
    (by intro i hi; unfold mask_g8_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_29_0.symm)
    (by decide +kernel)

private theorem hst_g8_4_30_0 : statsWU 275 92 43 = (506000, 80806550, 30078400, 15228274050) := groupStats_275_92_43
private theorem hst_g8_4_30_11 : statsWU 254 80 39 = (361200, 52861060, 18728820, 9177921340) := groupStats_254_80_39
private def ivs_g8_4_30 : List AQInterval := [⟨0, 295, 3, 3919122, 4676118, 23963440740, 23420841387, 0⟩, ⟨0, 296, 3, 4676119, 4761826, 0, 0, 0⟩, ⟨0, 307, 3, 4761827, 5181368, 0, 0, 0⟩, ⟨11, 265, 2, 5181369, 6000000, 51497350389, 51229232469, 0⟩]
private def mask_g8_4_30 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506000, 80806550, 30078400, 15228274050)
  | 11 => (361200, 52861060, 18728820, 9177921340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_30 : checkProfileCanon false 30 8 4 ivs_g8_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_30) (mask := mask_g8_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_30_0.symm | inr hi => subst hi; exact hst_g8_4_30_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_31_0 : statsWU 274 92 43 = (503800, 80201550, 29944090, 15061899050) := groupStats_274_92_43
private theorem hst_g8_4_31_11 : statsWU 253 80 39 = (359520, 52434340, 18639520, 9069534460) := groupStats_253_80_39
private def ivs_g8_4_31 : List AQInterval := [⟨0, 298, 3, 4050193, 4841127, 0, 0, 0⟩, ⟨0, 299, 3, 4841128, 4885768, 0, 0, 0⟩, ⟨0, 309, 3, 4885769, 5199552, 0, 0, 0⟩, ⟨11, 266, 2, 5199553, 6000000, 53539346374, 53269229162, 0⟩]
private def mask_g8_4_31 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (503800, 80201550, 29944090, 15061899050)
  | 11 => (359520, 52434340, 18639520, 9069534460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_31 : checkProfileCanon false 31 8 4 ivs_g8_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_31) (mask := mask_g8_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_31_0.symm | inr hi => subst hi; exact hst_g8_4_31_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_32_0 : statsWU 273 92 43 = (501600, 79598750, 29809780, 14896731850) := groupStats_273_92_43
private theorem hst_g8_4_32_11 : statsWU 252 80 39 = (357840, 52009300, 18550220, 8961999340) := groupStats_252_80_39
private def ivs_g8_4_32 : List AQInterval := [⟨0, 302, 3, 4181264, 4986713, 0, 0, 0⟩, ⟨0, 303, 3, 4986714, 5020991, 0, 0, 0⟩, ⟨0, 306, 3, 5020992, 5110657, 0, 0, 0⟩, ⟨11, 264, 2, 5110658, 5714782, 77683338366, 77405249394, 0⟩, ⟨11, 264, 2, 5714783, 6000000, 0, 0, 0⟩]
private def mask_g8_4_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501600, 79598750, 29809780, 14896731850)
  | 11 => (357840, 52009300, 18550220, 8961999340)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_32 : checkProfileCanon false 32 8 4 ivs_g8_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_32) (mask := mask_g8_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_32_0.symm | inr hi => subst hi; exact hst_g8_4_32_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_33_0 : statsWU 272 92 43 = (499400, 78998150, 29675470, 14732768050) := groupStats_272_92_43
private theorem hst_g8_4_33_11 : statsWU 251 80 39 = (356160, 51585940, 18460920, 8855312620) := groupStats_251_80_39
private def ivs_g8_4_33 : List AQInterval := [⟨0, 306, 3, 4312335, 5085006, 0, 0, 0⟩, ⟨11, 262, 2, 5085007, 5541642, 73595346374, 73321248046, 0⟩, ⟨11, 263, 2, 5541643, 5879367, 19255374588, 19003263708, 0⟩, ⟨11, 264, 2, 5879368, 6000000, 7185378633, 6937269513, 0⟩]
private def mask_g8_4_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g8_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499400, 78998150, 29675470, 14732768050)
  | 11 => (356160, 51585940, 18460920, 8855312620)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_33 : checkProfileCanon false 33 8 4 ivs_g8_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_33) (mask := mask_g8_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_33_0.symm | inr hi => subst hi; exact hst_g8_4_33_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_34_0 : statsWU 271 92 43 = (497200, 78399750, 29541160, 14570003250) := groupStats_271_92_43
private theorem hst_g8_4_34_7 : statsWU 189 75 34 = (224175, 25204865, 10762780, 3296069035) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 75 34 = (55125, 2890265, 2370655, 164248735)) (by decide +kernel : tailPlate 75 34 = (1470, 72975)) (by decide +kernel)
private def ivs_g8_4_34 : List AQInterval := [⟨0, 307, 3, 4443406, 5065201, 0, 0, 0⟩, ⟨7, 224, 2, 5065202, 6000000, 0, 0, 0⟩]
private def mask_g8_4_34 (i : Nat) : Bool := (i == 0) || (((i == 7)))
private def pSt_g8_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497200, 78399750, 29541160, 14570003250)
  | 7 => (224175, 25204865, 10762780, 3296069035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_34 : checkProfileCanon false 34 8 4 ivs_g8_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_34) (mask := mask_g8_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_0.symm | inr hi => subst hi; exact hpT_g8_4_7.symm)
    (by intro i hi; unfold mask_g8_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_34_0.symm | inr hi => subst hi; exact hst_g8_4_34_7.symm)
    (by decide +kernel)

private theorem hst_g8_4_35_8 : statsWU 182 72 32 = (198891, 21523073, 9150592, 2710081099) := groupStats_182_72_32
private theorem hst_g8_4_35_11 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) := groupStats_249_80_39
private def ivs_g8_4_35 : List AQInterval := [⟨8, 219, 2, 4574477, 5693986, 0, 0, 0⟩, ⟨8, 220, 2, 5693987, 5727830, 0, 0, 0⟩, ⟨11, 265, 2, 5727831, 6000000, 0, 0, 0⟩]
private def mask_g8_4_35 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (198891, 21523073, 9150592, 2710081099)
  | 11 => (352800, 50744260, 18282320, 8644470940)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_35 : checkProfileCanon false 35 8 4 ivs_g8_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_35) (mask := mask_g8_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_8.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_35_8.symm | inr hi => subst hi; exact hst_g8_4_35_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_36_8 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) := groupStats_181_72_32
private theorem hst_g8_4_36_11 : statsWU 248 80 39 = (351120, 50325940, 18193020, 8540309260) := groupStats_248_80_39
private def ivs_g8_4_36 : List AQInterval := [⟨8, 221, 2, 4705548, 5650201, 0, 0, 0⟩, ⟨11, 265, 2, 5650202, 6000000, 0, 0, 0⟩]
private def mask_g8_4_36 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (197538, 21276827, 9086220, 2665264327)
  | 11 => (351120, 50325940, 18193020, 8540309260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_36 : checkProfileCanon false 36 8 4 ivs_g8_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_36) (mask := mask_g8_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_8.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_36_8.symm | inr hi => subst hi; exact hst_g8_4_36_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_37_8 : statsWU 180 72 32 = (196185, 21031934, 9021848, 2620938694) := groupStats_180_72_32
private theorem hst_g8_4_37_11 : statsWU 247 80 39 = (349440, 49909300, 18103720, 8436982540) := groupStats_247_80_39
private def ivs_g8_4_37 : List AQInterval := [⟨8, 219, 2, 4836619, 5511494, 0, 0, 0⟩, ⟨11, 265, 2, 5511495, 5997395, 23247366505, 22991254262, 0⟩, ⟨11, 265, 2, 5997396, 6000000, 9175374588, 8925264588, 0⟩]
private def mask_g8_4_37 (i : Nat) : Bool := (i == 8) || ((i == 11))
private def pSt_g8_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 8 => (196185, 21031934, 9021848, 2620938694)
  | 11 => (349440, 49909300, 18103720, 8436982540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_37 : checkProfileCanon false 37 8 4 ivs_g8_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_37) (mask := mask_g8_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g8_4_8.symm | inr hi => subst hi; exact hpT_g8_4_11.symm)
    (by intro i hi; unfold mask_g8_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g8_4_37_8.symm | inr hi => subst hi; exact hst_g8_4_37_11.symm)
    (by decide +kernel)

private theorem hst_g8_4_38_16 : statsWU 229 76 34 = (288960, 38383520, 14136640, 6023130400) := groupStats_229_76_34
private def ivs_g8_4_38 : List AQInterval := [⟨16, 250, 2, 4967690, 5582005, 76188237539, 75955488349, 0⟩, ⟨16, 250, 2, 5582006, 5913203, 0, 0, 0⟩, ⟨16, 251, 2, 5913204, 6000000, 0, 0, 0⟩]
private def mask_g8_4_38 (i : Nat) : Bool := (i == 16)
private def pSt_g8_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (288960, 38383520, 14136640, 6023130400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_38 : checkProfileCanon false 38 8 4 ivs_g8_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_38) (mask := mask_g8_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_16.symm)
    (by intro i hi; unfold mask_g8_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_38_16.symm)
    (by decide +kernel)

private theorem hst_g8_4_39_21 : statsWU 235 83 38 = (348933, 47968271, 18645354, 7746886979) := groupStats_235_83_38
private def ivs_g8_4_39 : List AQInterval := [⟨21, 258, 2, 5098761, 5686809, 71961330019, 71681063105, 0⟩, ⟨21, 258, 2, 5686810, 5971809, 0, 0, 0⟩, ⟨21, 259, 2, 5971810, 6000000, 653368026, 402344529, 0⟩]
private def mask_g8_4_39 (i : Nat) : Bool := (i == 21)
private def pSt_g8_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (348933, 47968271, 18645354, 7746886979)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_39 : checkProfileCanon false 39 8 4 ivs_g8_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_39) (mask := mask_g8_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_21.symm)
    (by intro i hi; unfold mask_g8_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_39_21.symm)
    (by decide +kernel)

private theorem hst_g8_4_40_21 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) := groupStats_234_83_38
private def ivs_g8_4_40 : List AQInterval := [⟨21, 260, 2, 5229832, 6000000, 46911338391, 46639367586, 0⟩]
private def mask_g8_4_40 (i : Nat) : Bool := (i == 21)
private def pSt_g8_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (347139, 47546681, 18546697, 7647813329)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_40 : checkProfileCanon false 40 8 4 ivs_g8_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_40) (mask := mask_g8_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_21.symm)
    (by intro i hi; unfold mask_g8_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_40_21.symm)
    (by decide +kernel)

private theorem hst_g8_4_41_21 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) := groupStats_233_83_38
private def ivs_g8_4_41 : List AQInterval := [⟨21, 260, 2, 5360903, 6000000, 32105346810, 31839657339, 0⟩]
private def mask_g8_4_41 (i : Nat) : Bool := (i == 21)
private def pSt_g8_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (345345, 47126885, 18448040, 7549581065)
  | _ => (0, 0, 0, 0)
private theorem hpr_g8_4_41 : checkProfileCanon false 41 8 4 ivs_g8_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g8_4) (ySt := yStLit) (pSt := pSt_g8_4_41) (mask := mask_g8_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g8_4_21.symm)
    (by intro i hi; unfold mask_g8_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g8_4_41_21.symm)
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
