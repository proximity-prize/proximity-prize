import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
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

private abbrev pB_g3_1_0 := baseRank_97_46
private abbrev pT_g3_1_0 := tailRank_97_46
private theorem hpT_g3_1_0 : buildWUTables 97 46 = (pB_g3_1_0, pT_g3_1_0) := rank_eq_97_46
private abbrev pB_g3_1_1 := baseRank_68_30
private abbrev pT_g3_1_1 := tailRank_68_30
private theorem hpT_g3_1_1 : buildWUTables 68 30 = (pB_g3_1_1, pT_g3_1_1) := rank_eq_68_30
private abbrev pB_g3_1_2 := baseRank_90_42
private abbrev pT_g3_1_2 := tailRank_90_42
private theorem hpT_g3_1_2 : buildWUTables 90 42 = (pB_g3_1_2, pT_g3_1_2) := rank_eq_90_42
private abbrev pB_g3_1_3 := baseRank_70_35
private abbrev pT_g3_1_3 := tailRank_70_35
private theorem hpT_g3_1_3 : buildWUTables 70 35 = (pB_g3_1_3, pT_g3_1_3) := rank_eq_70_35
private abbrev pB_g3_1_4 := baseRank_52_24
private abbrev pT_g3_1_4 := tailRank_52_24
private theorem hpT_g3_1_4 : buildWUTables 52 24 = (pB_g3_1_4, pT_g3_1_4) := rank_eq_52_24
private abbrev pB_g3_1_5 := baseRank_67_33
private abbrev pT_g3_1_5 := tailRank_67_33
private theorem hpT_g3_1_5 : buildWUTables 67 33 = (pB_g3_1_5, pT_g3_1_5) := rank_eq_67_33
private abbrev pB_g3_1_6 := baseRank_57_26
private abbrev pT_g3_1_6 := tailRank_57_26
private theorem hpT_g3_1_6 : buildWUTables 57 26 = (pB_g3_1_6, pT_g3_1_6) := rank_eq_57_26
private abbrev pB_g3_1_7 := baseRank_80_37
private abbrev pT_g3_1_7 := tailRank_80_37
private theorem hpT_g3_1_7 : buildWUTables 80 37 = (pB_g3_1_7, pT_g3_1_7) := rank_eq_80_37
private abbrev pB_g3_1_8 := baseRank_77_35
private abbrev pT_g3_1_8 := tailRank_77_35
private theorem hpT_g3_1_8 : buildWUTables 77 35 = (pB_g3_1_8, pT_g3_1_8) := rank_eq_77_35
private abbrev pB_g3_1_9 := baseRank_68_31
private abbrev pT_g3_1_9 := tailRank_68_31
private theorem hpT_g3_1_9 : buildWUTables 68 31 = (pB_g3_1_9, pT_g3_1_9) := rank_eq_68_31
private abbrev pB_g3_1_10 := baseRank_55_24
private abbrev pT_g3_1_10 := tailRank_55_24
private theorem hpT_g3_1_10 : buildWUTables 55 24 = (pB_g3_1_10, pT_g3_1_10) := rank_eq_55_24
private def pTbl_g3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g3_1_0, pT_g3_1_0)
  | 1 => (pB_g3_1_1, pT_g3_1_1)
  | 2 => (pB_g3_1_2, pT_g3_1_2)
  | 3 => (pB_g3_1_3, pT_g3_1_3)
  | 4 => (pB_g3_1_4, pT_g3_1_4)
  | 5 => (pB_g3_1_5, pT_g3_1_5)
  | 6 => (pB_g3_1_6, pT_g3_1_6)
  | 7 => (pB_g3_1_7, pT_g3_1_7)
  | 8 => (pB_g3_1_8, pT_g3_1_8)
  | 9 => (pB_g3_1_9, pT_g3_1_9)
  | 10 => (pB_g3_1_10, pT_g3_1_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g3_1_2_3 : statsWU 267 70 35 = (301968, 45457308, 13763190, 8241625260) := groupStats_267_70_35
private theorem hst_g3_1_2_4 : statsWU 189 52 24 = (118900, 12737525, 4003350, 1638267275) := groupStats_189_52_24
private def ivs_g3_1_2 : List AQInterval := [⟨3, 224, 11, 262139, 498721, 48973349138, 47914880839, 0⟩, ⟨3, 225, 11, 498722, 564865, 0, 0, 0⟩, ⟨3, 229, 10, 564866, 717912, 0, 0, 0⟩, ⟨4, 168, 7, 717913, 924201, 0, 0, 0⟩, ⟨4, 135, 1, 924202, 6000000, 0, 0, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 3) || ((i == 4))
private def pSt_g3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (301968, 45457308, 13763190, 8241625260)
  | 4 => (118900, 12737525, 4003350, 1638267275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_2 : checkProfileCanon false 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_3.symm | inr hi => subst hi; exact hpT_g3_1_4.symm)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_2_3.symm | inr hi => subst hi; exact hst_g3_1_2_4.symm)
    (by decide +kernel)

private theorem hst_g3_1_3_4 : statsWU 188 52 24 = (118175, 12600500, 3978400, 1612369550) := groupStats_188_52_24
private theorem hst_g3_1_3_5 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) := groupStats_256_67_33
private theorem hst_g3_1_3_6 : statsWU 188 57 26 = (138672, 14948208, 5103018, 1919111040) := groupStats_188_57_26
private def ivs_g3_1_3 : List AQInterval := [⟨5, 221, 10, 393210, 646555, 31143509019, 30309525561, 0⟩, ⟨5, 221, 10, 646556, 673358, 0, 0, 0⟩, ⟨5, 224, 9, 673359, 816659, 47978958615, 47241976152, 0⟩, ⟨4, 172, 7, 816660, 998793, 0, 0, 0⟩, ⟨6, 147, 2, 998794, 2121485, 201385397253, 201279922293, 0⟩, ⟨6, 148, 2, 2121486, 4318647, 0, 0, 0⟩, ⟨6, 164, 2, 4318648, 6000000, 0, 0, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 4) || ((i == 5) || ((i == 6)))
private def pSt_g3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 4 => (118175, 12600500, 3978400, 1612369550)
  | 5 => (265965, 38380475, 11599525, 6671970025)
  | 6 => (138672, 14948208, 5103018, 1919111040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_3 : checkProfileCanon false 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => subst hi; exact hpT_g3_1_6.symm)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_3_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_3_5.symm | inr hi => subst hi; exact hst_g3_1_3_6.symm)
    (by decide +kernel)

private theorem hst_g3_1_4_3 : statsWU 265 70 35 = (299376, 44766540, 13642650, 8057534940) := groupStats_265_70_35
private theorem hst_g3_1_4_4 : statsWU 187 52 24 = (117450, 12464200, 3953450, 1586745150) := groupStats_187_52_24
private theorem hst_g3_1_4_5 : statsWU 255 67 33 = (264775, 38075835, 11546570, 6593982185) := groupStats_255_67_33
private theorem hst_g3_1_4_6 : statsWU 187 57 26 = (137808, 14785776, 5070438, 1888573824) := groupStats_187_57_26
private def ivs_g3_1_4 : List AQInterval := [⟨3, 229, 10, 524281, 580577, 60215238511, 59270256632, 0⟩, ⟨3, 232, 10, 580578, 737997, 0, 0, 0⟩, ⟨5, 227, 9, 737998, 885501, 4929428441, 4225507741, 0⟩, ⟨6, 173, 7, 885502, 1031219, 0, 0, 0⟩, ⟨6, 174, 7, 1031220, 1058218, 0, 0, 0⟩, ⟨4, 175, 6, 1058219, 1299730, 0, 0, 0⟩, ⟨4, 136, 1, 1299731, 6000000, 0, 0, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 3) || ((i == 4) || ((i == 5) || ((i == 6))))
private def pSt_g3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 3 => (299376, 44766540, 13642650, 8057534940)
  | 4 => (117450, 12464200, 3953450, 1586745150)
  | 5 => (264775, 38075835, 11546570, 6593982185)
  | 6 => (137808, 14785776, 5070438, 1888573824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_4 : checkProfileCanon false 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_3.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_4.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_5.symm | inr hi => subst hi; exact hpT_g3_1_6.symm)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_4_3.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_4_4.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_4_5.symm | inr hi => subst hi; exact hst_g3_1_4_6.symm)
    (by decide +kernel)

private theorem hst_g3_1_12_7 : statsWU 211 80 37 = (287584, 35856458, 14781088, 5219894966) := groupStats_211_80_37
private theorem hst_g3_1_12_8 : statsWU 205 77 35 = (259290, 31365834, 12813318, 4434268704) := groupStats_205_77_35
private theorem hst_g3_1_12_9 : statsWU 179 68 31 = (177536, 18782640, 7741568, 2320634768) := groupStats_179_68_31
private def ivs_g3_1_12 : List AQInterval := [⟨7, 228, 7, 1572849, 1756666, 27150409460, 26515596535, 0⟩, ⟨7, 228, 7, 1756667, 1804671, 0, 0, 0⟩, ⟨8, 221, 6, 1804672, 2124922, 0, 0, 0⟩, ⟨9, 186, 4, 2124923, 2614177, 15932288389, 15727202159, 0⟩, ⟨9, 188, 4, 2614178, 2723108, 0, 0, 0⟩, ⟨9, 143, 1, 2723109, 6000000, 0, 0, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 7) || ((i == 8) || ((i == 9)))
private def pSt_g3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 7 => (287584, 35856458, 14781088, 5219894966)
  | 8 => (259290, 31365834, 12813318, 4434268704)
  | 9 => (177536, 18782640, 7741568, 2320634768)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_12 : checkProfileCanon false 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_7.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_8.symm | inr hi => subst hi; exact hpT_g3_1_9.symm)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_12_7.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_12_8.symm | inr hi => subst hi; exact hst_g3_1_12_9.symm)
    (by decide +kernel)

private theorem hst_g3_1_13_0 : statsWU 292 97 46 = (597558, 101234146, 37496318, 20249043464) := groupStats_292_97_46
private theorem hst_g3_1_13_1 : statsWU 197 68 30 = (198276, 22775948, 8652224, 3081067184) := groupStats_197_68_30
private def ivs_g3_1_13 : List AQInterval := [⟨0, 315, 9, 1703920, 1865587, 9563809969, 7899180632, 0⟩, ⟨0, 308, 8, 1865588, 2021936, 69375585513, 67932026817, 0⟩, ⟨0, 309, 8, 2021937, 2058152, 0, 0, 0⟩, ⟨1, 212, 5, 2058153, 2241754, 33602417459, 33287579785, 0⟩, ⟨1, 212, 5, 2241755, 2274634, 0, 0, 0⟩, ⟨0, 313, 7, 2274635, 2509632, 0, 0, 0⟩, ⟨1, 211, 4, 2509633, 2843572, 50917781566, 50665946204, 0⟩, ⟨1, 211, 4, 2843573, 2888935, 0, 0, 0⟩, ⟨1, 163, 1, 2888936, 6000000, 0, 0, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (597558, 101234146, 37496318, 20249043464)
  | 1 => (198276, 22775948, 8652224, 3081067184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_13 : checkProfileCanon false 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_13_0.symm | inr hi => subst hi; exact hst_g3_1_13_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_14_0 : statsWU 291 97 46 = (595114, 100520498, 37338868, 20040658248) := groupStats_291_97_46
private theorem hst_g3_1_14_1 : statsWU 196 68 30 = (197067, 22537775, 8597943, 3034147103) := groupStats_196_68_30
private def ivs_g3_1_14 : List AQInterval := [⟨0, 306, 8, 1834991, 1967512, 59881225959, 58454902224, 0⟩, ⟨0, 307, 8, 1967513, 1995219, 0, 0, 0⟩, ⟨0, 315, 8, 1995220, 2184539, 0, 0, 0⟩, ⟨1, 216, 5, 2184540, 2404591, 0, 0, 0⟩, ⟨1, 217, 5, 2404592, 2436682, 0, 0, 0⟩, ⟨1, 209, 4, 2436683, 2692101, 74700171434, 74441363164, 0⟩, ⟨1, 208, 4, 2692102, 2717743, 12652217610, 12419439042, 0⟩, ⟨1, 216, 4, 2717744, 3122148, 0, 0, 0⟩, ⟨1, 217, 4, 3122149, 3163562, 0, 0, 0⟩, ⟨1, 192, 2, 3163563, 6000000, 0, 0, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (595114, 100520498, 37338868, 20040658248)
  | 1 => (197067, 22537775, 8597943, 3034147103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_14 : checkProfileCanon false 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_14_0.symm | inr hi => subst hi; exact hst_g3_1_14_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_15_0 : statsWU 290 97 46 = (592670, 99809294, 37181418, 19833697884) := groupStats_290_97_46
private theorem hst_g3_1_15_1 : statsWU 195 68 30 = (195858, 22300811, 8543662, 2987702159) := groupStats_195_68_30
private def ivs_g3_1_15 : List AQInterval := [⟨0, 315, 8, 1966062, 2172489, 0, 0, 0⟩, ⟨0, 316, 8, 2172490, 2193963, 0, 0, 0⟩, ⟨1, 217, 5, 2193964, 2419401, 9564017459, 9252162049, 0⟩, ⟨0, 321, 7, 2419402, 2670661, 47564793324, 46285841547, 0⟩, ⟨0, 321, 7, 2670662, 2687961, 0, 0, 0⟩, ⟨1, 215, 4, 2687962, 3072432, 0, 0, 0⟩, ⟨1, 216, 4, 3072433, 3115061, 0, 0, 0⟩, ⟨1, 172, 1, 3115062, 6000000, 299465443486, 299366154977, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (592670, 99809294, 37181418, 19833697884)
  | 1 => (195858, 22300811, 8543662, 2987702159)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_15 : checkProfileCanon false 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_15_0.symm | inr hi => subst hi; exact hst_g3_1_15_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_16_0 : statsWU 289 97 46 = (590226, 99100534, 37023968, 19628157484) := groupStats_289_97_46
private theorem hst_g3_1_16_1 : statsWU 194 68 30 = (194649, 22065056, 8489381, 2941729934) := groupStats_194_68_30
private def ivs_g3_1_16 : List AQInterval := [⟨0, 323, 8, 2097133, 2293454, 0, 0, 0⟩, ⟨0, 315, 7, 2293455, 2489254, 109875175828, 108581547755, 0⟩, ⟨0, 315, 7, 2489255, 2534682, 0, 0, 0⟩, ⟨1, 211, 4, 2534683, 2819149, 49653781566, 49402103019, 0⟩, ⟨1, 211, 4, 2819150, 2859952, 20345002068, 20105098938, 0⟩, ⟨1, 220, 4, 2859953, 3272141, 0, 0, 0⟩, ⟨1, 172, 1, 3272142, 6000000, 288172644753, 288075260256, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (590226, 99100534, 37023968, 19628157484)
  | 1 => (194649, 22065056, 8489381, 2941729934)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_16 : checkProfileCanon false 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_16_0.symm | inr hi => subst hi; exact hst_g3_1_16_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_17_0 : statsWU 288 97 46 = (587782, 98394218, 36866518, 19424032160) := groupStats_288_97_46
private theorem hst_g3_1_17_1 : statsWU 193 68 30 = (193440, 21830510, 8435100, 2896228010) := groupStats_193_68_30
private def ivs_g3_1_17 : List AQInterval := [⟨1, 220, 5, 2228204, 2472041, 13138398639, 12818628240, 0⟩, ⟨1, 220, 5, 2472042, 2495617, 0, 0, 0⟩, ⟨0, 324, 7, 2495618, 2738211, 0, 0, 0⟩, ⟨1, 216, 4, 2738212, 3100819, 0, 0, 0⟩, ⟨1, 217, 4, 3100820, 3142824, 0, 0, 0⟩, ⟨1, 207, 3, 3142825, 3573043, 97410730464, 97212239595, 0⟩, ⟨1, 207, 3, 3573044, 3782501, 0, 0, 0⟩, ⟨1, 196, 2, 3782502, 6000000, 0, 0, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (587782, 98394218, 36866518, 19424032160)
  | 1 => (193440, 21830510, 8435100, 2896228010)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_17 : checkProfileCanon false 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_17_0.symm | inr hi => subst hi; exact hst_g3_1_17_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_18_0 : statsWU 287 97 46 = (585338, 97690346, 36709068, 19221317024) := groupStats_287_97_46
private theorem hst_g3_1_18_1 : statsWU 192 68 30 = (192231, 21597173, 8380819, 2851193969) := groupStats_192_68_30
private def ivs_g3_1_18 : List AQInterval := [⟨0, 321, 7, 2359275, 2643485, 40729593324, 39451489539, 0⟩, ⟨0, 321, 7, 2643486, 2659611, 0, 0, 0⟩, ⟨1, 215, 4, 2659612, 2940712, 57794561395, 57533864993, 0⟩, ⟨1, 214, 4, 2940713, 3001179, 0, 0, 0⟩, ⟨1, 224, 4, 3001180, 3412940, 0, 0, 0⟩, ⟨1, 213, 3, 3412941, 4062093, 42505141911, 42318007227, 0⟩, ⟨1, 213, 3, 4062094, 4156548, 0, 0, 0⟩, ⟨1, 198, 2, 4156549, 6000000, 0, 0, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (585338, 97690346, 36709068, 19221317024)
  | 1 => (192231, 21597173, 8380819, 2851193969)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_18 : checkProfileCanon false 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_18_0.symm | inr hi => subst hi; exact hst_g3_1_18_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_19_0 : statsWU 286 97 46 = (582894, 96988918, 36551618, 19020007188) := groupStats_286_97_46
private theorem hst_g3_1_19_1 : statsWU 191 68 30 = (191022, 21365045, 8326538, 2806625393) := groupStats_191_68_30
private theorem hst_g3_1_19_10 : statsWU 161 55 24 = (107600, 10086400, 3790700, 1115053200) := groupStats_161_55_24
private def ivs_g3_1_19 : List AQInterval := [⟨0, 327, 7, 2490346, 2778033, 0, 0, 0⟩, ⟨0, 328, 7, 2778034, 2798227, 0, 0, 0⟩, ⟨1, 219, 4, 2798228, 3133368, 38450561395, 38192264858, 0⟩, ⟨1, 218, 4, 3133369, 3169513, 0, 0, 0⟩, ⟨10, 186, 3, 3169514, 3596680, 0, 0, 0⟩, ⟨1, 192, 2, 3596681, 4340660, 152271695886, 152132071383, 0⟩, ⟨1, 193, 2, 4340661, 5389488, 0, 0, 0⟩, ⟨1, 199, 2, 5389489, 6000000, 0, 0, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 0) || ((i == 1) || ((i == 10)))
private def pSt_g3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (582894, 96988918, 36551618, 19020007188)
  | 1 => (191022, 21365045, 8326538, 2806625393)
  | 10 => (107600, 10086400, 3790700, 1115053200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_19 : checkProfileCanon false 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g3_1_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g3_1_1.symm | inr hi => subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g3_1_19_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g3_1_19_1.symm | inr hi => subst hi; exact hst_g3_1_19_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_20_1 : statsWU 190 68 30 = (189813, 21134126, 8272257, 2762519864) := groupStats_190_68_30
private def ivs_g3_1_20 : List AQInterval := [⟨1, 214, 4, 2621417, 2889800, 53349766402, 53091609212, 0⟩, ⟨1, 214, 4, 2889801, 2980895, 0, 0, 0⟩, ⟨1, 223, 4, 2980896, 3358543, 0, 0, 0⟩, ⟨1, 210, 3, 3358544, 3884306, 33250753484, 33069361405, 0⟩, ⟨1, 210, 3, 3884307, 3912246, 8972365156, 8798618900, 0⟩, ⟨1, 200, 2, 3912247, 4946888, 160271680691, 160125031273, 0⟩, ⟨1, 198, 2, 4946889, 5817524, 0, 0, 0⟩, ⟨1, 200, 2, 5817525, 6000000, 0, 0, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (189813, 21134126, 8272257, 2762519864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_20 : checkProfileCanon false 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_20_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_21_1 : statsWU 189 68 30 = (188604, 20904416, 8217976, 2718874964) := groupStats_189_68_30
private def ivs_g3_1_21 : List AQInterval := [⟨1, 219, 4, 2752488, 3117077, 36092161395, 35834157447, 0⟩, ⟨1, 219, 4, 3117078, 3193297, 0, 0, 0⟩, ⟨1, 228, 4, 3193298, 3525750, 0, 0, 0⟩, ⟨1, 214, 3, 3525751, 4135968, 20729149614, 20547774606, 0⟩, ⟨1, 215, 3, 4135969, 4227574, 0, 0, 0⟩, ⟨1, 201, 2, 4227575, 6000000, 0, 0, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (188604, 20904416, 8217976, 2718874964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_21 : checkProfileCanon false 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_21_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_22_1 : statsWU 188 68 30 = (187395, 20675915, 8163695, 2675688275) := groupStats_188_68_30
private def ivs_g3_1_22 : List AQInterval := [⟨1, 223, 4, 2883559, 3302262, 16748161395, 16492557312, 0⟩, ⟨1, 224, 4, 3302263, 3376515, 0, 0, 0⟩, ⟨1, 210, 3, 3376516, 3868128, 32940353484, 32758999914, 0⟩, ⟨1, 210, 3, 3868129, 3894297, 8882765156, 8709030016, 0⟩, ⟨1, 222, 3, 3894298, 4593713, 0, 0, 0⟩, ⟨1, 203, 2, 4593714, 6000000, 0, 0, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (187395, 20675915, 8163695, 2675688275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_22 : checkProfileCanon false 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_22_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_23_1 : statsWU 187 68 30 = (186186, 20448623, 8109414, 2632957379) := groupStats_187_68_30
private def ivs_g3_1_23 : List AQInterval := [⟨1, 227, 4, 3014630, 3469359, 0, 0, 0⟩, ⟨1, 228, 4, 3469360, 3502440, 0, 0, 0⟩, ⟨1, 213, 3, 3502441, 4068703, 17465153484, 17285719806, 0⟩, ⟨1, 214, 3, 4068704, 4151073, 0, 0, 0⟩, ⟨1, 198, 2, 4151074, 4934521, 99298901030, 99167890633, 0⟩, ⟨1, 198, 2, 4934522, 5381064, 0, 0, 0⟩, ⟨1, 204, 2, 5381065, 6000000, 0, 0, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (186186, 20448623, 8109414, 2632957379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_23 : checkProfileCanon false 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_23_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_24_1 : statsWU 186 68 30 = (184977, 20222540, 8055133, 2590679858) := groupStats_186_68_30
private def ivs_g3_1_24 : List AQInterval := [⟨1, 231, 4, 3145701, 3562860, 0, 0, 0⟩, ⟨1, 215, 3, 3562861, 4165784, 22905145756, 22721969162, 0⟩, ⟨1, 216, 3, 4165785, 4263753, 0, 0, 0⟩, ⟨1, 199, 2, 4263754, 5046994, 84422103614, 84293964718, 0⟩, ⟨1, 199, 2, 5046995, 5366209, 0, 0, 0⟩, ⟨1, 205, 2, 5366210, 6000000, 0, 0, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (184977, 20222540, 8055133, 2590679858)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_24 : checkProfileCanon false 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_24_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_25_1 : statsWU 185 68 30 = (183768, 19997666, 8000852, 2548853294) := groupStats_185_68_30
private def ivs_g3_1_25 : List AQInterval := [⟨1, 207, 3, 3276772, 3552935, 70076341911, 69885786675, 0⟩, ⟨1, 208, 3, 3552936, 3680842, 2889172979, 2719287151, 0⟩, ⟨1, 208, 3, 3680843, 3707504, 26645961256, 26468474069, 0⟩, ⟨1, 217, 3, 3707505, 4311306, 0, 0, 0⟩, ⟨1, 200, 2, 4311307, 5083212, 87602901030, 87473341668, 0⟩, ⟨1, 200, 2, 5083213, 5367017, 0, 0, 0⟩, ⟨1, 206, 2, 5367018, 6000000, 0, 0, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (183768, 19997666, 8000852, 2548853294)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_25 : checkProfileCanon false 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_25_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_26_1 : statsWU 184 68 30 = (182559, 19774001, 7946571, 2507475269) := groupStats_184_68_30
private def ivs_g3_1_26 : List AQInterval := [⟨1, 212, 3, 3407843, 3877570, 59618734264, 59426440565, 0⟩, ⟨1, 212, 3, 3877571, 3992539, 0, 0, 0⟩, ⟨1, 223, 3, 3992540, 4617153, 0, 0, 0⟩, ⟨1, 207, 2, 4617154, 5715436, 74300493327, 74169526203, 0⟩, ⟨1, 207, 2, 5715437, 6000000, 0, 0, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (182559, 19774001, 7946571, 2507475269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_26 : checkProfileCanon false 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_26_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_27_1 : statsWU 183 68 30 = (181350, 19551545, 7892290, 2466543365) := groupStats_183_68_30
private def ivs_g3_1_27 : List AQInterval := [⟨1, 213, 3, 3538914, 4036364, 16322753484, 16143461535, 0⟩, ⟨1, 216, 3, 4036365, 4240997, 0, 0, 0⟩, ⟨1, 228, 3, 4240998, 4835837, 0, 0, 0⟩, ⟨1, 211, 2, 4835838, 6000000, 69238088239, 69105729233, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (181350, 19551545, 7892290, 2466543365)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_27 : checkProfileCanon false 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_27_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_28_1 : statsWU 182 68 30 = (180141, 19330298, 7838009, 2426055164) := groupStats_182_68_30
private def ivs_g3_1_28 : List AQInterval := [⟨1, 220, 3, 3669985, 4261534, 54773915444, 54574751263, 0⟩, ⟨1, 220, 3, 4261535, 4448678, 0, 0, 0⟩, ⟨1, 232, 3, 4448679, 4992331, 0, 0, 0⟩, ⟨1, 208, 2, 4992332, 6000000, 0, 0, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (180141, 19330298, 7838009, 2426055164)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_28 : checkProfileCanon false 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_28_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_29_1 : statsWU 181 68 30 = (178932, 19110260, 7783728, 2386008248) := groupStats_181_68_30
private def ivs_g3_1_29 : List AQInterval := [⟨1, 222, 3, 3801056, 4500883, 15653930464, 15465582548, 0⟩, ⟨1, 223, 3, 4500884, 4592816, 0, 0, 0⟩, ⟨1, 205, 2, 4592817, 5537594, 67318098454, 67190033003, 0⟩, ⟨1, 205, 2, 5537595, 5748396, 0, 0, 0⟩, ⟨1, 208, 2, 5748397, 6000000, 0, 0, 0⟩]
private def mask_g3_1_29 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (178932, 19110260, 7783728, 2386008248)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_29 : checkProfileCanon false 29 3 1 ivs_g3_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_29) (mask := mask_g3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_29_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_30_1 : statsWU 180 68 30 = (177723, 18891431, 7729447, 2346400199) := groupStats_180_68_30
private def ivs_g3_1_30 : List AQInterval := [⟨1, 225, 3, 3932127, 4680994, 0, 0, 0⟩, ⟨1, 226, 3, 4680995, 4724351, 0, 0, 0⟩, ⟨1, 207, 2, 4724352, 5743906, 55711698454, 55585072922, 0⟩, ⟨1, 207, 2, 5743907, 5931380, 0, 0, 0⟩, ⟨1, 208, 2, 5931381, 6000000, 0, 0, 0⟩]
private def mask_g3_1_30 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (177723, 18891431, 7729447, 2346400199)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_30 : checkProfileCanon false 30 3 1 ivs_g3_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_30) (mask := mask_g3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_30_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_31_1 : statsWU 179 68 30 = (176514, 18673811, 7675166, 2307228599) := groupStats_179_68_30
private def ivs_g3_1_31 : List AQInterval := [⟨1, 229, 3, 4063198, 4839569, 0, 0, 0⟩, ⟨1, 230, 3, 4839570, 4879186, 0, 0, 0⟩, ⟨1, 211, 2, 4879187, 5963076, 67977288239, 67845085651, 0⟩, ⟨1, 210, 2, 5963077, 6000000, 0, 0, 0⟩]
private def mask_g3_1_31 (i : Nat) : Bool := (i == 1)
private def pSt_g3_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (176514, 18673811, 7675166, 2307228599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_31 : checkProfileCanon false 31 3 1 ivs_g3_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_31) (mask := mask_g3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_1.symm)
    (by intro i hi; unfold mask_g3_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_31_1.symm)
    (by decide +kernel)

private theorem hst_g3_1_32_2 : statsWU 268 90 42 = (471968, 73490053, 27437354, 13499782877) := groupStats_268_90_42
private def ivs_g3_1_32 : List AQInterval := [⟨2, 312, 4, 4194269, 4465728, 112571256564, 111944546409, 0⟩, ⟨2, 312, 4, 4465729, 4528684, 0, 0, 0⟩, ⟨2, 321, 4, 4528685, 4970374, 0, 0, 0⟩, ⟨2, 334, 4, 4970375, 5444335, 0, 0, 0⟩, ⟨2, 307, 3, 5444336, 6000000, 0, 0, 0⟩]
private def mask_g3_1_32 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (471968, 73490053, 27437354, 13499782877)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_32 : checkProfileCanon false 32 3 1 ivs_g3_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_32) (mask := mask_g3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_32_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_33_2 : statsWU 267 90 42 = (469861, 72925377, 27311536, 13348449709) := groupStats_267_90_42
private def ivs_g3_1_33 : List AQInterval := [⟨2, 317, 4, 4325340, 4704697, 83294447701, 82667851088, 0⟩, ⟨2, 317, 4, 4704698, 4775311, 0, 0, 0⟩, ⟨2, 328, 4, 4775312, 5227369, 0, 0, 0⟩, ⟨2, 306, 3, 5227370, 5865648, 132306065778, 131839365282, 0⟩, ⟨2, 306, 3, 5865649, 5963000, 2610126246, 2183521956, 0⟩, ⟨2, 307, 3, 5963001, 6000000, 8037319514, 7607369308, 0⟩]
private def mask_g3_1_33 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (469861, 72925377, 27311536, 13348449709)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_33 : checkProfileCanon false 33 3 1 ivs_g3_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_33) (mask := mask_g3_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_33_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_34_2 : statsWU 266 90 42 = (467754, 72362808, 27185718, 13198243786) := groupStats_266_90_42
private def ivs_g3_1_34 : List AQInterval := [⟨2, 321, 4, 4456411, 4813437, 99108812442, 98466256032, 0⟩, ⟨2, 321, 4, 4813438, 4947003, 0, 0, 0⟩, ⟨2, 333, 4, 4947004, 5391293, 0, 0, 0⟩, ⟨2, 308, 3, 5391294, 6000000, 99931672474, 99471646739, 0⟩]
private def mask_g3_1_34 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (467754, 72362808, 27185718, 13198243786)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_34 : checkProfileCanon false 34 3 1 ivs_g3_1_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_34) (mask := mask_g3_1_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_34_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_35_2 : statsWU 265 90 42 = (465647, 71802346, 27059900, 13049160894) := groupStats_265_90_42
private def ivs_g3_1_35 : List AQInterval := [⟨2, 323, 4, 4587482, 5015781, 0, 0, 0⟩, ⟨2, 325, 4, 5015782, 5092565, 0, 0, 0⟩, ⟨2, 302, 3, 5092566, 5470740, 195685252414, 195205383428, 0⟩, ⟨2, 302, 3, 5470741, 5599093, 110520492606, 110067145602, 0⟩, ⟨2, 302, 3, 5599094, 5614248, 67394112783, 66954126417, 0⟩, ⟨2, 307, 3, 5614249, 6000000, 0, 0, 0⟩]
private def mask_g3_1_35 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (465647, 71802346, 27059900, 13049160894)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_35 : checkProfileCanon false 35 3 1 ivs_g3_1_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_35) (mask := mask_g3_1_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_35_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_36_2 : statsWU 264 90 42 = (463540, 71243991, 26934082, 12901196819) := groupStats_264_90_42
private def ivs_g3_1_36 : List AQInterval := [⟨2, 328, 4, 4718553, 5190699, 0, 0, 0⟩, ⟨2, 329, 4, 5190700, 5226554, 0, 0, 0⟩, ⟨2, 305, 3, 5226555, 5774854, 126376472474, 125913165931, 0⟩, ⟨2, 306, 3, 5774855, 5916136, 2610126246, 2183521956, 0⟩, ⟨2, 308, 3, 5916137, 6000000, 13464512783, 13031217058, 0⟩]
private def mask_g3_1_36 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (463540, 71243991, 26934082, 12901196819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_36 : checkProfileCanon false 36 3 1 ivs_g3_1_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_36) (mask := mask_g3_1_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_36_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_37_2 : statsWU 263 90 42 = (461433, 70687743, 26808264, 12754347347) := groupStats_263_90_42
private def ivs_g3_1_37 : List AQInterval := [⟨2, 333, 4, 4849624, 5347892, 0, 0, 0⟩, ⟨2, 308, 3, 5347893, 5982093, 99406872474, 98946911847, 0⟩, ⟨2, 309, 3, 5982094, 6000000, 18872506054, 18435867986, 0⟩]
private def mask_g3_1_37 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (461433, 70687743, 26808264, 12754347347)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_37 : checkProfileCanon false 37 3 1 ivs_g3_1_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_37) (mask := mask_g3_1_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_37_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_38_2 : statsWU 262 90 42 = (459326, 70133602, 26682446, 12608608264) := groupStats_262_90_42
private def ivs_g3_1_38 : List AQInterval := [⟨2, 336, 4, 4980695, 5409596, 0, 0, 0⟩, ⟨2, 309, 3, 5409597, 6000000, 104382865778, 103919629504, 0⟩]
private def mask_g3_1_38 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (459326, 70133602, 26682446, 12608608264)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_38 : checkProfileCanon false 38 3 1 ivs_g3_1_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_38) (mask := mask_g3_1_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_38_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_39_2 : statsWU 261 90 42 = (457219, 69581568, 26556628, 12463975356) := groupStats_261_90_42
private def ivs_g3_1_39 : List AQInterval := [⟨2, 338, 4, 5111766, 5409706, 0, 0, 0⟩, ⟨2, 309, 3, 5409707, 6000000, 104021265778, 103558074365, 0⟩]
private def mask_g3_1_39 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (457219, 69581568, 26556628, 12463975356)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_39 : checkProfileCanon false 39 3 1 ivs_g3_1_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_39) (mask := mask_g3_1_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_39_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_40_2 : statsWU 260 90 42 = (455112, 69031641, 26430810, 12320444409) := groupStats_260_90_42
private def ivs_g3_1_40 : List AQInterval := [⟨2, 304, 3, 5242837, 5577002, 161467659091, 160994685995, 0⟩, ⟨2, 304, 3, 5577003, 5678483, 77675699328, 77229095766, 0⟩, ⟨2, 308, 3, 5678484, 6000000, 0, 0, 0⟩]
private def mask_g3_1_40 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (455112, 69031641, 26430810, 12320444409)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_40 : checkProfileCanon false 40 3 1 ivs_g3_1_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_40) (mask := mask_g3_1_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_40_2.symm)
    (by decide +kernel)

private theorem hst_g3_1_41_2 : statsWU 259 90 42 = (453005, 68483821, 26304992, 12178011209) := groupStats_259_90_42
private def ivs_g3_1_41 : List AQInterval := [⟨2, 308, 3, 5373908, 5861340, 139410052414, 138937165070, 0⟩, ⟨2, 308, 3, 5861341, 5989352, 13269312783, 12836041275, 0⟩, ⟨2, 309, 3, 5989353, 6000000, 18600506054, 18163901731, 0⟩]
private def mask_g3_1_41 (i : Nat) : Bool := (i == 2)
private def pSt_g3_1_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (453005, 68483821, 26304992, 12178011209)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_41 : checkProfileCanon false 41 3 1 ivs_g3_1_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_41) (mask := mask_g3_1_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_2.symm)
    (by intro i hi; unfold mask_g3_1_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_41_2.symm)
    (by decide +kernel)

theorem groupLo_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 41) (hok : d < 5 ∨ 12 ≤ d) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, hpr_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, hpr_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, hpr_g3_1_4⟩
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | 11 => omega
  | 12 => exact ⟨ivs_g3_1_12, hpr_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, hpr_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, hpr_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, hpr_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, hpr_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, hpr_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, hpr_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, hpr_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, hpr_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, hpr_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, hpr_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, hpr_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, hpr_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, hpr_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, hpr_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, hpr_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, hpr_g3_1_28⟩
  | 29 => exact ⟨ivs_g3_1_29, hpr_g3_1_29⟩
  | 30 => exact ⟨ivs_g3_1_30, hpr_g3_1_30⟩
  | 31 => exact ⟨ivs_g3_1_31, hpr_g3_1_31⟩
  | 32 => exact ⟨ivs_g3_1_32, hpr_g3_1_32⟩
  | 33 => exact ⟨ivs_g3_1_33, hpr_g3_1_33⟩
  | 34 => exact ⟨ivs_g3_1_34, hpr_g3_1_34⟩
  | 35 => exact ⟨ivs_g3_1_35, hpr_g3_1_35⟩
  | 36 => exact ⟨ivs_g3_1_36, hpr_g3_1_36⟩
  | 37 => exact ⟨ivs_g3_1_37, hpr_g3_1_37⟩
  | 38 => exact ⟨ivs_g3_1_38, hpr_g3_1_38⟩
  | 39 => exact ⟨ivs_g3_1_39, hpr_g3_1_39⟩
  | 40 => exact ⟨ivs_g3_1_40, hpr_g3_1_40⟩
  | 41 => exact ⟨ivs_g3_1_41, hpr_g3_1_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
