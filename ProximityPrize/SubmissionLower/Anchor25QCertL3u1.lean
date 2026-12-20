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
private def ivs_g3_1_2 : List AQInterval := [⟨3, 225, 11, 262139, 539939, 28291744659, 26922295948, 0⟩, ⟨3, 229, 10, 539940, 718835, 6102560005, 4829497588, 0⟩, ⟨4, 168, 7, 718836, 925206, 0, 0, 0⟩, ⟨4, 135, 1, 925207, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_3 : List AQInterval := [⟨5, 221, 10, 393210, 650424, 29197541617, 28058126113, 0⟩, ⟨5, 223, 9, 650425, 806392, 36363736711, 34492874669, 0⟩, ⟨4, 172, 7, 806393, 999984, 0, 0, 0⟩, ⟨6, 148, 2, 999985, 2225910, 202823385661, 202692258609, 0⟩, ⟨6, 164, 2, 2225911, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_4 : List AQInterval := [⟨3, 232, 10, 524281, 738623, 8375673615, 7088379871, 0⟩, ⟨5, 227, 9, 738624, 886834, 4647133333, 4203980740, 0⟩, ⟨6, 174, 7, 886835, 1046833, 9057658669, 8678572043, 0⟩, ⟨4, 175, 6, 1046834, 1289577, 7182571037, 6267742480, 0⟩, ⟨4, 136, 1, 1289578, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_12 : List AQInterval := [⟨7, 228, 7, 1572849, 1788570, 13780163356, 12920194158, 0⟩, ⟨8, 221, 6, 1788571, 2124021, 4700559625, 4022622263, 0⟩, ⟨9, 188, 4, 2124022, 2673155, 38420745658, 38025876997, 0⟩, ⟨9, 143, 1, 2673156, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_13 : List AQInterval := [⟨0, 315, 9, 1703920, 1878176, 0, 0, 0⟩, ⟨0, 309, 8, 1878177, 2047685, 57406488313, 55209801207, 0⟩, ⟨1, 212, 5, 2047686, 2255199, 21377271719, 20923797891, 0⟩, ⟨0, 313, 7, 2255200, 2511618, 6783544499, 4950195195, 0⟩, ⟨1, 211, 4, 2511619, 2866420, 35614178000, 35137299336, 0⟩, ⟨1, 163, 1, 2866421, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_14 : List AQInterval := [⟨0, 307, 8, 1834991, 1992854, 58976255715, 56823576218, 0⟩, ⟨0, 315, 8, 1992855, 2186689, 0, 0, 0⟩, ⟨1, 217, 5, 2186690, 2431780, 9011309219, 8557599740, 0⟩, ⟨1, 208, 4, 2431781, 2711780, 42669059096, 42149385802, 0⟩, ⟨1, 217, 4, 2711781, 3137878, 19913210222, 19415993789, 0⟩, ⟨1, 192, 2, 3137879, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_15 : List AQInterval := [⟨0, 316, 8, 1966062, 2196491, 0, 0, 0⟩, ⟨1, 217, 5, 2196492, 2427457, 3169702892, 2717052473, 0⟩, ⟨0, 321, 7, 2427458, 2690112, 0, 0, 0⟩, ⟨1, 216, 4, 2690113, 3094066, 17795545935, 17317526596, 0⟩, ⟨1, 170, 1, 3094067, 6000000, 279256296328, 279135125221, 0⟩]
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
private def ivs_g3_1_16 : List AQInterval := [⟨0, 323, 8, 2097133, 2299202, 0, 0, 0⟩, ⟨0, 315, 7, 2299203, 2536452, 12303598224, 10450172752, 0⟩, ⟨1, 211, 4, 2536453, 2840388, 35894898361, 35400237591, 0⟩, ⟨1, 220, 4, 2840389, 3271779, 2357285665, 1994442565, 0⟩, ⟨1, 169, 1, 3271780, 6000000, 250537538881, 250428218235, 0⟩]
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
private def ivs_g3_1_17 : List AQInterval := [⟨1, 220, 5, 2228204, 2485312, 8036994101, 7578895911, 0⟩, ⟨0, 324, 7, 2485313, 2740682, 0, 0, 0⟩, ⟨1, 217, 4, 2740683, 3132477, 11249138461, 10722976090, 0⟩, ⟨1, 207, 3, 3132478, 3627748, 82398794807, 81788173622, 0⟩, ⟨1, 196, 2, 3627749, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_18 : List AQInterval := [⟨0, 321, 7, 2359275, 2650711, 30098908417, 28191136627, 0⟩, ⟨1, 214, 4, 2650712, 2983282, 19668322331, 19308251965, 0⟩, ⟨1, 224, 4, 2983283, 3411816, 1955312107, 1590205088, 0⟩, ⟨1, 213, 3, 3411817, 4074110, 37905720918, 37631712308, 0⟩, ⟨1, 198, 2, 4074111, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_19 : List AQInterval := [⟨0, 328, 7, 2490346, 2787381, 15772997456, 13604289334, 0⟩, ⟨1, 218, 4, 2787382, 3168568, 4521977963, 4162463012, 0⟩, ⟨10, 186, 3, 3168569, 3600156, 0, 0, 0⟩, ⟨1, 193, 2, 3600157, 4458351, 151079407431, 150822633688, 0⟩, ⟨1, 199, 2, 4458352, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_20 : List AQInterval := [⟨1, 214, 4, 2621417, 2925530, 39760298703, 39077158464, 0⟩, ⟨1, 223, 4, 2925531, 3324819, 17392174005, 17024336411, 0⟩, ⟨1, 210, 3, 3324820, 3859032, 45785868412, 45399262326, 0⟩, ⟨1, 198, 2, 3859033, 5063778, 115614559985, 115419825777, 0⟩, ⟨1, 200, 2, 5063779, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_21 : List AQInterval := [⟨1, 219, 4, 2752488, 3143530, 26488435943, 25938102551, 0⟩, ⟨1, 228, 4, 3143531, 3528560, 0, 0, 0⟩, ⟨1, 215, 3, 3528561, 4175930, 28430034374, 28090329998, 0⟩, ⟨1, 201, 2, 4175931, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_22 : List AQInterval := [⟨1, 224, 4, 2883559, 3335946, 17495210773, 17127692370, 0⟩, ⟨1, 210, 3, 3335947, 3836332, 48340596930, 47948834258, 0⟩, ⟨1, 222, 3, 3836333, 4566203, 11715364292, 11440694415, 0⟩, ⟨1, 203, 2, 4566204, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_23 : List AQInterval := [⟨1, 228, 4, 3014630, 3481705, 6275795796, 5962249802, 0⟩, ⟨1, 214, 3, 3481706, 4071088, 42952891933, 42623973961, 0⟩, ⟨1, 198, 2, 4071089, 4840950, 116967496655, 116691373146, 0⟩, ⟨1, 204, 2, 4840951, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_24 : List AQInterval := [⟨1, 231, 4, 3145701, 3567341, 0, 0, 0⟩, ⟨1, 216, 3, 3567342, 4176481, 38987624228, 38555376748, 0⟩, ⟨1, 199, 2, 4176482, 4952775, 103948752359, 103519733899, 0⟩, ⟨1, 205, 2, 4952776, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_25 : List AQInterval := [⟨1, 208, 3, 3276772, 3618334, 71067385120, 70446892446, 0⟩, ⟨1, 217, 3, 3618335, 4250166, 29361855549, 28872488210, 0⟩, ⟨1, 200, 2, 4250167, 4997966, 103975138489, 103658563464, 0⟩, ⟨1, 206, 2, 4997967, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_26 : List AQInterval := [⟨1, 212, 3, 3407843, 3896911, 54175451494, 53727490420, 0⟩, ⟨1, 223, 3, 3896912, 4603245, 5911416158, 5636792139, 0⟩, ⟨1, 207, 2, 4603246, 5744561, 68991549602, 68778633488, 0⟩, ⟨1, 207, 2, 5744562, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_27 : List AQInterval := [⟨1, 216, 3, 3538914, 4142636, 41708613797, 41295702850, 0⟩, ⟨1, 228, 3, 4142637, 4838907, 0, 0, 0⟩, ⟨1, 208, 2, 4838908, 6000000, 17502963414, 17324237472, 0⟩]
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
private def ivs_g3_1_28 : List AQInterval := [⟨1, 220, 3, 3669985, 4352501, 34790808497, 34173099907, 0⟩, ⟨1, 232, 3, 4352502, 4995713, 0, 0, 0⟩, ⟨1, 208, 2, 4995714, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_29 : List AQInterval := [⟨1, 223, 3, 3801056, 4544675, 17487289918, 17211126708, 0⟩, ⟨1, 205, 2, 4544676, 5459887, 82699140665, 82376198037, 0⟩, ⟨1, 208, 2, 5459888, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_30 : List AQInterval := [⟨1, 226, 3, 3932127, 4714520, 4333577597, 3976223244, 0⟩, ⟨1, 207, 2, 4714521, 5766874, 51157822156, 50913548703, 0⟩, ⟨1, 208, 2, 5766875, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_31 : List AQInterval := [⟨1, 230, 3, 4063198, 4855381, 6966007500, 6693228047, 0⟩, ⟨1, 210, 2, 4855382, 5990085, 50352295602, 50077408681, 0⟩, ⟨1, 208, 2, 5990086, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_32 : List AQInterval := [⟨2, 312, 4, 4194269, 4495024, 89923810758, 88008393278, 0⟩, ⟨2, 321, 4, 4495025, 4974509, 1296098986, 355419440, 0⟩, ⟨2, 334, 4, 4974510, 5449089, 0, 0, 0⟩, ⟨2, 307, 3, 5449090, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_33 : List AQInterval := [⟨2, 317, 4, 4325340, 4717820, 75875410290, 74592428674, 0⟩, ⟨2, 328, 4, 4717821, 5215066, 14222398655, 13259177754, 0⟩, ⟨2, 306, 3, 5215067, 5884569, 121364929653, 120344779478, 0⟩, ⟨2, 307, 3, 5884570, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_34 : List AQInterval := [⟨2, 321, 4, 4456411, 4911763, 39967177855, 39028223007, 0⟩, ⟨2, 333, 4, 4911764, 5396032, 0, 0, 0⟩, ⟨2, 307, 3, 5396033, 6000000, 28474944878, 27741354034, 0⟩]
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
private def ivs_g3_1_35 : List AQInterval := [⟨2, 325, 4, 4587482, 5084610, 14764454177, 13833888670, 0⟩, ⟨2, 302, 3, 5084611, 5492179, 188438907120, 186363262737, 0⟩, ⟨2, 307, 3, 5492180, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_36 : List AQInterval := [⟨2, 329, 4, 4718553, 5226154, 4679158498, 3717953935, 0⟩, ⟨2, 306, 3, 5226155, 5797289, 152213686354, 150482887237, 0⟩, ⟨2, 307, 3, 5797290, 6000000, 4492252566, 4031863814, 0⟩]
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
private def ivs_g3_1_37 : List AQInterval := [⟨2, 333, 4, 4849624, 5353817, 0, 0, 0⟩, ⟨2, 309, 3, 5353818, 6000000, 125655246617, 124376609811, 0⟩]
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
private def ivs_g3_1_38 : List AQInterval := [⟨2, 336, 4, 4980695, 5417469, 0, 0, 0⟩, ⟨2, 308, 3, 5417470, 6000000, 54616037205, 53871192008, 0⟩]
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
private def ivs_g3_1_39 : List AQInterval := [⟨2, 338, 4, 5111766, 5423173, 0, 0, 0⟩, ⟨2, 308, 3, 5423174, 6000000, 59372958611, 58452240347, 0⟩]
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
private def ivs_g3_1_40 : List AQInterval := [⟨2, 304, 3, 5242837, 5602704, 151533256444, 149971631787, 0⟩, ⟨2, 308, 3, 5602705, 6000000, 0, 0, 0⟩]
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
private def ivs_g3_1_41 : List AQInterval := [⟨2, 308, 3, 5373908, 5888979, 126525943487, 125190545725, 0⟩, ⟨2, 309, 3, 5888980, 6000000, 0, 0, 0⟩]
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
