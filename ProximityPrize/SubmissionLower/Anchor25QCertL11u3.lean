import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup5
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

private abbrev pB_g11_3_0 := baseRank_89_44
private abbrev pT_g11_3_0 := tailRank_89_44
private theorem hpT_g11_3_0 : buildWUTables 89 44 = (pB_g11_3_0, pT_g11_3_0) := rank_eq_89_44
private abbrev pB_g11_3_2 := baseRank_82_40
private abbrev pT_g11_3_2 := tailRank_82_40
private theorem hpT_g11_3_2 : buildWUTables 82 40 = (pB_g11_3_2, pT_g11_3_2) := rank_eq_82_40
private abbrev pB_g11_3_11 := baseRank_77_40
private abbrev pT_g11_3_11 := tailRank_77_40
private theorem hpT_g11_3_11 : buildWUTables 77 40 = (pB_g11_3_11, pT_g11_3_11) := rank_eq_77_40
private abbrev pB_g11_3_12 := baseRank_66_35
private abbrev pT_g11_3_12 := tailRank_66_35
private theorem hpT_g11_3_12 : buildWUTables 66 35 = (pB_g11_3_12, pT_g11_3_12) := rank_eq_66_35
private abbrev pB_g11_3_14 := baseRank_68_33
private abbrev pT_g11_3_14 := tailRank_68_33
private theorem hpT_g11_3_14 : buildWUTables 68 33 = (pB_g11_3_14, pT_g11_3_14) := rank_eq_68_33
private abbrev pB_g11_3_16 := baseRank_73_35
private abbrev pT_g11_3_16 := tailRank_73_35
private theorem hpT_g11_3_16 : buildWUTables 73 35 = (pB_g11_3_16, pT_g11_3_16) := rank_eq_73_35
private abbrev pB_g11_3_20 := baseRank_63_31
private abbrev pT_g11_3_20 := tailRank_63_31
private theorem hpT_g11_3_20 : buildWUTables 63 31 = (pB_g11_3_20, pT_g11_3_20) := rank_eq_63_31
private abbrev pB_g11_3_22 := baseRank_63_33
private abbrev pT_g11_3_22 := tailRank_63_33
private theorem hpT_g11_3_22 : buildWUTables 63 33 = (pB_g11_3_22, pT_g11_3_22) := rank_eq_63_33
private def pTbl_g11_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_3_0, pT_g11_3_0)
  | 2 => (pB_g11_3_2, pT_g11_3_2)
  | 11 => (pB_g11_3_11, pT_g11_3_11)
  | 12 => (pB_g11_3_12, pT_g11_3_12)
  | 14 => (pB_g11_3_14, pT_g11_3_14)
  | 16 => (pB_g11_3_16, pT_g11_3_16)
  | 20 => (pB_g11_3_20, pT_g11_3_20)
  | 22 => (pB_g11_3_22, pT_g11_3_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_3_8_2 : statsWU 292 82 40 = (444276, 73712793, 23689554, 14646409869) := groupStats_292_82_40
private theorem hst_g11_3_8_11 : statsWU 276 77 40 = (372060, 58303700, 18631600, 10948332200) := groupStats_276_77_40
private def ivs_g11_3_8 : List AQInterval := [⟨11, 240, 3, 1027757, 2096713, 36678945496, 36253026428, 0⟩, ⟨11, 239, 3, 2096714, 2247370, 0, 0, 0⟩, ⟨2, 263, 3, 2247371, 2988656, 0, 0, 0⟩, ⟨11, 244, 2, 2988657, 4175101, 85411338366, 85131715386, 0⟩, ⟨11, 244, 2, 4175102, 4776838, 0, 0, 0⟩, ⟨11, 258, 2, 4776839, 6000000, 0, 0, 0⟩]
private def mask_g11_3_8 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (444276, 73712793, 23689554, 14646409869)
  | 11 => (372060, 58303700, 18631600, 10948332200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_8 : checkProfileCanon false 8 11 3 ivs_g11_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_8) (mask := mask_g11_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_8_2.symm | inr hi => subst hi; exact hst_g11_3_8_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_9_2 : statsWU 291 82 40 = (442513, 73197997, 23593491, 14496089437) := groupStats_291_82_40
private theorem hst_g11_3_9_11 : statsWU 275 77 40 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_40
private def ivs_g11_3_9 : List AQInterval := [⟨11, 243, 3, 1158828, 2252716, 24198945496, 23775503708, 0⟩, ⟨11, 242, 3, 2252717, 2357020, 0, 0, 0⟩, ⟨2, 266, 3, 2357021, 3075335, 7464392936, 6984262327, 0⟩, ⟨11, 245, 2, 3075336, 4183992, 86787334374, 86505853434, 0⟩, ⟨11, 244, 2, 4183993, 4646990, 0, 0, 0⟩, ⟨11, 260, 2, 4646991, 6000000, 0, 0, 0⟩]
private def mask_g11_3_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442513, 73197997, 23593491, 14496089437)
  | 11 => (370500, 57873140, 18551780, 10829497640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_9 : checkProfileCanon false 9 11 3 ivs_g11_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_9) (mask := mask_g11_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_9_2.symm | inr hi => subst hi; exact hst_g11_3_9_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_10_0 : statsWU 295 89 44 = (520605, 88015710, 30088485, 17713927020) := groupStats_295_89_44
private theorem hst_g11_3_10_11 : statsWU 274 77 40 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_40
private def ivs_g11_3_10 : List AQInterval := [⟨11, 242, 3, 1289899, 2344618, 0, 0, 0⟩, ⟨11, 244, 3, 2344619, 2415109, 0, 0, 0⟩, ⟨0, 267, 3, 2415110, 3085126, 0, 0, 0⟩, ⟨0, 268, 3, 3085127, 3139144, 0, 0, 0⟩, ⟨11, 244, 2, 3139145, 4131299, 73347346374, 73073297274, 0⟩, ⟨11, 244, 2, 4131300, 4513482, 0, 0, 0⟩, ⟨11, 261, 2, 4513483, 6000000, 0, 0, 0⟩]
private def mask_g11_3_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520605, 88015710, 30088485, 17713927020)
  | 11 => (368940, 57444140, 18471960, 10711522640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_10 : checkProfileCanon false 10 11 3 ivs_g11_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_10) (mask := mask_g11_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_10_0.symm | inr hi => subst hi; exact hst_g11_3_10_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_11_0 : statsWU 294 89 44 = (518535, 87405060, 29966010, 17533785270) := groupStats_294_89_44
private theorem hst_g11_3_11_11 : statsWU 273 77 40 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_40
private def ivs_g11_3_11 : List AQInterval := [⟨11, 247, 3, 1420970, 2485127, 0, 0, 0⟩, ⟨0, 269, 3, 2485128, 3161389, 17669055892, 17133252782, 0⟩, ⟨0, 270, 3, 3161390, 3231387, 0, 0, 0⟩, ⟨11, 246, 2, 3231388, 4228437, 76051338366, 75773573346, 0⟩, ⟨11, 245, 2, 4228438, 4500491, 0, 0, 0⟩, ⟨11, 262, 2, 4500492, 6000000, 0, 0, 0⟩]
private def mask_g11_3_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518535, 87405060, 29966010, 17533785270)
  | 11 => (367380, 57016700, 18392140, 10594404080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_11 : checkProfileCanon false 11 11 3 ivs_g11_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_11) (mask := mask_g11_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_11_0.symm | inr hi => subst hi; exact hst_g11_3_11_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_12_0 : statsWU 293 89 44 = (516465, 86796480, 29843535, 17354862750) := groupStats_293_89_44
private theorem hst_g11_3_12_2 : statsWU 288 82 40 = (437224, 71664187, 23305302, 14051281011) := groupStats_288_82_40
private theorem hst_g11_3_12_11 : statsWU 272 77 40 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_40
private def ivs_g11_3_12 : List AQInterval := [⟨2, 258, 3, 1552041, 2551189, 75838786414, 75347583872, 0⟩, ⟨2, 259, 3, 2551190, 2772761, 0, 0, 0⟩, ⟨0, 274, 3, 2772762, 3410364, 0, 0, 0⟩, ⟨11, 246, 2, 3410365, 4258095, 63987346374, 63715155234, 0⟩, ⟨11, 246, 2, 4258096, 4500780, 0, 0, 0⟩, ⟨11, 219, 1, 4500781, 6000000, 0, 0, 0⟩]
private def mask_g11_3_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516465, 86796480, 29843535, 17354862750)
  | 2 => (437224, 71664187, 23305302, 14051281011)
  | 11 => (365820, 56590820, 18312320, 10478138840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_12 : checkProfileCanon false 12 11 3 ivs_g11_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_12) (mask := mask_g11_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_12_2.symm | inr hi => subst hi; exact hst_g11_3_12_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_13_0 : statsWU 292 89 44 = (514395, 86189970, 29721060, 17177155320) := groupStats_292_89_44
private theorem hst_g11_3_13_2 : statsWU 287 82 40 = (435461, 71156443, 23209239, 13905050739) := groupStats_287_82_40
private theorem hst_g11_3_13_11 : statsWU 271 77 40 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_40
private def ivs_g11_3_13 : List AQInterval := [⟨2, 261, 3, 1683112, 2719026, 53272386414, 52783983516, 0⟩, ⟨2, 261, 3, 2719027, 2853520, 0, 0, 0⟩, ⟨0, 276, 3, 2853521, 3485892, 0, 0, 0⟩, ⟨11, 248, 2, 3485893, 4440517, 54627346374, 54357013194, 0⟩, ⟨11, 248, 2, 4440518, 4637426, 0, 0, 0⟩, ⟨11, 220, 1, 4637427, 6000000, 0, 0, 0⟩]
private def mask_g11_3_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514395, 86189970, 29721060, 17177155320)
  | 2 => (435461, 71156443, 23209239, 13905050739)
  | 11 => (364260, 56166500, 18232500, 10362723800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_13 : checkProfileCanon false 13 11 3 ivs_g11_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_13) (mask := mask_g11_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_13_2.symm | inr hi => subst hi; exact hst_g11_3_13_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_14_0 : statsWU 291 89 44 = (512325, 85585530, 29598585, 17000658840) := groupStats_291_89_44
private theorem hst_g11_3_14_2 : statsWU 286 82 40 = (433698, 70650462, 23113176, 13759834192) := groupStats_286_82_40
private theorem hst_g11_3_14_11 : statsWU 270 77 40 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_40
private def ivs_g11_3_14 : List AQInterval := [⟨2, 265, 3, 1814183, 2779723, 58645160546, 58145821489, 0⟩, ⟨2, 264, 3, 2779724, 2962836, 0, 0, 0⟩, ⟨0, 278, 3, 2962837, 3551008, 0, 0, 0⟩, ⟨11, 249, 2, 3551009, 4482059, 55971342366, 55699151226, 0⟩, ⟨11, 249, 2, 4482060, 4677081, 0, 0, 0⟩, ⟨11, 222, 1, 4677082, 6000000, 0, 0, 0⟩]
private def mask_g11_3_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512325, 85585530, 29598585, 17000658840)
  | 2 => (433698, 70650462, 23113176, 13759834192)
  | 11 => (362700, 55743740, 18152680, 10248155840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_14 : checkProfileCanon false 14 11 3 ivs_g11_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_14) (mask := mask_g11_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_14_2.symm | inr hi => subst hi; exact hst_g11_3_14_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_15_0 : statsWU 290 89 44 = (510255, 84983160, 29476110, 16825369170) := groupStats_290_89_44
private theorem hst_g11_3_15_2 : statsWU 285 82 40 = (431935, 70146244, 23017113, 13615627844) := groupStats_285_82_40
private theorem hst_g11_3_15_11 : statsWU 269 77 40 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_40
private def ivs_g11_3_15 : List AQInterval := [⟨2, 264, 3, 1945254, 2950657, 0, 0, 0⟩, ⟨2, 266, 3, 2950658, 3020575, 0, 0, 0⟩, ⟨0, 279, 3, 3020576, 3572988, 0, 0, 0⟩, ⟨11, 249, 2, 3572989, 4460163, 55971342366, 55699151226, 0⟩, ⟨11, 250, 2, 4460164, 4740427, 0, 0, 0⟩, ⟨11, 224, 1, 4740428, 6000000, 0, 0, 0⟩]
private def mask_g11_3_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510255, 84983160, 29476110, 16825369170)
  | 2 => (431935, 70146244, 23017113, 13615627844)
  | 11 => (361140, 55322540, 18072860, 10134431840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_15 : checkProfileCanon false 15 11 3 ivs_g11_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_15) (mask := mask_g11_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_15_2.symm | inr hi => subst hi; exact hst_g11_3_15_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_16_0 : statsWU 289 89 44 = (508185, 84382860, 29353635, 16651282170) := groupStats_289_89_44
private theorem hst_g11_3_16_2 : statsWU 284 82 40 = (430172, 69643789, 22921050, 13472428169) := groupStats_284_82_40
private theorem hst_g11_3_16_11 : statsWU 268 77 40 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_40
private def ivs_g11_3_16 : List AQInterval := [⟨2, 268, 3, 2076325, 3065610, 0, 0, 0⟩, ⟨0, 280, 3, 3065611, 3591375, 0, 0, 0⟩, ⟨11, 249, 2, 3591376, 4443514, 55971342366, 55699151226, 0⟩, ⟨11, 250, 2, 4443515, 4722133, 0, 0, 0⟩, ⟨11, 227, 1, 4722134, 6000000, 213125682243, 212957227203, 0⟩]
private def mask_g11_3_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508185, 84382860, 29353635, 16651282170)
  | 2 => (430172, 69643789, 22921050, 13472428169)
  | 11 => (359580, 54902900, 17993040, 10021548680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_16 : checkProfileCanon false 16 11 3 ivs_g11_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_16) (mask := mask_g11_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_16_2.symm | inr hi => subst hi; exact hst_g11_3_16_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_17_0 : statsWU 288 89 44 = (506115, 83784630, 29231160, 16478393700) := groupStats_288_89_44
private theorem hst_g11_3_17_2 : statsWU 283 82 40 = (428409, 69143097, 22824987, 13330231641) := groupStats_283_82_40
private theorem hst_g11_3_17_11 : statsWU 267 77 40 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_40
private def ivs_g11_3_17 : List AQInterval := [⟨2, 271, 3, 2207396, 3094456, 0, 0, 0⟩, ⟨0, 280, 3, 3094457, 3576295, 0, 0, 0⟩, ⟨11, 249, 2, 3576296, 4426665, 55971342366, 55699151226, 0⟩, ⟨11, 250, 2, 4426666, 4703454, 0, 0, 0⟩, ⟨0, 278, 2, 4703455, 6000000, 0, 0, 0⟩]
private def mask_g11_3_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506115, 83784630, 29231160, 16478393700)
  | 2 => (428409, 69143097, 22824987, 13330231641)
  | 11 => (358020, 54484820, 17913220, 9909503240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_17 : checkProfileCanon false 17 11 3 ivs_g11_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_17) (mask := mask_g11_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_17_2.symm | inr hi => subst hi; exact hst_g11_3_17_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_18_0 : statsWU 287 89 44 = (504045, 83188470, 29108685, 16306699620) := groupStats_287_89_44
private theorem hst_g11_3_18_11 : statsWU 266 77 40 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_40
private def ivs_g11_3_18 : List AQInterval := [⟨0, 274, 3, 2338467, 3185680, 58651395820, 58086659747, 0⟩, ⟨0, 274, 3, 3185681, 3336493, 0, 0, 0⟩, ⟨0, 283, 3, 3336494, 3627002, 0, 0, 0⟩, ⟨11, 249, 2, 3627003, 4409381, 55971342366, 55699151226, 0⟩, ⟨11, 250, 2, 4409382, 4683810, 0, 0, 0⟩, ⟨11, 266, 2, 4683811, 5879275, 0, 0, 0⟩, ⟨11, 269, 2, 5879276, 6000000, 0, 0, 0⟩]
private def mask_g11_3_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504045, 83188470, 29108685, 16306699620)
  | 11 => (356460, 54068300, 17833400, 9798292400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_18 : checkProfileCanon false 18 11 3 ivs_g11_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_18) (mask := mask_g11_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_18_0.symm | inr hi => subst hi; exact hst_g11_3_18_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_19_0 : statsWU 286 89 44 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_44
private theorem hst_g11_3_19_11 : statsWU 265 77 40 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_40
private def ivs_g11_3_19 : List AQInterval := [⟨0, 277, 3, 2469538, 3351966, 32155395820, 31593946907, 0⟩, ⟨0, 277, 3, 3351967, 3445578, 0, 0, 0⟩, ⟨0, 283, 3, 3445579, 3599462, 0, 0, 0⟩, ⟨11, 248, 2, 3599463, 4315263, 54627346374, 54357013194, 0⟩, ⟨11, 249, 2, 4315264, 4556286, 8095374588, 7845478968, 0⟩, ⟨11, 262, 2, 4556287, 5632978, 0, 0, 0⟩, ⟨11, 269, 2, 5632979, 6000000, 0, 0, 0⟩]
private def mask_g11_3_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501975, 82594380, 28986210, 16136195790)
  | 11 => (354900, 53653340, 17753580, 9687913040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_19 : checkProfileCanon false 19 11 3 ivs_g11_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_19) (mask := mask_g11_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_19_0.symm | inr hi => subst hi; exact hst_g11_3_19_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_20_0 : statsWU 285 89 44 = (499905, 82002360, 28863735, 15966878070) := groupStats_285_89_44
private theorem hst_g11_3_20_11 : statsWU 264 77 40 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_40
private def ivs_g11_3_20 : List AQInterval := [⟨0, 279, 3, 2600609, 3485700, 3694603245, 3139632975, 0⟩, ⟨0, 282, 3, 3485701, 3560472, 0, 0, 0⟩, ⟨11, 247, 2, 3560473, 4031578, 77419334374, 77139712982, 0⟩, ⟨11, 246, 2, 4031579, 4156781, 40017362469, 39756319089, 0⟩, ⟨11, 258, 2, 4156782, 5171816, 32021330391, 31749139251, 0⟩, ⟨11, 256, 2, 5171817, 5194545, 0, 0, 0⟩, ⟨11, 269, 2, 5194546, 6000000, 0, 0, 0⟩]
private def mask_g11_3_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499905, 82002360, 28863735, 15966878070)
  | 11 => (353340, 53239940, 17673760, 9578362040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_20 : checkProfileCanon false 20 11 3 ivs_g11_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_20) (mask := mask_g11_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_20_0.symm | inr hi => subst hi; exact hst_g11_3_20_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_21_0 : statsWU 284 89 44 = (497835, 81412410, 28741260, 15798742320) := groupStats_284_89_44
private theorem hst_g11_3_21_11 : statsWU 263 77 40 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_40
private theorem hst_g11_3_21_14 : statsWU 253 68 33 = (269280, 38516730, 11908840, 6622782990) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 68 33 = (41616, 1976658, 1629178, 101765094)) (by decide +kernel : tailPlate 68 33 = (1224, 55267)) (by decide +kernel)
private def ivs_g11_3_21 : List AQInterval := [⟨0, 282, 3, 2731680, 3526843, 0, 0, 0⟩, ⟨14, 242, 2, 3526844, 4539935, 25039479057, 24829558161, 0⟩, ⟨11, 263, 2, 4539936, 5668803, 0, 0, 0⟩, ⟨11, 270, 2, 5668804, 6000000, 0, 0, 0⟩]
private def mask_g11_3_21 (i : Nat) : Bool := (i == 0) || ((i == 11) || (((i == 14))))
private def pSt_g11_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497835, 81412410, 28741260, 15798742320)
  | 11 => (351780, 52828100, 17593940, 9469636280)
  | 14 => (269280, 38516730, 11908840, 6622782990)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_21 : checkProfileCanon false 21 11 3 ivs_g11_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_21) (mask := mask_g11_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_21_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_21_11.symm | inr hi => subst hi; exact hst_g11_3_21_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_22_11 : statsWU 262 77 40 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_40
private theorem hst_g11_3_22_14 : statsWU 252 68 33 = (268056, 38207058, 11853573, 6544435974) := groupStats_252_68_33
private theorem hst_g11_3_22_22 : statsWU 237 63 33 = (218064, 29182208, 8936576, 4699299088) := groupStats_237_63_33
private def ivs_g11_3_22 : List AQInterval := [⟨22, 229, 2, 2862751, 3907583, 20847545581, 20664554783, 0⟩, ⟨22, 228, 2, 3907584, 4038719, 0, 0, 0⟩, ⟨14, 249, 2, 4038720, 5071848, 0, 0, 0⟩, ⟨11, 270, 2, 5071849, 6000000, 365314563, 93123423, 0⟩]
private def mask_g11_3_22 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 22)))
private def pSt_g11_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (350220, 52417820, 17514120, 9361732640)
  | 14 => (268056, 38207058, 11853573, 6544435974)
  | 22 => (218064, 29182208, 8936576, 4699299088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_22 : checkProfileCanon false 22 11 3 ivs_g11_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_22) (mask := mask_g11_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => subst hi; exact hpT_g11_3_22.symm)
    (by intro i hi; unfold mask_g11_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_22_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_22_14.symm | inr hi => subst hi; exact hst_g11_3_22_22.symm)
    (by decide +kernel)

private theorem hst_g11_3_23_11 : statsWU 261 77 40 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_40
private theorem hst_g11_3_23_14 : statsWU 251 68 33 = (266832, 37898610, 11798306, 6466707078) := groupStats_251_68_33
private theorem hst_g11_3_23_22 : statsWU 236 63 33 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_33
private def ivs_g11_3_23 : List AQInterval := [⟨22, 230, 2, 2993822, 4026114, 9721148434, 9540670646, 0⟩, ⟨22, 230, 2, 4026115, 4110866, 0, 0, 0⟩, ⟨14, 250, 2, 4110867, 5102716, 0, 0, 0⟩, ⟨11, 270, 2, 5102717, 6000000, 363314563, 91123820, 0⟩]
private def mask_g11_3_23 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 22)))
private def pSt_g11_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348660, 52009100, 17434300, 9254648000)
  | 14 => (266832, 37898610, 11798306, 6466707078)
  | 22 => (217008, 28931936, 8892400, 4639984624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_23 : checkProfileCanon false 23 11 3 ivs_g11_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_23) (mask := mask_g11_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_3_14.symm | inr hi => subst hi; exact hpT_g11_3_22.symm)
    (by intro i hi; unfold mask_g11_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_23_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_3_23_14.symm | inr hi => subst hi; exact hst_g11_3_23_22.symm)
    (by decide +kernel)

private theorem hst_g11_3_24_11 : statsWU 260 77 40 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_40
private theorem hst_g11_3_24_20 : statsWU 231 63 31 = (211728, 27696416, 8671520, 4350862384) := groupStats_231_63_31
private def ivs_g11_3_24 : List AQInterval := [⟨20, 227, 2, 3124893, 4133383, 0, 0, 0⟩, ⟨20, 228, 2, 4133384, 4182810, 0, 0, 0⟩, ⟨11, 257, 2, 4182811, 5131740, 18531342366, 18266583066, 0⟩, ⟨11, 257, 2, 5131741, 5213391, 0, 0, 0⟩, ⟨11, 270, 2, 5213392, 6000000, 0, 0, 0⟩]
private def mask_g11_3_24 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g11_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (347100, 51601940, 17354480, 9148379240)
  | 20 => (211728, 27696416, 8671520, 4350862384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_24 : checkProfileCanon false 24 11 3 ivs_g11_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_24) (mask := mask_g11_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => subst hi; exact hpT_g11_3_20.symm)
    (by intro i hi; unfold mask_g11_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_24_11.symm | inr hi => subst hi; exact hst_g11_3_24_20.symm)
    (by decide +kernel)

private theorem hst_g11_3_25_11 : statsWU 259 77 40 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_40
private theorem hst_g11_3_25_12 : statsWU 244 66 35 = (245072, 33831207, 10520994, 5611656055) := groupStats_244_66_35
private def ivs_g11_3_25 : List AQInterval := [⟨12, 239, 2, 3255964, 4215935, 25301894653, 25098132815, 0⟩, ⟨12, 239, 2, 4215936, 4401517, 0, 0, 0⟩, ⟨11, 258, 2, 4401518, 5274534, 0, 0, 0⟩, ⟨11, 271, 2, 5274535, 6000000, 0, 0, 0⟩]
private def mask_g11_3_25 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345540, 51196340, 17274660, 9042923240)
  | 12 => (245072, 33831207, 10520994, 5611656055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_25 : checkProfileCanon false 25 11 3 ivs_g11_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_25) (mask := mask_g11_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => subst hi; exact hpT_g11_3_12.symm)
    (by intro i hi; unfold mask_g11_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_25_11.symm | inr hi => subst hi; exact hst_g11_3_25_12.symm)
    (by decide +kernel)

private theorem hst_g11_3_26_11 : statsWU 258 77 40 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_40
private theorem hst_g11_3_26_12 : statsWU 243 66 35 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_35
private def ivs_g11_3_26 : List AQInterval := [⟨12, 241, 2, 3387035, 4366907, 14204294653, 14001909611, 0⟩, ⟨12, 241, 2, 4366908, 4481155, 0, 0, 0⟩, ⟨11, 260, 2, 4481156, 5405188, 0, 0, 0⟩, ⟨11, 271, 2, 5405189, 6000000, 0, 0, 0⟩]
private def mask_g11_3_26 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (343980, 50792300, 17194840, 8938276880)
  | 12 => (243916, 33549143, 10470317, 5542832439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_26 : checkProfileCanon false 26 11 3 ivs_g11_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_26) (mask := mask_g11_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => subst hi; exact hpT_g11_3_12.symm)
    (by intro i hi; unfold mask_g11_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_26_11.symm | inr hi => subst hi; exact hst_g11_3_26_12.symm)
    (by decide +kernel)

private theorem hst_g11_3_27_11 : statsWU 257 77 40 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_40
private theorem hst_g11_3_27_12 : statsWU 242 66 35 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_35
private def ivs_g11_3_27 : List AQInterval := [⟨12, 241, 2, 3518106, 4445333, 0, 0, 0⟩, ⟨11, 260, 2, 4445334, 5390003, 0, 0, 0⟩, ⟨11, 272, 2, 5390004, 6000000, 0, 0, 0⟩]
private def mask_g11_3_27 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (342420, 50389820, 17115020, 8834437040)
  | 12 => (242760, 33268235, 10419640, 5474571795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_27 : checkProfileCanon false 27 11 3 ivs_g11_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_27) (mask := mask_g11_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => subst hi; exact hpT_g11_3_12.symm)
    (by intro i hi; unfold mask_g11_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_27_11.symm | inr hi => subst hi; exact hst_g11_3_27_12.symm)
    (by decide +kernel)

private theorem hst_g11_3_28_11 : statsWU 256 77 40 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_40
private theorem hst_g11_3_28_14 : statsWU 246 68 33 = (260712, 36374730, 11521971, 6087248718) := groupStats_246_68_33
private def ivs_g11_3_28 : List AQInterval := [⟨14, 246, 2, 3649177, 4375021, 44985059670, 44764967634, 0⟩, ⟨14, 246, 2, 4375022, 4740556, 0, 0, 0⟩, ⟨11, 263, 2, 4740557, 5570942, 0, 0, 0⟩, ⟨11, 272, 2, 5570943, 6000000, 0, 0, 0⟩]
private def mask_g11_3_28 (i : Nat) : Bool := (i == 11) || ((i == 14))
private def pSt_g11_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340860, 49988900, 17035200, 8731400600)
  | 14 => (260712, 36374730, 11521971, 6087248718)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_28 : checkProfileCanon false 28 11 3 ivs_g11_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_28) (mask := mask_g11_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_11.symm | inr hi => subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_28_11.symm | inr hi => subst hi; exact hst_g11_3_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_29_2 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) := groupStats_271_82_40
private theorem hst_g11_3_29_14 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) := groupStats_245_68_33
private def ivs_g11_3_29 : List AQInterval := [⟨14, 247, 2, 3780248, 4656788, 17407469338, 17194636844, 0⟩, ⟨14, 248, 2, 4656789, 4826926, 0, 0, 0⟩, ⟨2, 276, 2, 4826927, 5757533, 55013623846, 54698665484, 0⟩, ⟨2, 278, 2, 5757534, 6000000, 0, 0, 0⟩]
private def mask_g11_3_29 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g11_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (407253, 63272307, 21672231, 11700835307)
  | 14 => (259488, 36073626, 11466704, 6013177134)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_29 : checkProfileCanon false 29 11 3 ivs_g11_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_29) (mask := mask_g11_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_14.symm)
    (by intro i hi; unfold mask_g11_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_29_2.symm | inr hi => subst hi; exact hst_g11_3_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_3_30_2 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) := groupStats_270_82_40
private theorem hst_g11_3_30_16 : statsWU 237 73 35 = (282906, 38522718, 13381914, 6235839324) := groupStats_237_73_35
private def ivs_g11_3_30 : List AQInterval := [⟨16, 241, 2, 3911319, 4750212, 24252241149, 24027368439, 0⟩, ⟨16, 244, 2, 4750213, 5075644, 0, 0, 0⟩, ⟨2, 276, 2, 5075645, 5891108, 0, 0, 0⟩, ⟨2, 278, 2, 5891109, 6000000, 0, 0, 0⟩]
private def mask_g11_3_30 (i : Nat) : Bool := (i == 2) || ((i == 16))
private def pSt_g11_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (405490, 62794534, 21576168, 11571358824)
  | 16 => (282906, 38522718, 13381914, 6235839324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_30 : checkProfileCanon false 30 11 3 ivs_g11_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_30) (mask := mask_g11_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_16.symm)
    (by intro i hi; unfold mask_g11_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_30_2.symm | inr hi => subst hi; exact hst_g11_3_30_16.symm)
    (by decide +kernel)

private theorem hst_g11_3_31_2 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) := groupStats_269_82_40
private theorem hst_g11_3_31_11 : statsWU 253 77 40 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_40
private def ivs_g11_3_31 : List AQInterval := [⟨11, 256, 2, 4042390, 4645648, 52679322455, 52399880110, 0⟩, ⟨11, 256, 2, 4645649, 5004268, 0, 0, 0⟩, ⟨2, 275, 2, 5004269, 5794349, 0, 0, 0⟩, ⟨2, 278, 2, 5794350, 6000000, 0, 0, 0⟩]
private def mask_g11_3_31 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403727, 62318524, 21480105, 11442836124)
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_31 : checkProfileCanon false 31 11 3 ivs_g11_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_31) (mask := mask_g11_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_2.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_31_2.symm | inr hi => subst hi; exact hst_g11_3_31_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_32_0 : statsWU 273 89 44 = (475065, 75059580, 27394035, 14026075050) := groupStats_273_89_44
private theorem hst_g11_3_32_11 : statsWU 252 77 40 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_40
private def ivs_g11_3_32 : List AQInterval := [⟨11, 258, 2, 4173461, 4965215, 31581330391, 31309226591, 0⟩, ⟨11, 259, 2, 4965216, 5231055, 0, 0, 0⟩, ⟨0, 281, 2, 5231056, 6000000, 0, 0, 0⟩]
private def mask_g11_3_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (475065, 75059580, 27394035, 14026075050)
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_32 : checkProfileCanon false 32 11 3 ivs_g11_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_32) (mask := mask_g11_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_32_0.symm | inr hi => subst hi; exact hst_g11_3_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_33_0 : statsWU 272 89 44 = (472995, 74494470, 27271560, 13871800020) := groupStats_272_89_44
private theorem hst_g11_3_33_11 : statsWU 251 77 40 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_40
private def ivs_g11_3_33 : List AQInterval := [⟨11, 260, 2, 4304532, 5147016, 22221330391, 21951084551, 0⟩, ⟨11, 261, 2, 5147017, 5358598, 0, 0, 0⟩, ⟨0, 280, 2, 5358599, 6000000, 0, 0, 0⟩]
private def mask_g11_3_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (472995, 74494470, 27271560, 13871800020)
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_33 : checkProfileCanon false 33 11 3 ivs_g11_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_33) (mask := mask_g11_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_33_0.symm | inr hi => subst hi; exact hst_g11_3_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_34_0 : statsWU 271 89 44 = (470925, 73931430, 27149085, 13718653140) := groupStats_271_89_44
private theorem hst_g11_3_34_11 : statsWU 250 77 40 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_40
private def ivs_g11_3_34 : List AQInterval := [⟨11, 262, 2, 4435603, 5321043, 12861330391, 12592942511, 0⟩, ⟨11, 263, 2, 5321044, 5468348, 0, 0, 0⟩, ⟨0, 280, 2, 5468349, 6000000, 0, 0, 0⟩]
private def mask_g11_3_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (470925, 73931430, 27149085, 13718653140)
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_34 : checkProfileCanon false 34 11 3 ivs_g11_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_34) (mask := mask_g11_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_34_0.symm | inr hi => subst hi; exact hst_g11_3_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_35_0 : statsWU 270 89 44 = (468855, 73370460, 27026610, 13566630270) := groupStats_270_89_44
private theorem hst_g11_3_35_11 : statsWU 249 77 40 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_40
private def ivs_g11_3_35 : List AQInterval := [⟨11, 264, 2, 4566674, 5486219, 3501330391, 3234800471, 0⟩, ⟨11, 265, 2, 5486220, 5562470, 0, 0, 0⟩, ⟨0, 281, 2, 5562471, 6000000, 37439126831, 37087833838, 0⟩]
private def mask_g11_3_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (468855, 73370460, 27026610, 13566630270)
  | 11 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_35 : checkProfileCanon false 35 11 3 ivs_g11_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_35) (mask := mask_g11_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_3_0.symm | inr hi => subst hi; exact hpT_g11_3_11.symm)
    (by intro i hi; unfold mask_g11_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_3_35_0.symm | inr hi => subst hi; exact hst_g11_3_35_11.symm)
    (by decide +kernel)

private theorem hst_g11_3_36_2 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) := groupStats_264_82_40
private def ivs_g11_3_36 : List AQInterval := [⟨2, 273, 2, 4697745, 5269463, 90482419423, 90161304782, 0⟩, ⟨2, 274, 2, 5269464, 5613927, 0, 0, 0⟩, ⟨2, 279, 2, 5613928, 6000000, 0, 0, 0⟩]
private def mask_g11_3_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394912, 59964919, 20999790, 10814405959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_36 : checkProfileCanon false 36 11 3 ivs_g11_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_36) (mask := mask_g11_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_37_2 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) := groupStats_263_82_40
private def ivs_g11_3_37 : List AQInterval := [⟨2, 275, 2, 4828816, 5563445, 51756028278, 51443233566, 0⟩, ⟨2, 277, 2, 5563446, 5858921, 0, 0, 0⟩, ⟨2, 279, 2, 5858922, 6000000, 0, 0, 0⟩]
private def mask_g11_3_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393149, 59499487, 20903727, 10691531911)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_37 : checkProfileCanon false 37 11 3 ivs_g11_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_37) (mask := mask_g11_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_38_2 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) := groupStats_262_82_40
private def ivs_g11_3_38 : List AQInterval := [⟨2, 277, 2, 4959887, 5750522, 34831228278, 34520533299, 0⟩, ⟨2, 280, 2, 5750523, 6000000, 0, 0, 0⟩]
private def mask_g11_3_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391386, 59035818, 20807664, 10569586964)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_38 : checkProfileCanon false 38 11 3 ivs_g11_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_38) (mask := mask_g11_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_39_2 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) := groupStats_261_82_40
private def ivs_g11_3_39 : List AQInterval := [⟨2, 280, 2, 5090958, 5991259, 20472823846, 20162150702, 0⟩, ⟨2, 280, 2, 5991260, 6000000, 0, 0, 0⟩]
private def mask_g11_3_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389623, 58573912, 20711601, 10448567592)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_39 : checkProfileCanon false 39 11 3 ivs_g11_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_39) (mask := mask_g11_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_40_2 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) := groupStats_260_82_40
private def ivs_g11_3_40 : List AQInterval := [⟨2, 280, 2, 5222029, 6000000, 0, 0, 0⟩]
private def mask_g11_3_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387860, 58113769, 20615538, 10328470269)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_40 : checkProfileCanon false 40 11 3 ivs_g11_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_40) (mask := mask_g11_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_3_41_2 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) := groupStats_259_82_40
private def ivs_g11_3_41 : List AQInterval := [⟨2, 280, 2, 5353100, 6000000, 0, 0, 0⟩]
private def mask_g11_3_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386097, 57655389, 20519475, 10209291469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_3_41 : checkProfileCanon false 41 11 3 ivs_g11_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_3) (ySt := yStLit) (pSt := pSt_g11_3_41) (mask := mask_g11_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_3_2.symm)
    (by intro i hi; unfold mask_g11_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_3_41_2.symm)
    (by decide +kernel)

theorem groupLo_11_3_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g11_3_8, hpr_g11_3_8⟩
  | 9 => exact ⟨ivs_g11_3_9, hpr_g11_3_9⟩
  | 10 => exact ⟨ivs_g11_3_10, hpr_g11_3_10⟩
  | 11 => exact ⟨ivs_g11_3_11, hpr_g11_3_11⟩
  | 12 => exact ⟨ivs_g11_3_12, hpr_g11_3_12⟩
  | 13 => exact ⟨ivs_g11_3_13, hpr_g11_3_13⟩
  | 14 => exact ⟨ivs_g11_3_14, hpr_g11_3_14⟩
  | 15 => exact ⟨ivs_g11_3_15, hpr_g11_3_15⟩
  | 16 => exact ⟨ivs_g11_3_16, hpr_g11_3_16⟩
  | 17 => exact ⟨ivs_g11_3_17, hpr_g11_3_17⟩
  | 18 => exact ⟨ivs_g11_3_18, hpr_g11_3_18⟩
  | 19 => exact ⟨ivs_g11_3_19, hpr_g11_3_19⟩
  | 20 => exact ⟨ivs_g11_3_20, hpr_g11_3_20⟩
  | 21 => exact ⟨ivs_g11_3_21, hpr_g11_3_21⟩
  | 22 => exact ⟨ivs_g11_3_22, hpr_g11_3_22⟩
  | 23 => exact ⟨ivs_g11_3_23, hpr_g11_3_23⟩
  | 24 => exact ⟨ivs_g11_3_24, hpr_g11_3_24⟩
  | 25 => exact ⟨ivs_g11_3_25, hpr_g11_3_25⟩
  | 26 => exact ⟨ivs_g11_3_26, hpr_g11_3_26⟩
  | 27 => exact ⟨ivs_g11_3_27, hpr_g11_3_27⟩
  | 28 => exact ⟨ivs_g11_3_28, hpr_g11_3_28⟩
  | 29 => exact ⟨ivs_g11_3_29, hpr_g11_3_29⟩
  | 30 => exact ⟨ivs_g11_3_30, hpr_g11_3_30⟩
  | 31 => exact ⟨ivs_g11_3_31, hpr_g11_3_31⟩
  | 32 => exact ⟨ivs_g11_3_32, hpr_g11_3_32⟩
  | 33 => exact ⟨ivs_g11_3_33, hpr_g11_3_33⟩
  | 34 => exact ⟨ivs_g11_3_34, hpr_g11_3_34⟩
  | 35 => exact ⟨ivs_g11_3_35, hpr_g11_3_35⟩
  | 36 => exact ⟨ivs_g11_3_36, hpr_g11_3_36⟩
  | 37 => exact ⟨ivs_g11_3_37, hpr_g11_3_37⟩
  | 38 => exact ⟨ivs_g11_3_38, hpr_g11_3_38⟩
  | 39 => exact ⟨ivs_g11_3_39, hpr_g11_3_39⟩
  | 40 => exact ⟨ivs_g11_3_40, hpr_g11_3_40⟩
  | 41 => exact ⟨ivs_g11_3_41, hpr_g11_3_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
