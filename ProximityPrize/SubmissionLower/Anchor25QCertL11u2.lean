import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g11_2_0 := baseRank_89_45
private abbrev pT_g11_2_0 := tailRank_89_45
private theorem hpT_g11_2_0 : buildWUTables 89 45 = (pB_g11_2_0, pT_g11_2_0) := rank_eq_89_45
private abbrev pB_g11_2_2 := baseRank_82_41
private abbrev pT_g11_2_2 := tailRank_82_41
private theorem hpT_g11_2_2 : buildWUTables 82 41 = (pB_g11_2_2, pT_g11_2_2) := rank_eq_82_41
private abbrev pB_g11_2_11 := baseRank_77_41
private abbrev pT_g11_2_11 := tailRank_77_41
private theorem hpT_g11_2_11 : buildWUTables 77 41 = (pB_g11_2_11, pT_g11_2_11) := rank_eq_77_41
private abbrev pB_g11_2_12 := baseRank_66_36
private abbrev pT_g11_2_12 := tailRank_66_36
private theorem hpT_g11_2_12 : buildWUTables 66 36 = (pB_g11_2_12, pT_g11_2_12) := rank_eq_66_36
private abbrev pB_g11_2_14 := baseRank_68_34
private abbrev pT_g11_2_14 := tailRank_68_34
private theorem hpT_g11_2_14 : buildWUTables 68 34 = (pB_g11_2_14, pT_g11_2_14) := rank_eq_68_34
private abbrev pB_g11_2_16 := baseRank_73_36
private abbrev pT_g11_2_16 := tailRank_73_36
private theorem hpT_g11_2_16 : buildWUTables 73 36 = (pB_g11_2_16, pT_g11_2_16) := rank_eq_73_36
private abbrev pB_g11_2_20 := baseRank_63_32
private abbrev pT_g11_2_20 := tailRank_63_32
private theorem hpT_g11_2_20 : buildWUTables 63 32 = (pB_g11_2_20, pT_g11_2_20) := rank_eq_63_32
private abbrev pB_g11_2_22 := baseRank_63_34
private abbrev pT_g11_2_22 := tailRank_63_34
private theorem hpT_g11_2_22 : buildWUTables 63 34 = (pB_g11_2_22, pT_g11_2_22) := rank_eq_63_34
private def pTbl_g11_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g11_2_0, pT_g11_2_0)
  | 2 => (pB_g11_2_2, pT_g11_2_2)
  | 11 => (pB_g11_2_11, pT_g11_2_11)
  | 12 => (pB_g11_2_12, pT_g11_2_12)
  | 14 => (pB_g11_2_14, pT_g11_2_14)
  | 16 => (pB_g11_2_16, pT_g11_2_16)
  | 20 => (pB_g11_2_20, pT_g11_2_20)
  | 22 => (pB_g11_2_22, pT_g11_2_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g11_2_9_2 : statsWU 291 82 41 = (442764, 73239663, 23614073, 14504323743) := groupStats_291_82_41
private theorem hst_g11_2_9_11 : statsWU 275 77 41 = (370500, 57873140, 18551780, 10829497640) := groupStats_275_77_41
private def ivs_g11_2_9 : List AQInterval := [⟨11, 242, 3, 1158828, 2281091, 16506951098, 15848357273, 0⟩, ⟨2, 264, 3, 2281092, 3029646, 0, 0, 0⟩, ⟨11, 244, 2, 3029647, 4156721, 79644570328, 79172988328, 0⟩, ⟨11, 260, 2, 4156722, 6000000, 0, 0, 0⟩]
private def mask_g11_2_9 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (442764, 73239663, 23614073, 14504323743)
  | 11 => (370500, 57873140, 18551780, 10829497640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_9 : checkProfileCanon false 9 11 2 ivs_g11_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_9) (mask := mask_g11_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_9_2.symm | inr hi => subst hi; exact hst_g11_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_10_0 : statsWU 295 89 45 = (520605, 88015710, 30088485, 17713927020) := groupStats_295_89_45
private theorem hst_g11_2_10_11 : statsWU 274 77 41 = (368940, 57444140, 18471960, 10711522640) := groupStats_274_77_41
private def ivs_g11_2_10 : List AQInterval := [⟨11, 244, 3, 1289899, 2402948, 3909202291, 3325569524, 0⟩, ⟨0, 268, 3, 2402949, 3106906, 31240537017, 30259287877, 0⟩, ⟨11, 244, 2, 3106907, 4141232, 72971350498, 72519146329, 0⟩, ⟨11, 261, 2, 4141233, 6000000, 0, 0, 0⟩]
private def mask_g11_2_10 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (520605, 88015710, 30088485, 17713927020)
  | 11 => (368940, 57444140, 18471960, 10711522640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_10 : checkProfileCanon false 10 11 2 ivs_g11_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_10) (mask := mask_g11_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_10_0.symm | inr hi => subst hi; exact hst_g11_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_11_0 : statsWU 294 89 45 = (518535, 87405060, 29966010, 17533785270) := groupStats_294_89_45
private theorem hst_g11_2_11_11 : statsWU 273 77 41 = (367380, 57016700, 18392140, 10594404080) := groupStats_273_77_41
private def ivs_g11_2_11 : List AQInterval := [⟨11, 247, 3, 1420970, 2492584, 0, 0, 0⟩, ⟨0, 270, 3, 2492585, 3193146, 30873554272, 29801488727, 0⟩, ⟨11, 245, 2, 3193147, 4170581, 73412486329, 72892138756, 0⟩, ⟨11, 262, 2, 4170582, 6000000, 0, 0, 0⟩]
private def mask_g11_2_11 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (518535, 87405060, 29966010, 17533785270)
  | 11 => (367380, 57016700, 18392140, 10594404080)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_11 : checkProfileCanon false 11 11 2 ivs_g11_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_11) (mask := mask_g11_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_11_0.symm | inr hi => subst hi; exact hst_g11_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_12_0 : statsWU 293 89 45 = (516465, 86796480, 29843535, 17354862750) := groupStats_293_89_45
private theorem hst_g11_2_12_2 : statsWU 288 82 41 = (437472, 71704983, 23325638, 14059263015) := groupStats_288_82_41
private theorem hst_g11_2_12_11 : statsWU 272 77 41 = (365820, 56590820, 18312320, 10478138840) := groupStats_272_77_41
private def ivs_g11_2_12 : List AQInterval := [⟨2, 258, 3, 1552041, 2572653, 73333262787, 72448786402, 0⟩, ⟨0, 271, 3, 2572654, 3273751, 2235648989, 1414802622, 0⟩, ⟨11, 246, 2, 3273752, 4199689, 74366907593, 73744234022, 0⟩, ⟨11, 219, 1, 4199690, 6000000, 0, 0, 0⟩]
private def mask_g11_2_12 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (516465, 86796480, 29843535, 17354862750)
  | 2 => (437472, 71704983, 23325638, 14059263015)
  | 11 => (365820, 56590820, 18312320, 10478138840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_12 : checkProfileCanon false 12 11 2 ivs_g11_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_12) (mask := mask_g11_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_12_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_12_2.symm | inr hi => subst hi; exact hst_g11_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_13_0 : statsWU 292 89 45 = (514395, 86189970, 29721060, 17177155320) := groupStats_292_89_45
private theorem hst_g11_2_13_2 : statsWU 287 82 41 = (435708, 71196951, 23229493, 13912949799) := groupStats_287_82_41
private theorem hst_g11_2_13_11 : statsWU 271 77 41 = (364260, 56166500, 18232500, 10362723800) := groupStats_271_77_41
private def ivs_g11_2_13 : List AQInterval := [⟨2, 261, 3, 1683112, 2731705, 53819442299, 52957506559, 0⟩, ⟨0, 274, 3, 2731706, 3405410, 0, 0, 0⟩, ⟨11, 248, 2, 3405411, 4351313, 69633456084, 68719545583, 0⟩, ⟨11, 220, 1, 4351314, 6000000, 0, 0, 0⟩]
private def mask_g11_2_13 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (514395, 86189970, 29721060, 17177155320)
  | 2 => (435708, 71196951, 23229493, 13912949799)
  | 11 => (364260, 56166500, 18232500, 10362723800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_13 : checkProfileCanon false 13 11 2 ivs_g11_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_13) (mask := mask_g11_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_13_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_13_2.symm | inr hi => subst hi; exact hst_g11_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_14_0 : statsWU 291 89 45 = (512325, 85585530, 29598585, 17000658840) := groupStats_291_89_45
private theorem hst_g11_2_14_2 : statsWU 286 82 41 = (433944, 70690683, 23133348, 13767650883) := groupStats_286_82_41
private theorem hst_g11_2_14_11 : statsWU 270 77 41 = (362700, 55743740, 18152680, 10248155840) := groupStats_270_77_41
private def ivs_g11_2_14 : List AQInterval := [⟨2, 263, 3, 1814183, 2866383, 28457326452, 27688684745, 0⟩, ⟨0, 277, 3, 2866384, 3519850, 0, 0, 0⟩, ⟨11, 249, 2, 3519851, 4499644, 54300538847, 53743048345, 0⟩, ⟨11, 222, 1, 4499645, 6000000, 0, 0, 0⟩]
private def mask_g11_2_14 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (512325, 85585530, 29598585, 17000658840)
  | 2 => (433944, 70690683, 23133348, 13767650883)
  | 11 => (362700, 55743740, 18152680, 10248155840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_14 : checkProfileCanon false 14 11 2 ivs_g11_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_14) (mask := mask_g11_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_14_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_14_2.symm | inr hi => subst hi; exact hst_g11_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_15_0 : statsWU 290 89 45 = (510255, 84983160, 29476110, 16825369170) := groupStats_290_89_45
private theorem hst_g11_2_15_2 : statsWU 285 82 41 = (432180, 70186179, 23037203, 13623362739) := groupStats_285_82_41
private theorem hst_g11_2_15_11 : statsWU 269 77 41 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_41
private def ivs_g11_2_15 : List AQInterval := [⟨2, 266, 3, 1945254, 2993922, 14669961939, 13882239634, 0⟩, ⟨0, 279, 3, 2993923, 3579934, 0, 0, 0⟩, ⟨11, 250, 2, 3579935, 4545675, 55652983384, 55008139956, 0⟩, ⟨11, 224, 1, 4545676, 6000000, 213178992417, 213001179971, 0⟩]
private def mask_g11_2_15 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (510255, 84983160, 29476110, 16825369170)
  | 2 => (432180, 70186179, 23037203, 13623362739)
  | 11 => (361140, 55322540, 18072860, 10134431840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_15 : checkProfileCanon false 15 11 2 ivs_g11_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_15) (mask := mask_g11_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_15_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_15_2.symm | inr hi => subst hi; exact hst_g11_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_16_0 : statsWU 289 89 45 = (508185, 84382860, 29353635, 16651282170) := groupStats_289_89_45
private theorem hst_g11_2_16_2 : statsWU 284 82 41 = (430416, 69683439, 22941058, 13480081839) := groupStats_284_82_41
private theorem hst_g11_2_16_11 : statsWU 268 77 41 = (359580, 54902900, 17993040, 10021548680) := groupStats_268_77_41
private def ivs_g11_2_16 : List AQInterval := [⟨2, 269, 3, 2076325, 3100217, 3279872315, 2597829502, 0⟩, ⟨0, 281, 3, 3100218, 3629257, 0, 0, 0⟩, ⟨11, 250, 2, 3629258, 4594706, 45122491618, 44591910981, 0⟩, ⟨11, 227, 1, 4594707, 6000000, 202297121422, 202073939198, 0⟩]
private def mask_g11_2_16 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (508185, 84382860, 29353635, 16651282170)
  | 2 => (430416, 69683439, 22941058, 13480081839)
  | 11 => (359580, 54902900, 17993040, 10021548680)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_16 : checkProfileCanon false 16 11 2 ivs_g11_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_16) (mask := mask_g11_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_16_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_16_2.symm | inr hi => subst hi; exact hst_g11_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_17_0 : statsWU 288 89 45 = (506115, 83784630, 29231160, 16478393700) := groupStats_288_89_45
private theorem hst_g11_2_17_2 : statsWU 283 82 41 = (428652, 69182463, 22844913, 13337804655) := groupStats_283_82_41
private theorem hst_g11_2_17_11 : statsWU 267 77 41 = (358020, 54484820, 17913220, 9909503240) := groupStats_267_77_41
private def ivs_g11_2_17 : List AQInterval := [⟨2, 272, 3, 2207396, 3127122, 0, 0, 0⟩, ⟨0, 281, 3, 3127123, 3613308, 0, 0, 0⟩, ⟨11, 250, 2, 3613309, 4519128, 54913718594, 54243791542, 0⟩, ⟨0, 278, 2, 4519129, 5857448, 137665113830, 136998296790, 0⟩, ⟨0, 275, 2, 5857449, 6000000, 0, 0, 0⟩]
private def mask_g11_2_17 (i : Nat) : Bool := (i == 0) || ((i == 2) || ((i == 11)))
private def pSt_g11_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (506115, 83784630, 29231160, 16478393700)
  | 2 => (428652, 69182463, 22844913, 13337804655)
  | 11 => (358020, 54484820, 17913220, 9909503240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_17 : checkProfileCanon false 17 11 2 ivs_g11_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_17) (mask := mask_g11_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_17_0.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_17_2.symm | inr hi => subst hi; exact hst_g11_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_18_0 : statsWU 287 89 45 = (504045, 83188470, 29108685, 16306699620) := groupStats_287_89_45
private theorem hst_g11_2_18_11 : statsWU 266 77 41 = (356460, 54068300, 17833400, 9798292400) := groupStats_266_77_41
private def ivs_g11_2_18 : List AQInterval := [⟨0, 274, 3, 2338467, 3217476, 51424284185, 50477435450, 0⟩, ⟨0, 282, 3, 3217477, 3619762, 0, 0, 0⟩, ⟨11, 250, 2, 3619763, 4479421, 58425356826, 57237106170, 0⟩, ⟨11, 263, 2, 4479422, 5712057, 670437770, 274972282, 0⟩, ⟨11, 269, 2, 5712058, 6000000, 0, 0, 0⟩]
private def mask_g11_2_18 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (504045, 83188470, 29108685, 16306699620)
  | 11 => (356460, 54068300, 17833400, 9798292400)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_18 : checkProfileCanon false 18 11 2 ivs_g11_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_18) (mask := mask_g11_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_18_0.symm | inr hi => subst hi; exact hst_g11_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_19_0 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) := groupStats_286_89_45
private theorem hst_g11_2_19_11 : statsWU 265 77 41 = (354900, 53653340, 17753580, 9687913040) := groupStats_265_77_41
private def ivs_g11_2_19 : List AQInterval := [⟨0, 277, 3, 2469538, 3374722, 28101833890, 27223089025, 0⟩, ⟨0, 283, 3, 3374723, 3613588, 0, 0, 0⟩, ⟨11, 249, 2, 3613589, 4418457, 52814019025, 52147626778, 0⟩, ⟨11, 262, 2, 4418458, 5612866, 5000183342, 4548797994, 0⟩, ⟨11, 269, 2, 5612867, 6000000, 0, 0, 0⟩]
private def mask_g11_2_19 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501975, 82594380, 28986210, 16136195790)
  | 11 => (354900, 53653340, 17753580, 9687913040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_19 : checkProfileCanon false 19 11 2 ivs_g11_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_19) (mask := mask_g11_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_19_0.symm | inr hi => subst hi; exact hst_g11_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_20_0 : statsWU 285 89 45 = (499905, 82002360, 28863735, 15966878070) := groupStats_285_89_45
private theorem hst_g11_2_20_11 : statsWU 264 77 41 = (353340, 53239940, 17673760, 9578362040) := groupStats_264_77_41
private def ivs_g11_2_20 : List AQInterval := [⟨0, 279, 3, 2600609, 3503424, 0, 0, 0⟩, ⟨11, 246, 2, 3503425, 4045259, 66125936578, 64062922767, 0⟩, ⟨11, 256, 2, 4045260, 5102350, 22838426986, 22338084375, 0⟩, ⟨11, 269, 2, 5102351, 6000000, 0, 0, 0⟩]
private def mask_g11_2_20 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499905, 82002360, 28863735, 15966878070)
  | 11 => (353340, 53239940, 17673760, 9578362040)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_20 : checkProfileCanon false 20 11 2 ivs_g11_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_20) (mask := mask_g11_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_20_0.symm | inr hi => subst hi; exact hst_g11_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_21_0 : statsWU 284 89 45 = (497835, 81412410, 28741260, 15798742320) := groupStats_284_89_45
private theorem hst_g11_2_21_11 : statsWU 263 77 41 = (351780, 52828100, 17593940, 9469636280) := groupStats_263_77_41
private def ivs_g11_2_21 : List AQInterval := [⟨0, 282, 3, 2731680, 3542996, 0, 0, 0⟩, ⟨11, 246, 2, 3542997, 4047268, 61645180557, 60755816235, 0⟩, ⟨11, 256, 2, 4047269, 5071116, 25917550280, 25416089925, 0⟩, ⟨11, 269, 2, 5071117, 6000000, 0, 0, 0⟩]
private def mask_g11_2_21 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497835, 81412410, 28741260, 15798742320)
  | 11 => (351780, 52828100, 17593940, 9469636280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_21 : checkProfileCanon false 21 11 2 ivs_g11_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_21) (mask := mask_g11_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_21_0.symm | inr hi => subst hi; exact hst_g11_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_22_11 : statsWU 262 77 41 = (350220, 52417820, 17514120, 9361732640) := groupStats_262_77_41
private theorem hst_g11_2_22_14 : statsWU 252 68 34 = (268275, 38238375, 11868465, 6549789575) := groupStats_252_68_34
private theorem hst_g11_2_22_22 : statsWU 237 63 34 = (218064, 29182208, 8936576, 4699299088) := groupStats_237_63_34
private def ivs_g11_2_22 : List AQInterval := [⟨22, 228, 2, 2862751, 3965337, 11369358401, 11074719718, 0⟩, ⟨14, 248, 2, 3965338, 5034023, 0, 0, 0⟩, ⟨11, 270, 2, 5034024, 6000000, 0, 0, 0⟩]
private def mask_g11_2_22 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 22)))
private def pSt_g11_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (350220, 52417820, 17514120, 9361732640)
  | 14 => (268275, 38238375, 11868465, 6549789575)
  | 22 => (218064, 29182208, 8936576, 4699299088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_22 : checkProfileCanon false 22 11 2 ivs_g11_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_22) (mask := mask_g11_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => subst hi; exact hpT_g11_2_22.symm)
    (by intro i hi; unfold mask_g11_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_22_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_22_14.symm | inr hi => subst hi; exact hst_g11_2_22_22.symm)
    (by decide +kernel)

private theorem hst_g11_2_23_11 : statsWU 261 77 41 = (348660, 52009100, 17434300, 9254648000) := groupStats_261_77_41
private theorem hst_g11_2_23_14 : statsWU 251 68 34 = (267050, 37929675, 11813130, 6471997175) := groupStats_251_68_34
private theorem hst_g11_2_23_22 : statsWU 236 63 34 = (217008, 28931936, 8892400, 4639984624) := groupStats_236_63_34
private def ivs_g11_2_23 : List AQInterval := [⟨22, 230, 2, 2993822, 4070228, 6104048983, 5850514004, 0⟩, ⟨14, 250, 2, 4070229, 5072886, 8698504813, 8242538543, 0⟩, ⟨11, 270, 2, 5072887, 6000000, 0, 0, 0⟩]
private def mask_g11_2_23 (i : Nat) : Bool := (i == 11) || ((i == 14) || ((i == 22)))
private def pSt_g11_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (348660, 52009100, 17434300, 9254648000)
  | 14 => (267050, 37929675, 11813130, 6471997175)
  | 22 => (217008, 28931936, 8892400, 4639984624)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_23 : checkProfileCanon false 23 11 2 ivs_g11_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_23) (mask := mask_g11_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_11.symm | inr hi => cases hi with | inl h => subst h; exact hpT_g11_2_14.symm | inr hi => subst hi; exact hpT_g11_2_22.symm)
    (by intro i hi; unfold mask_g11_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_23_11.symm | inr hi => cases hi with | inl h => subst h; exact hst_g11_2_23_14.symm | inr hi => subst hi; exact hst_g11_2_23_22.symm)
    (by decide +kernel)

private theorem hst_g11_2_24_11 : statsWU 260 77 41 = (347100, 51601940, 17354480, 9148379240) := groupStats_260_77_41
private theorem hst_g11_2_24_20 : statsWU 231 63 32 = (211728, 27696416, 8671520, 4350862384) := groupStats_231_63_32
private def ivs_g11_2_24 : List AQInterval := [⟨20, 228, 2, 3124893, 4174775, 2649007206, 2399621752, 0⟩, ⟨11, 257, 2, 4174776, 5150660, 16535370392, 16093193984, 0⟩, ⟨11, 270, 2, 5150661, 6000000, 0, 0, 0⟩]
private def mask_g11_2_24 (i : Nat) : Bool := (i == 11) || ((i == 20))
private def pSt_g11_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (347100, 51601940, 17354480, 9148379240)
  | 20 => (211728, 27696416, 8671520, 4350862384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_24 : checkProfileCanon false 24 11 2 ivs_g11_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_24) (mask := mask_g11_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_11.symm | inr hi => subst hi; exact hpT_g11_2_20.symm)
    (by intro i hi; unfold mask_g11_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_24_11.symm | inr hi => subst hi; exact hst_g11_2_24_20.symm)
    (by decide +kernel)

private theorem hst_g11_2_25_11 : statsWU 259 77 41 = (345540, 51196340, 17274660, 9042923240) := groupStats_259_77_41
private theorem hst_g11_2_25_12 : statsWU 244 66 36 = (245072, 33831207, 10520994, 5611656055) := groupStats_244_66_36
private def ivs_g11_2_25 : List AQInterval := [⟨12, 239, 2, 3255964, 4286185, 18228958322, 17891321274, 0⟩, ⟨11, 258, 2, 4286186, 5262878, 5348861105, 4955739388, 0⟩, ⟨11, 271, 2, 5262879, 6000000, 0, 0, 0⟩]
private def mask_g11_2_25 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (345540, 51196340, 17274660, 9042923240)
  | 12 => (245072, 33831207, 10520994, 5611656055)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_25 : checkProfileCanon false 25 11 2 ivs_g11_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_25) (mask := mask_g11_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_11.symm | inr hi => subst hi; exact hpT_g11_2_12.symm)
    (by intro i hi; unfold mask_g11_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_25_11.symm | inr hi => subst hi; exact hst_g11_2_25_12.symm)
    (by decide +kernel)

private theorem hst_g11_2_26_11 : statsWU 258 77 41 = (343980, 50792300, 17194840, 8938276880) := groupStats_258_77_41
private theorem hst_g11_2_26_12 : statsWU 243 66 36 = (243916, 33549143, 10470317, 5542832439) := groupStats_243_66_36
private def ivs_g11_2_26 : List AQInterval := [⟨12, 241, 2, 3387035, 4400575, 11742140022, 11411561602, 0⟩, ⟨11, 260, 2, 4400576, 5388377, 5193179510, 4795779774, 0⟩, ⟨11, 271, 2, 5388378, 6000000, 0, 0, 0⟩]
private def mask_g11_2_26 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (343980, 50792300, 17194840, 8938276880)
  | 12 => (243916, 33549143, 10470317, 5542832439)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_26 : checkProfileCanon false 26 11 2 ivs_g11_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_26) (mask := mask_g11_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_11.symm | inr hi => subst hi; exact hpT_g11_2_12.symm)
    (by intro i hi; unfold mask_g11_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_26_11.symm | inr hi => subst hi; exact hst_g11_2_26_12.symm)
    (by decide +kernel)

private theorem hst_g11_2_27_11 : statsWU 257 77 41 = (342420, 50389820, 17115020, 8834437040) := groupStats_257_77_41
private theorem hst_g11_2_27_12 : statsWU 242 66 36 = (242760, 33268235, 10419640, 5474571795) := groupStats_242_66_36
private def ivs_g11_2_27 : List AQInterval := [⟨12, 242, 2, 3518106, 4503946, 0, 0, 0⟩, ⟨11, 261, 2, 4503947, 5468656, 0, 0, 0⟩, ⟨11, 271, 2, 5468657, 6000000, 0, 0, 0⟩]
private def mask_g11_2_27 (i : Nat) : Bool := (i == 11) || ((i == 12))
private def pSt_g11_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (342420, 50389820, 17115020, 8834437040)
  | 12 => (242760, 33268235, 10419640, 5474571795)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_27 : checkProfileCanon false 27 11 2 ivs_g11_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_27) (mask := mask_g11_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_11.symm | inr hi => subst hi; exact hpT_g11_2_12.symm)
    (by intro i hi; unfold mask_g11_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_27_11.symm | inr hi => subst hi; exact hst_g11_2_27_12.symm)
    (by decide +kernel)

private theorem hst_g11_2_28_11 : statsWU 256 77 41 = (340860, 49988900, 17035200, 8731400600) := groupStats_256_77_41
private theorem hst_g11_2_28_14 : statsWU 246 68 34 = (260925, 36404550, 11536455, 6092228800) := groupStats_246_68_34
private def ivs_g11_2_28 : List AQInterval := [⟨14, 246, 2, 3649177, 4577302, 28647760996, 28220172374, 0⟩, ⟨11, 262, 2, 4577303, 5518506, 0, 0, 0⟩, ⟨11, 272, 2, 5518507, 6000000, 0, 0, 0⟩]
private def mask_g11_2_28 (i : Nat) : Bool := (i == 11) || ((i == 14))
private def pSt_g11_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (340860, 49988900, 17035200, 8731400600)
  | 14 => (260925, 36404550, 11536455, 6092228800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_28 : checkProfileCanon false 28 11 2 ivs_g11_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_28) (mask := mask_g11_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_11.symm | inr hi => subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_28_11.symm | inr hi => subst hi; exact hst_g11_2_28_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_29_2 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := groupStats_271_82_41
private theorem hst_g11_2_29_14 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) := groupStats_245_68_34
private def ivs_g11_2_29 : List AQInterval := [⟨14, 248, 2, 3780248, 4711410, 20165895998, 19807155070, 0⟩, ⟨2, 274, 2, 4711411, 5635750, 53359258988, 52631252064, 0⟩, ⟨2, 278, 2, 5635751, 6000000, 0, 0, 0⟩]
private def mask_g11_2_29 (i : Nat) : Bool := (i == 2) || ((i == 14))
private def pSt_g11_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (407484, 63308343, 21691173, 11707484103)
  | 14 => (259700, 36103200, 11481120, 6018096700)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_29 : checkProfileCanon false 29 11 2 ivs_g11_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_29) (mask := mask_g11_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_14.symm)
    (by intro i hi; unfold mask_g11_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_29_2.symm | inr hi => subst hi; exact hst_g11_2_29_14.symm)
    (by decide +kernel)

private theorem hst_g11_2_30_2 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := groupStats_270_82_41
private theorem hst_g11_2_30_16 : statsWU 237 73 36 = (283309, 38577828, 13411131, 6244739158) := groupStats_237_73_36
private def ivs_g11_2_30 : List AQInterval := [⟨16, 244, 2, 3911319, 4861513, 42035898968, 41508160821, 0⟩, ⟨2, 276, 2, 4861514, 5828863, 33145050210, 32629447239, 0⟩, ⟨2, 278, 2, 5828864, 6000000, 0, 0, 0⟩]
private def mask_g11_2_30 (i : Nat) : Bool := (i == 2) || ((i == 16))
private def pSt_g11_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (405720, 62830299, 21595028, 11577934179)
  | 16 => (283309, 38577828, 13411131, 6244739158)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_30 : checkProfileCanon false 30 11 2 ivs_g11_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_30) (mask := mask_g11_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_16.symm)
    (by intro i hi; unfold mask_g11_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_30_2.symm | inr hi => subst hi; exact hst_g11_2_30_16.symm)
    (by decide +kernel)

private theorem hst_g11_2_31_2 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) := groupStats_269_82_41
private theorem hst_g11_2_31_11 : statsWU 253 77 41 = (336180, 48795500, 16795740, 8427080480) := groupStats_253_77_41
private def ivs_g11_2_31 : List AQInterval := [⟨11, 256, 2, 4042390, 4789444, 40924278801, 40257913104, 0⟩, ⟨2, 275, 2, 4789445, 5682892, 52175178504, 51577841190, 0⟩, ⟨2, 278, 2, 5682893, 6000000, 0, 0, 0⟩]
private def mask_g11_2_31 (i : Nat) : Bool := (i == 2) || ((i == 11))
private def pSt_g11_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (403956, 62354019, 21498883, 11449338579)
  | 11 => (336180, 48795500, 16795740, 8427080480)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_31 : checkProfileCanon false 31 11 2 ivs_g11_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_31) (mask := mask_g11_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_2.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_31_2.symm | inr hi => subst hi; exact hst_g11_2_31_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_32_0 : statsWU 273 89 45 = (475065, 75059580, 27394035, 14026075050) := groupStats_273_89_45
private theorem hst_g11_2_32_11 : statsWU 252 77 41 = (334620, 48400820, 16715920, 8327226440) := groupStats_252_77_41
private def ivs_g11_2_32 : List AQInterval := [⟨11, 259, 2, 4173461, 5025458, 33188784102, 32444206263, 0⟩, ⟨0, 281, 2, 5025459, 6000000, 64315523765, 63662009937, 0⟩]
private def mask_g11_2_32 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (475065, 75059580, 27394035, 14026075050)
  | 11 => (334620, 48400820, 16715920, 8327226440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_32 : checkProfileCanon false 32 11 2 ivs_g11_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_32) (mask := mask_g11_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_32_0.symm | inr hi => subst hi; exact hst_g11_2_32_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_33_0 : statsWU 272 89 45 = (472995, 74494470, 27271560, 13871800020) := groupStats_272_89_45
private theorem hst_g11_2_33_11 : statsWU 251 77 41 = (333060, 48007700, 16636100, 8228160200) := groupStats_251_77_41
private def ivs_g11_2_33 : List AQInterval := [⟨11, 261, 2, 4304532, 5217751, 22389340627, 21922628892, 0⟩, ⟨0, 280, 2, 5217752, 6000000, 0, 0, 0⟩]
private def mask_g11_2_33 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (472995, 74494470, 27271560, 13871800020)
  | 11 => (333060, 48007700, 16636100, 8228160200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_33 : checkProfileCanon false 33 11 2 ivs_g11_2_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_33) (mask := mask_g11_2_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_33_0.symm | inr hi => subst hi; exact hst_g11_2_33_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_34_0 : statsWU 271 89 45 = (470925, 73931430, 27149085, 13718653140) := groupStats_271_89_45
private theorem hst_g11_2_34_11 : statsWU 250 77 41 = (331500, 47616140, 16556280, 8129878640) := groupStats_250_77_41
private def ivs_g11_2_34 : List AQInterval := [⟨11, 263, 2, 4435603, 5382818, 13702834152, 13246864143, 0⟩, ⟨0, 280, 2, 5382819, 6000000, 0, 0, 0⟩]
private def mask_g11_2_34 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (470925, 73931430, 27149085, 13718653140)
  | 11 => (331500, 47616140, 16556280, 8129878640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_34 : checkProfileCanon false 34 11 2 ivs_g11_2_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_34) (mask := mask_g11_2_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_34_0.symm | inr hi => subst hi; exact hst_g11_2_34_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_35_0 : statsWU 270 89 45 = (468855, 73370460, 27026610, 13566630270) := groupStats_270_89_45
private theorem hst_g11_2_35_11 : statsWU 249 77 41 = (329940, 47226140, 16476460, 8032378640) := groupStats_249_77_41
private def ivs_g11_2_35 : List AQInterval := [⟨11, 265, 2, 4566674, 5524793, 6708962843, 6223944047, 0⟩, ⟨0, 280, 2, 5524794, 6000000, 0, 0, 0⟩]
private def mask_g11_2_35 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g11_2_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (468855, 73370460, 27026610, 13566630270)
  | 11 => (329940, 47226140, 16476460, 8032378640)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_35 : checkProfileCanon false 35 11 2 ivs_g11_2_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_35) (mask := mask_g11_2_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g11_2_0.symm | inr hi => subst hi; exact hpT_g11_2_11.symm)
    (by intro i hi; unfold mask_g11_2_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g11_2_35_0.symm | inr hi => subst hi; exact hst_g11_2_35_11.symm)
    (by decide +kernel)

private theorem hst_g11_2_36_2 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := groupStats_264_82_41
private def ivs_g11_2_36 : List AQInterval := [⟨2, 274, 2, 4697745, 5377917, 87024049896, 85778018497, 0⟩, ⟨2, 279, 2, 5377918, 6000000, 0, 0, 0⟩]
private def mask_g11_2_36 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_36 : checkProfileCanon false 36 11 2 ivs_g11_2_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_36) (mask := mask_g11_2_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_36_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_37_2 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := groupStats_263_82_41
private def ivs_g11_2_37 : List AQInterval := [⟨2, 277, 2, 4828816, 5648045, 68743250889, 67834508999, 0⟩, ⟨2, 279, 2, 5648046, 6000000, 0, 0, 0⟩]
private def mask_g11_2_37 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_37 : checkProfileCanon false 37 11 2 ivs_g11_2_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_37) (mask := mask_g11_2_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_37_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_38_2 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := groupStats_262_82_41
private def ivs_g11_2_38 : List AQInterval := [⟨2, 279, 2, 4959887, 5863892, 45468132157, 44762410976, 0⟩, ⟨2, 279, 2, 5863893, 6000000, 0, 0, 0⟩]
private def mask_g11_2_38 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_38 : checkProfileCanon false 38 11 2 ivs_g11_2_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_38) (mask := mask_g11_2_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_38_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_39_2 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := groupStats_261_82_41
private def ivs_g11_2_39 : List AQInterval := [⟨2, 280, 2, 5090958, 6000000, 18967902071, 18499177755, 0⟩]
private def mask_g11_2_39 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_39 : checkProfileCanon false 39 11 2 ivs_g11_2_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_39) (mask := mask_g11_2_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_39_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_40_2 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) := groupStats_260_82_41
private def ivs_g11_2_40 : List AQInterval := [⟨2, 280, 2, 5222029, 6000000, 0, 0, 0⟩]
private def mask_g11_2_40 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_40 : checkProfileCanon false 40 11 2 ivs_g11_2_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_40) (mask := mask_g11_2_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_40_2.symm)
    (by decide +kernel)

private theorem hst_g11_2_41_2 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := groupStats_259_82_41
private def ivs_g11_2_41 : List AQInterval := [⟨2, 280, 2, 5353100, 6000000, 0, 0, 0⟩]
private def mask_g11_2_41 (i : Nat) : Bool := (i == 2)
private def pSt_g11_2_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g11_2_41 : checkProfileCanon false 41 11 2 ivs_g11_2_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g11_2) (ySt := yStLit) (pSt := pSt_g11_2_41) (mask := mask_g11_2_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g11_2_2.symm)
    (by intro i hi; unfold mask_g11_2_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g11_2_41_2.symm)
    (by decide +kernel)

theorem groupLo_11_2_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 41) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 11 2 ivs = true := by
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
  | 9 => exact ⟨ivs_g11_2_9, hpr_g11_2_9⟩
  | 10 => exact ⟨ivs_g11_2_10, hpr_g11_2_10⟩
  | 11 => exact ⟨ivs_g11_2_11, hpr_g11_2_11⟩
  | 12 => exact ⟨ivs_g11_2_12, hpr_g11_2_12⟩
  | 13 => exact ⟨ivs_g11_2_13, hpr_g11_2_13⟩
  | 14 => exact ⟨ivs_g11_2_14, hpr_g11_2_14⟩
  | 15 => exact ⟨ivs_g11_2_15, hpr_g11_2_15⟩
  | 16 => exact ⟨ivs_g11_2_16, hpr_g11_2_16⟩
  | 17 => exact ⟨ivs_g11_2_17, hpr_g11_2_17⟩
  | 18 => exact ⟨ivs_g11_2_18, hpr_g11_2_18⟩
  | 19 => exact ⟨ivs_g11_2_19, hpr_g11_2_19⟩
  | 20 => exact ⟨ivs_g11_2_20, hpr_g11_2_20⟩
  | 21 => exact ⟨ivs_g11_2_21, hpr_g11_2_21⟩
  | 22 => exact ⟨ivs_g11_2_22, hpr_g11_2_22⟩
  | 23 => exact ⟨ivs_g11_2_23, hpr_g11_2_23⟩
  | 24 => exact ⟨ivs_g11_2_24, hpr_g11_2_24⟩
  | 25 => exact ⟨ivs_g11_2_25, hpr_g11_2_25⟩
  | 26 => exact ⟨ivs_g11_2_26, hpr_g11_2_26⟩
  | 27 => exact ⟨ivs_g11_2_27, hpr_g11_2_27⟩
  | 28 => exact ⟨ivs_g11_2_28, hpr_g11_2_28⟩
  | 29 => exact ⟨ivs_g11_2_29, hpr_g11_2_29⟩
  | 30 => exact ⟨ivs_g11_2_30, hpr_g11_2_30⟩
  | 31 => exact ⟨ivs_g11_2_31, hpr_g11_2_31⟩
  | 32 => exact ⟨ivs_g11_2_32, hpr_g11_2_32⟩
  | 33 => exact ⟨ivs_g11_2_33, hpr_g11_2_33⟩
  | 34 => exact ⟨ivs_g11_2_34, hpr_g11_2_34⟩
  | 35 => exact ⟨ivs_g11_2_35, hpr_g11_2_35⟩
  | 36 => exact ⟨ivs_g11_2_36, hpr_g11_2_36⟩
  | 37 => exact ⟨ivs_g11_2_37, hpr_g11_2_37⟩
  | 38 => exact ⟨ivs_g11_2_38, hpr_g11_2_38⟩
  | 39 => exact ⟨ivs_g11_2_39, hpr_g11_2_39⟩
  | 40 => exact ⟨ivs_g11_2_40, hpr_g11_2_40⟩
  | 41 => exact ⟨ivs_g11_2_41, hpr_g11_2_41⟩
  | _ + 42 => omega

end Koala7000.Anchor25QCert
