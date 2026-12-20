import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank10
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank11
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank2
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank3
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g3_1_10 : List AQInterval := [⟨7, 342, 12, 1310707, 1487961, 1395396025, 0, 0⟩, ⟨7, 340, 11, 1487962, 1642804, 0, 0, 0⟩, ⟨7, 340, 10, 1642805, 1649679, 51618359456, 46232222119, 0⟩, ⟨8, 269, 7, 1649680, 2255794, 64080518264, 62712245867, 0⟩, ⟨8, 269, 7, 2255795, 2259444, 0, 0, 0⟩, ⟨0, 115, 0, 2259445, 4486000, 241600000000, 241576021200, 0⟩, ⟨0, 115, 0, 4486001, 4550000, 241600000000, 241576021200, 0⟩]
private def mask_g3_1_10 (i : Nat) : Bool := (i == 0) || (i == 7) || (i == 8)
private def pTbl_g3_1_10 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_55_24, tailRank_55_24)
  | 7 => (baseRank_118_53, tailRank_118_53)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_10 : Nat → Nat × Nat × Nat × Nat
  | 0 => (114800, 11281600, 4051700, 1313504400)
  | 7 => (997920, 197007525, 75817170, 45713641545)
  | 8 => (439890, 69314366, 24257332, 12972672064)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_10 : checkProfileCanon true 10 3 1 ivs_g3_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_10) (ySt := yStLit)
    (pSt := pSt_g3_1_10) (mask := mask_g3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_55_24.symm
      · exact rank_eq_118_53.symm
      · exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_170_55_24.symm
      · exact groupStats_338_118_53.symm
      · exact groupStats_274_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_10 : List AQInterval := [⟨13, 283, 8, 1306959, 1790699, 31384062265, 29567139696, 0⟩, ⟨13, 284, 8, 1790700, 1808553, 0, 0, 0⟩, ⟨13, 278, 6, 1808554, 2539758, 173805893667, 172428287656, 0⟩, ⟨13, 278, 6, 2539759, 2544535, 0, 0, 0⟩, ⟨13, 188, 0, 2544536, 4486000, 0, 0, 0⟩, ⟨13, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_1_10 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_42, tailRank_89_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_10 : Nat → Nat × Nat × Nat × Nat
  | 13 => (508776, 84735800, 29346210, 16776509168)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_10 : checkProfileCanon true 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_10) (ySt := yStLit)
    (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_10, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_290_89_42.symm)
    (by decide +kernel)

private def ivs_g3_1_11 : List AQInterval := [⟨37, 341, 11, 1441778, 1647331, 18460623089, 13824885098, 0⟩, ⟨38, 304, 10, 1647332, 1800171, 0, 0, 0⟩, ⟨38, 309, 10, 1800172, 1819446, 0, 0, 0⟩, ⟨8, 278, 7, 1819447, 2484854, 37119626610, 35756705950, 0⟩, ⟨8, 278, 7, 2484855, 2488714, 0, 0, 0⟩, ⟨4, 188, 0, 2488715, 4486000, 0, 0, 0⟩, ⟨4, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_11 (i : Nat) : Bool := (i == 4) || (i == 8) || (i == 37) || (i == 38)
private def pTbl_g3_1_11 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_88_41, tailRank_88_41)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 37 => (baseRank_117_53, tailRank_117_53)
  | 38 => (baseRank_104_48, tailRank_104_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_11 : Nat → Nat × Nat × Nat × Nat
  | 4 => (443520, 67738776, 25208932, 12209441832)
  | 8 => (437998, 68795958, 24150434, 12830628272)
  | 37 => (977535, 191774700, 73695870, 44230627350)
  | 38 => (675906, 115936499, 45311084, 23343317711)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_11 : checkProfileCanon true 11 3 1 ivs_g3_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_11) (ySt := yStLit)
    (pSt := pSt_g3_1_11) (mask := mask_g3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact rank_eq_88_41.symm
      · exact rank_eq_85_42.symm
      · exact rank_eq_117_53.symm
      · exact rank_eq_104_48.symm)
    (by
      intro i hi
      simp only [mask_g3_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact groupStats_263_88_41.symm
      · exact groupStats_273_85_42.symm
      · exact groupStats_336_117_53.symm
      · exact groupStats_293_104_48.symm)
    (by decide +kernel)

private def ivs_g4_1_11 : List AQInterval := [⟨16, 337, 9, 1438030, 1832873, 0, 0, 0⟩, ⟨16, 338, 9, 1832874, 1848288, 0, 0, 0⟩, ⟨16, 338, 8, 1848289, 1851961, 0, 0, 0⟩, ⟨16, 341, 8, 1851962, 2277049, 10706130349, 7852612524, 0⟩, ⟨16, 341, 8, 2277050, 2279186, 0, 0, 0⟩, ⟨16, 341, 7, 2279187, 2280943, 0, 0, 0⟩, ⟨16, 315, 5, 2280944, 2905578, 609912521600, 608069203257, 0⟩, ⟨16, 315, 5, 2905579, 2926033, 0, 0, 0⟩, ⟨16, 222, 0, 2926034, 4486000, 0, 0, 0⟩, ⟨16, 222, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 16)
private def pTbl_g4_1_11 : Nat → BTree Nat × BTree Nat
  | 16 => (baseRank_104_52, tailRank_104_52)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_11 : Nat → Nat × Nat × Nat × Nat
  | 16 => (808992, 157500630, 54643212, 36443859258)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_11 : checkProfileCanon true 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_11) (ySt := yStLit)
    (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_104_52.symm)
    (by
      intro i hi
      simp only [mask_g4_1_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_339_104_52.symm)
    (by decide +kernel)

private def ivs_g3_1_12 : List AQInterval := [⟨12, 302, 9, 1572849, 1918015, 91172919255, 88792998454, 0⟩, ⟨12, 304, 9, 1918016, 1957520, 0, 0, 0⟩, ⟨12, 298, 7, 1957521, 2613647, 154083437925, 152224133675, 0⟩, ⟨12, 298, 7, 2613648, 2616695, 0, 0, 0⟩, ⟨12, 194, 0, 2616696, 4486000, 1285544000000, 1285416409758, 0⟩, ⟨12, 194, 0, 4486001, 4550000, 1285544000000, 1285416409758, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 12)
private def pTbl_g3_1_12 : Nat → BTree Nat × BTree Nat
  | 12 => (baseRank_97_46, tailRank_97_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_12 : Nat → Nat × Nat × Nat × Nat
  | 12 => (600002, 101950238, 37653768, 20458858420)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_12 : checkProfileCanon true 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_12) (ySt := yStLit)
    (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_97_46.symm)
    (by
      intro i hi
      simp only [mask_g3_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_293_97_46.symm)
    (by decide +kernel)

private def ivs_g4_1_12 : List AQInterval := [⟨12, 291, 8, 1569101, 1611435, 19236405710, 17807563010, 0⟩, ⟨12, 292, 8, 1611436, 1691053, 0, 0, 0⟩, ⟨12, 293, 8, 1691054, 1746201, 0, 0, 0⟩, ⟨12, 291, 7, 1746202, 2056132, 148192828475, 146919024597, 0⟩, ⟨8, 260, 5, 2056133, 2936967, 63733623166, 62752720318, 0⟩, ⟨8, 260, 5, 2936968, 2940726, 0, 0, 0⟩, ⟨8, 174, 0, 2940727, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 8) || (i == 12)
private def pTbl_g4_1_12 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | 12 => (baseRank_96_46, tailRank_96_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_12 : Nat → Nat × Nat × Nat × Nat
  | 8 => (427119, 66772937, 23279641, 12403678133)
  | 12 => (589662, 100057172, 36650788, 20069619178)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_12 : checkProfileCanon true 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_12) (ySt := yStLit)
    (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_84_42.symm
      · exact rank_eq_96_46.symm)
    (by
      intro i hi
      simp only [mask_g4_1_12, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_272_84_42.symm
      · exact groupStats_293_96_46.symm)
    (by decide +kernel)

private def ivs_g3_1_13 : List AQInterval := [⟨12, 307, 9, 1703920, 2009331, 0, 0, 0⟩, ⟨2, 210, 5, 2009332, 2584770, 22959010635, 22499673679, 0⟩, ⟨2, 210, 5, 2584771, 2589628, 0, 0, 0⟩, ⟨2, 142, 0, 2589629, 4486000, 454584000000, 454538882538, 0⟩, ⟨2, 142, 0, 4486001, 4550000, 454584000000, 454538882538, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 2) || (i == 12)
private def pTbl_g3_1_13 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_68_30, tailRank_68_30)
  | 12 => (baseRank_97_46, tailRank_97_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_13 : Nat → Nat × Nat × Nat × Nat
  | 2 => (198276, 22775948, 8652224, 3081067184)
  | 12 => (597558, 101234146, 37496318, 20249043464)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_13 : checkProfileCanon true 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_13) (ySt := yStLit)
    (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_68_30.symm
      · exact rank_eq_97_46.symm)
    (by
      intro i hi
      simp only [mask_g3_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_197_68_30.symm
      · exact groupStats_292_97_46.symm)
    (by decide +kernel)

private def ivs_g4_1_13 : List AQInterval := [⟨13, 287, 7, 1700172, 2186562, 65074860514, 63481320095, 0⟩, ⟨13, 289, 7, 2186563, 2228342, 0, 0, 0⟩, ⟨13, 276, 5, 2228343, 3049120, 199162001332, 198008604690, 0⟩, ⟨13, 276, 5, 3049121, 3058709, 0, 0, 0⟩, ⟨13, 188, 0, 3058710, 4486000, 0, 0, 0⟩, ⟨13, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_1_13 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_42, tailRank_89_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_13 : Nat → Nat × Nat × Nat × Nat
  | 13 => (502584, 82946312, 28980366, 16259343008)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_13 : checkProfileCanon true 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_13) (ySt := yStLit)
    (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_287_89_42.symm)
    (by decide +kernel)

private def ivs_g3_1_14 : List AQInterval := [⟨4, 269, 7, 1834991, 2108157, 33049571233, 31671782133, 0⟩, ⟨4, 271, 7, 2108158, 2161497, 0, 0, 0⟩, ⟨4, 272, 6, 2161498, 2670041, 44202708957, 43018595781, 0⟩, ⟨4, 273, 6, 2670042, 2685283, 0, 0, 0⟩, ⟨4, 221, 2, 2685284, 4486000, 332520486297, 332062701335, 0⟩, ⟨4, 221, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 4)
private def pTbl_g3_1_14 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_14 : Nat → Nat × Nat × Nat × Nat
  | 4 => (437472, 66154200, 24855859, 11794278888)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_14 : checkProfileCanon true 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_14) (ySt := yStLit)
    (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g3_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_88_41.symm)
    (by decide +kernel)

private def ivs_g4_1_14 : List AQInterval := [⟨13, 295, 7, 1831243, 2384711, 735518714, 0, 0⟩, ⟨13, 296, 7, 2384712, 2404197, 0, 0, 0⟩, ⟨13, 296, 6, 2404198, 2407695, 1596692810, 0, 0⟩, ⟨13, 284, 5, 2407696, 3323517, 176130402576, 174979291821, 0⟩, ⟨13, 284, 5, 3323518, 3334074, 0, 0, 0⟩, ⟨13, 186, 0, 3334075, 4486000, 0, 0, 0⟩, ⟨13, 186, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_1_14 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_42, tailRank_89_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_14 : Nat → Nat × Nat × Nat × Nat
  | 13 => (500520, 82353944, 28858418, 16089333392)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_14 : checkProfileCanon true 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_14) (ySt := yStLit)
    (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_286_89_42.symm)
    (by decide +kernel)

private def ivs_g3_1_15 : List AQInterval := [⟨4, 280, 7, 1966062, 2391948, 8420347465, 7047447265, 0⟩, ⟨4, 280, 7, 2391949, 2396095, 0, 0, 0⟩, ⟨4, 283, 6, 2396096, 2992266, 20802761106, 19623292821, 0⟩, ⟨4, 283, 6, 2992267, 2998279, 0, 0, 0⟩, ⟨4, 185, 0, 2998280, 4486000, 504000000000, 503899956000, 0⟩, ⟨4, 185, 0, 4486001, 4550000, 504000000000, 503899956000, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 4)
private def pTbl_g3_1_15 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_88_41, tailRank_88_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_15 : Nat → Nat × Nat × Nat × Nat
  | 4 => (435456, 65630040, 24738168, 11657997288)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_15 : checkProfileCanon true 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_15) (ySt := yStLit)
    (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_88_41.symm)
    (by
      intro i hi
      simp only [mask_g3_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_88_41.symm)
    (by decide +kernel)

private def ivs_g4_1_15 : List AQInterval := [⟨4, 266, 6, 1962314, 2294195, 44281732680, 43097603818, 0⟩, ⟨4, 267, 6, 2294196, 2391980, 0, 0, 0⟩, ⟨4, 267, 5, 2391981, 3044059, 34031258404, 33045054085, 0⟩, ⟨4, 267, 5, 3044060, 3050692, 0, 0, 0⟩, ⟨4, 206, 1, 3050693, 4486000, 390000735652, 389764024394, 0⟩, ⟨4, 206, 1, 4486001, 4550000, 390000735652, 389764024394, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 4)
private def pTbl_g4_1_15 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_87_41, tailRank_87_41)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_15 : Nat → Nat × Nat × Nat × Nat
  | 4 => (427371, 64313249, 24026688, 11417974939)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_15 : checkProfileCanon true 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_15) (ySt := yStLit)
    (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_87_41.symm)
    (by
      intro i hi
      simp only [mask_g4_1_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_87_41.symm)
    (by decide +kernel)

private def ivs_g3_1_16 : List AQInterval := [⟨2, 211, 5, 2097133, 2535408, 10043315605, 9585260531, 0⟩, ⟨8, 273, 5, 2535409, 3444560, 61521129077, 60540665408, 0⟩, ⟨8, 273, 5, 3444561, 3450947, 0, 0, 0⟩, ⟨8, 174, 0, 3450948, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 2) || (i == 8)
private def pTbl_g3_1_16 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_68_30, tailRank_68_30)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_16 : Nat → Nat × Nat × Nat × Nat
  | 2 => (194649, 22065056, 8489381, 2941729934)
  | 8 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_16 : checkProfileCanon true 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_16) (ySt := yStLit)
    (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_68_30.symm
      · exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_194_68_30.symm
      · exact groupStats_268_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_16 : List AQInterval := [⟨8, 279, 6, 2093385, 2678410, 13644818127, 12480207562, 0⟩, ⟨8, 279, 6, 2678411, 2714410, 0, 0, 0⟩, ⟨8, 263, 4, 2714411, 3879014, 92014729484, 91221863180, 0⟩, ⟨8, 263, 4, 3879015, 3888757, 0, 0, 0⟩, ⟨8, 174, 0, 3888758, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419723, 64772319, 22866669, 11862501719)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_16 : checkProfileCanon true 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_16) (ySt := yStLit)
    (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_17 : List AQInterval := [⟨2, 220, 5, 2228204, 2789144, 8426633445, 7968738828, 0⟩, ⟨2, 220, 5, 2789145, 2801312, 0, 0, 0⟩, ⟨2, 197, 3, 2801313, 3808270, 103408573715, 103124075449, 0⟩, ⟨2, 197, 3, 3808271, 3814201, 0, 0, 0⟩, ⟨2, 125, 0, 3814202, 4486000, 0, 0, 0⟩, ⟨2, 125, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 2)
private def pTbl_g3_1_17 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_68_30, tailRank_68_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_17 : Nat → Nat × Nat × Nat × Nat
  | 2 => (193440, 21830510, 8435100, 2896228010)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_17 : checkProfileCanon true 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_17) (ySt := yStLit)
    (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_68_30.symm)
    (by
      intro i hi
      simp only [mask_g3_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_193_68_30.symm)
    (by decide +kernel)

private def ivs_g4_1_17 : List AQInterval := [⟨13, 294, 6, 2224456, 2340318, 73029671574, 72098038026, 0⟩, ⟨8, 263, 5, 2340319, 2891022, 40851296658, 39874935951, 0⟩, ⟨8, 264, 5, 2891023, 2932369, 0, 0, 0⟩, ⟨8, 270, 4, 2932370, 4228169, 60879845386, 60093159358, 0⟩, ⟨8, 270, 4, 4228170, 4233758, 0, 0, 0⟩, ⟨8, 174, 0, 4233759, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 8) || (i == 13)
private def pTbl_g4_1_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | 13 => (baseRank_89_42, tailRank_89_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417874, 64276787, 22763426, 11729699143)
  | 13 => (494328, 80589224, 28492574, 15586384064)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_17 : checkProfileCanon true 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_17) (ySt := yStLit)
    (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_84_42.symm
      · exact rank_eq_89_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_17, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_267_84_42.symm
      · exact groupStats_283_89_42.symm)
    (by decide +kernel)

private def ivs_g3_1_18 : List AQInterval := [⟨2, 224, 5, 2359275, 2858851, 0, 0, 0⟩, ⟨2, 225, 5, 2858852, 2882008, 0, 0, 0⟩, ⟨2, 226, 5, 2882009, 2886029, 0, 0, 0⟩, ⟨2, 199, 3, 2886030, 3914388, 96872477937, 96588628380, 0⟩, ⟨2, 199, 3, 3914389, 3923625, 0, 0, 0⟩, ⟨2, 126, 0, 3923626, 4486000, 0, 0, 0⟩, ⟨2, 126, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 2)
private def pTbl_g3_1_18 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_68_30, tailRank_68_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_18 : Nat → Nat × Nat × Nat × Nat
  | 2 => (192231, 21597173, 8380819, 2851193969)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_18 : checkProfileCanon true 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_18) (ySt := yStLit)
    (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_68_30.symm)
    (by
      intro i hi
      simp only [mask_g3_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_192_68_30.symm)
    (by decide +kernel)

private def ivs_g4_1_18 : List AQInterval := [⟨2, 207, 4, 2355527, 2959820, 30791902901, 30423200185, 0⟩, ⟨2, 207, 4, 2959821, 2969938, 0, 0, 0⟩, ⟨2, 203, 3, 2969939, 4083609, 53149834755, 52870324670, 0⟩, ⟨2, 203, 3, 4083610, 4090322, 0, 0, 0⟩, ⟨2, 127, 0, 4090323, 4486000, 0, 0, 0⟩, ⟨2, 127, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 2)
private def pTbl_g4_1_18 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_18 : Nat → Nat × Nat × Nat × Nat
  | 2 => (187891, 21066763, 8085699, 2779108739)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_18 : checkProfileCanon true 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_18) (ySt := yStLit)
    (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_67_30.symm)
    (by
      intro i hi
      simp only [mask_g4_1_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_192_67_30.symm)
    (by decide +kernel)

private def ivs_g3_1_19 : List AQInterval := [⟨8, 288, 6, 2490346, 3060656, 25502764095, 24335799728, 0⟩, ⟨8, 288, 6, 3060657, 3118522, 0, 0, 0⟩, ⟨8, 288, 5, 3118523, 3119472, 1855168190, 706443486, 0⟩, ⟨8, 272, 4, 3119473, 4356803, 93228547237, 92435439991, 0⟩, ⟨8, 272, 4, 4356804, 4362195, 0, 0, 0⟩, ⟨8, 174, 0, 4362196, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (422862, 64716806, 23295250, 11731217344)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_19 : checkProfileCanon true 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_19) (ySt := yStLit)
    (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_19 : List AQInterval := [⟨2, 212, 4, 2486598, 3179190, 8324988556, 7958515682, 0⟩, ⟨2, 212, 4, 3179191, 3187242, 0, 0, 0⟩, ⟨2, 208, 3, 3187243, 4404934, 23641801641, 23365220227, 0⟩, ⟨2, 208, 3, 4404935, 4409685, 0, 0, 0⟩, ⟨2, 124, 0, 4409686, 4486000, 0, 0, 0⟩, ⟨2, 124, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 2)
private def pTbl_g4_1_19 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_19 : Nat → Nat × Nat × Nat × Nat
  | 2 => (186713, 20840587, 8033526, 2735682947)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_19 : checkProfileCanon true 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_19) (ySt := yStLit)
    (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_67_30.symm)
    (by
      intro i hi
      simp only [mask_g4_1_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_191_67_30.symm)
    (by decide +kernel)

private def ivs_g3_1_2 : List AQInterval := [⟨14, 249, 14, 262139, 355664, 60458816336, 58394900676, 0⟩, ⟨14, 248, 14, 355665, 596249, 1614736891, 0, 0⟩, ⟨14, 249, 14, 596250, 596412, 0, 0, 0⟩, ⟨14, 253, 11, 596413, 953284, 113512186986, 111254954772, 0⟩, ⟨14, 254, 11, 953285, 964952, 0, 0, 0⟩, ⟨14, 189, 0, 964953, 4486000, 0, 0, 0⟩, ⟨14, 189, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 14)
private def pTbl_g3_1_2 : Nat → BTree Nat × BTree Nat
  | 14 => (baseRank_85_39, tailRank_85_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_2 : Nat → Nat × Nat × Nat × Nat
  | 14 => (480340, 81239500, 26461020, 16428996640)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_2 : checkProfileCanon true 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_2) (ySt := yStLit)
    (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_39.symm)
    (by
      intro i hi
      simp only [mask_g3_1_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_297_85_39.symm)
    (by decide +kernel)

private def ivs_g3_1_20 : List AQInterval := [⟨8, 296, 6, 2621417, 3243605, 17285588304, 16120255046, 0⟩, ⟨8, 296, 6, 3243606, 3266908, 0, 0, 0⟩, ⟨8, 247, 3, 3266909, 4486000, 148521030591, 147910598132, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (420970, 64215426, 23188352, 11598351644)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_20 : checkProfileCanon true 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_20) (ySt := yStLit)
    (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_20 : List AQInterval := [⟨8, 279, 5, 2617669, 3333556, 34910974353, 33935792800, 0⟩, ⟨8, 280, 5, 3333557, 3368149, 0, 0, 0⟩, ⟨8, 247, 3, 3368150, 4486000, 63328423216, 62734901489, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412327, 62801285, 22453697, 11337211913)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_20 : checkProfileCanon true 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_20) (ySt := yStLit)
    (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_21 : List AQInterval := [⟨8, 299, 6, 2752488, 3296942, 0, 0, 0⟩, ⟨8, 301, 6, 3296943, 3347244, 0, 0, 0⟩, ⟨8, 301, 5, 3347245, 3351621, 0, 0, 0⟩, ⟨8, 247, 3, 3351622, 4486000, 129014594731, 128408034299, 0⟩, ⟨8, 247, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419078, 63715938, 23081454, 11466486812)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_21 : checkProfileCanon true 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_21) (ySt := yStLit)
    (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_21 : List AQInterval := [⟨8, 286, 5, 2748740, 3562294, 17521200720, 16549471038, 0⟩, ⟨8, 287, 5, 3562295, 3584739, 0, 0, 0⟩, ⟨8, 247, 3, 3584740, 4486000, 15078574036, 14494629905, 0⟩, ⟨8, 266, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410478, 62313149, 22350454, 11208344009)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_21 : checkProfileCanon true 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_21) (ySt := yStLit)
    (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_22 : List AQInterval := [⟨8, 280, 5, 2883559, 3518944, 37707469246, 36731732589, 0⟩, ⟨8, 281, 5, 3518945, 3554513, 0, 0, 0⟩, ⟨8, 246, 3, 3554514, 4486000, 62476753003, 61883400334, 0⟩, ⟨8, 264, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417186, 63218342, 22974556, 11335619064)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_22 : checkProfileCanon true 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_22) (ySt := yStLit)
    (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_22 : List AQInterval := [⟨8, 291, 5, 2879811, 3716216, 0, 0, 0⟩, ⟨8, 292, 5, 3716217, 3746396, 0, 0, 0⟩, ⟨8, 292, 4, 3746397, 3749896, 0, 0, 0⟩, ⟨8, 228, 2, 3749897, 4486000, 224973419112, 224698149237, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 224973419112, 224698149237, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408629, 61826862, 22247211, 11080450528)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_22 : checkProfileCanon true 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_22) (ySt := yStLit)
    (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_23 : List AQInterval := [⟨8, 289, 5, 3014630, 3759738, 49558098312, 48580009305, 0⟩, ⟨8, 289, 5, 3759739, 3807563, 0, 0, 0⟩, ⟨8, 228, 2, 3807564, 4486000, 233683427208, 233409642510, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 233683427208, 233409642510, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (415294, 62722638, 22867658, 11205744616)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_23 : checkProfileCanon true 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_23) (ySt := yStLit)
    (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_23 : List AQInterval := [⟨8, 295, 5, 3010882, 3719455, 0, 0, 0⟩, ⟨8, 296, 5, 3719456, 3736096, 0, 0, 0⟩, ⟨8, 297, 5, 3736097, 3743042, 0, 0, 0⟩, ⟨8, 294, 4, 3743043, 3745412, 45232637018, 44682554215, 0⟩, ⟨8, 248, 3, 3745413, 4486000, 0, 0, 0⟩, ⟨8, 264, 3, 4486001, 4550000, 33699125632, 33345312086, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (406780, 61342424, 22143968, 10953527772)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_23 : checkProfileCanon true 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_23) (ySt := yStLit)
    (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_24 : List AQInterval := [⟨8, 294, 5, 3145701, 3992502, 10095122145, 9124866539, 0⟩, ⟨8, 294, 5, 3992503, 4011668, 0, 0, 0⟩, ⟨8, 227, 2, 4011669, 4486000, 212563439352, 212298668142, 0⟩, ⟨8, 227, 2, 4486001, 4550000, 212563439352, 212298668142, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (413402, 62228826, 22760760, 11076859684)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_24 : checkProfileCanon true 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_24) (ySt := yStLit)
    (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_24 : List AQInterval := [⟨2, 206, 3, 3141953, 4041373, 53881032698, 53601450041, 0⟩, ⟨2, 206, 3, 4041374, 4067183, 0, 0, 0⟩, ⟨2, 182, 2, 4067184, 4486000, 0, 0, 0⟩, ⟨2, 182, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 2)
private def pTbl_g4_1_24 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_30, tailRank_67_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_24 : Nat → Nat × Nat × Nat × Nat
  | 2 => (180823, 19727377, 7772661, 2525274477)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_24 : checkProfileCanon true 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_24) (ySt := yStLit)
    (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_67_30.symm)
    (by
      intro i hi
      simp only [mask_g4_1_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_186_67_30.symm)
    (by decide +kernel)

private def ivs_g3_1_25 : List AQInterval := [⟨8, 301, 5, 3276772, 4155411, 14800159243, 13828969688, 0⟩, ⟨8, 301, 5, 4155412, 4170490, 0, 0, 0⟩, ⟨8, 228, 2, 4170491, 4486000, 197955443400, 197695178934, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 197955443400, 197695178934, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (411510, 61736906, 22653862, 10948960484)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_25 : checkProfileCanon true 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_25) (ySt := yStLit)
    (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_25 : List AQInterval := [⟨2, 206, 3, 3273024, 4105666, 18066012684, 17789984668, 0⟩, ⟨8, 231, 2, 4105667, 4486000, 199787423160, 199518759762, 0⟩, ⟨8, 231, 2, 4486001, 4550000, 199787423160, 199518759762, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 2) || (i == 8)
private def pTbl_g4_1_25 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_67_30, tailRank_67_30)
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_25 : Nat → Nat × Nat × Nat × Nat
  | 2 => (179645, 19508269, 7720488, 2484520389)
  | 8 => (403082, 60379095, 21937482, 10702579643)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_25 : checkProfileCanon true 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_25) (ySt := yStLit)
    (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_67_30.symm
      · exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_25, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_185_67_30.symm
      · exact groupStats_259_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_26 : List AQInterval := [⟨8, 305, 5, 3407843, 4268804, 0, 0, 0⟩, ⟨8, 306, 5, 4268805, 4298986, 0, 0, 0⟩, ⟨8, 306, 4, 4298987, 4302077, 0, 0, 0⟩, ⟨8, 229, 2, 4302078, 4486000, 183347447448, 183091689726, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 183347447448, 183091689726, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (409618, 61246878, 22546964, 10822043232)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_26 : checkProfileCanon true 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_26) (ySt := yStLit)
    (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_26 : List AQInterval := [⟨8, 280, 4, 3404095, 4374205, 37663171233, 36881093715, 0⟩, ⟨8, 281, 4, 4374206, 4410033, 0, 0, 0⟩, ⟨8, 229, 2, 4410034, 4486000, 159611447448, 159360401322, 0⟩, ⟨8, 229, 2, 4486001, 4550000, 159611447448, 159360401322, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (401233, 59900204, 21834239, 10578546874)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_26 : checkProfileCanon true 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_26) (ySt := yStLit)
    (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_27 : List AQInterval := [⟨8, 277, 4, 3538914, 4343551, 64730033791, 63942583500, 0⟩, ⟨8, 277, 4, 4343552, 4380536, 0, 0, 0⟩, ⟨8, 230, 2, 4380537, 4486000, 186603443400, 186345432306, 0⟩, ⟨8, 230, 2, 4486001, 4550000, 186603443400, 186345432306, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (407726, 60758742, 22440066, 10696104144)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_27 : checkProfileCanon true 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_27) (ySt := yStLit)
    (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_27 : List AQInterval := [⟨8, 282, 4, 3535166, 4486000, 13103187020, 12325984658, 0⟩, ⟨8, 292, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (399384, 59423162, 21730996, 10455470038)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_27 : checkProfileCanon true 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_27) (ySt := yStLit)
    (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_28 : List AQInterval := [⟨8, 279, 4, 3669985, 4486000, 27153288780, 26373297473, 0⟩, ⟨8, 279, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (405834, 60272498, 22333168, 10571139436)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_28 : checkProfileCanon true 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_28) (ySt := yStLit)
    (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_28 : List AQInterval := [⟨8, 283, 4, 3666237, 4486000, 0, 0, 0⟩, ⟨8, 292, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (397535, 58947969, 21627753, 10333345437)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_28 : checkProfileCanon true 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_28) (ySt := yStLit)
    (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_29 : List AQInterval := [⟨8, 279, 4, 3801056, 4486000, 0, 0, 0⟩, ⟨8, 290, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_29 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_29 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_29 : Nat → Nat × Nat × Nat × Nat
  | 8 => (403942, 59788146, 22226270, 10447145324)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_29 : checkProfileCanon true 29 3 1 ivs_g3_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_29) (ySt := yStLit)
    (pSt := pSt_g3_1_29) (mask := mask_g3_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_255_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_29 : List AQInterval := [⟨8, 284, 4, 3797308, 4486000, 0, 0, 0⟩, ⟨8, 292, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_29 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_29 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_29 : Nat → Nat × Nat × Nat × Nat
  | 8 => (395686, 58474625, 21524510, 10212169373)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_29 : checkProfileCanon true 29 4 1 ivs_g4_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_29) (ySt := yStLit)
    (pSt := pSt_g4_1_29) (mask := mask_g4_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_255_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_3 : List AQInterval := [⟨14, 256, 13, 393210, 744609, 42366399367, 39707870894, 0⟩, ⟨14, 257, 13, 744610, 754431, 0, 0, 0⟩, ⟨14, 265, 11, 754432, 1147026, 39129636053, 36879786307, 0⟩, ⟨14, 265, 11, 1147027, 1148638, 0, 0, 0⟩, ⟨14, 188, 0, 1148639, 4486000, 0, 0, 0⟩, ⟨14, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 14)
private def pTbl_g3_1_3 : Nat → BTree Nat × BTree Nat
  | 14 => (baseRank_85_39, tailRank_85_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_3 : Nat → Nat × Nat × Nat × Nat
  | 14 => (478460, 80681140, 26355120, 16263163720)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_3 : checkProfileCanon true 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_3) (ySt := yStLit)
    (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_39.symm)
    (by
      intro i hi
      simp only [mask_g3_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_296_85_39.symm)
    (by decide +kernel)

private def ivs_g4_1_3 : List AQInterval := [⟨8, 240, 10, 389462, 880364, 5330312687, 3392751171, 0⟩, ⟨8, 240, 10, 880365, 890810, 0, 0, 0⟩, ⟨8, 248, 8, 890811, 1502183, 24345020400, 22790985155, 0⟩, ⟨8, 248, 8, 1502184, 1504361, 0, 0, 0⟩, ⟨8, 174, 0, 1504362, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_3 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_3 : Nat → Nat × Nat × Nat × Nat
  | 8 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_3 : checkProfileCanon true 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_3) (ySt := yStLit)
    (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_281_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_30 : List AQInterval := [⟨8, 280, 4, 3932127, 4486000, 0, 0, 0⟩, ⟨8, 290, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (402050, 59305686, 22119372, 10324118024)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_30 : checkProfileCanon true 30 3 1 ivs_g3_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_30) (ySt := yStLit)
    (pSt := pSt_g3_1_30) (mask := mask_g3_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_30 : List AQInterval := [⟨8, 285, 4, 3928379, 4486000, 0, 0, 0⟩, ⟨8, 294, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (393837, 58003130, 21421267, 10091938148)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_30 : checkProfileCanon true 30 4 1 ivs_g4_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_30) (ySt := yStLit)
    (pSt := pSt_g4_1_30) (mask := mask_g4_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_31 : List AQInterval := [⟨8, 281, 4, 4063198, 4486000, 0, 0, 0⟩, ⟨8, 290, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (400158, 58825118, 22012474, 10202053752)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_31 : checkProfileCanon true 31 3 1 ivs_g3_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_31) (ySt := yStLit)
    (pSt := pSt_g3_1_31) (mask := mask_g3_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_31 : List AQInterval := [⟨8, 287, 4, 4059450, 4486000, 0, 0, 0⟩, ⟨8, 294, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (391988, 57533484, 21318024, 9972648064)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_31 : checkProfileCanon true 31 4 1 ivs_g4_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_31) (ySt := yStLit)
    (pSt := pSt_g4_1_31) (mask := mask_g4_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_32 : List AQInterval := [⟨8, 283, 4, 4194269, 4486000, 0, 0, 0⟩, ⟨8, 290, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (398266, 58346442, 21905576, 10080948724)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_32 : checkProfileCanon true 32 3 1 ivs_g3_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_32) (ySt := yStLit)
    (pSt := pSt_g3_1_32) (mask := mask_g3_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_32 : List AQInterval := [⟨8, 290, 4, 4190521, 4486000, 0, 0, 0⟩, ⟨8, 300, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (390139, 57065687, 21214781, 9854295423)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_32 : checkProfileCanon true 32 4 1 ivs_g4_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_32) (ySt := yStLit)
    (pSt := pSt_g4_1_32) (mask := mask_g4_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_4 : List AQInterval := [⟨24, 361, 17, 524281, 873817, 213409485738, 204276634224, 0⟩, ⟨24, 361, 17, 873818, 897489, 0, 0, 0⟩, ⟨8, 257, 10, 897490, 1350815, 14637366598, 12697957633, 0⟩, ⟨8, 257, 10, 1350816, 1352262, 0, 0, 0⟩, ⟨3, 188, 0, 1352263, 4486000, 0, 0, 0⟩, ⟨3, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 3) || (i == 8) || (i == 24)
private def pTbl_g3_1_4 : Nat → BTree Nat × BTree Nat
  | 3 => (baseRank_75_41, tailRank_75_41)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 24 => (baseRank_119_56, tailRank_119_56)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_4 : Nat → Nat × Nat × Nat × Nat
  | 3 => (346047, 53021761, 16878745, 9738930149)
  | 8 => (451242, 72464546, 24898720, 13846880124)
  | 24 => (1278624, 298401536, 98832300, 83120143904)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_4 : checkProfileCanon true 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_4) (ySt := yStLit)
    (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_75_41.symm
      · exact rank_eq_85_42.symm
      · exact rank_eq_119_56.symm)
    (by
      intro i hi
      simp only [mask_g3_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_270_75_41.symm
      · exact groupStats_280_85_42.symm
      · exact groupStats_409_119_56.symm)
    (by decide +kernel)

private def ivs_g4_1_4 : List AQInterval := [⟨13, 255, 10, 520533, 533236, 155275879506, 153624631848, 0⟩, ⟨13, 254, 10, 533237, 533699, 153787900974, 152145323796, 0⟩, ⟨13, 255, 11, 533700, 564996, 0, 0, 0⟩, ⟨13, 255, 10, 564997, 952348, 51012097309, 49457665644, 0⟩, ⟨13, 260, 8, 952349, 1469372, 142813877714, 140985895735, 0⟩, ⟨13, 260, 8, 1469373, 1472581, 0, 0, 0⟩, ⟨13, 190, 0, 1472582, 4486000, 0, 0, 0⟩, ⟨13, 190, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_1_4 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_42, tailRank_89_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_4 : Nat → Nat × Nat × Nat × Nat
  | 13 => (521160, 88370504, 30077898, 17843330912)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_4 : checkProfileCanon true 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_4) (ySt := yStLit)
    (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_4, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_296_89_42.symm)
    (by decide +kernel)

private def ivs_g3_1_5 : List AQInterval := [⟨24, 368, 16, 655352, 708467, 457227107468, 451088345299, 0⟩, ⟨24, 367, 16, 708468, 984233, 319625940531, 311023061474, 0⟩, ⟨24, 368, 16, 984234, 994471, 0, 0, 0⟩, ⟨8, 255, 9, 994472, 1442306, 76161109642, 74403138559, 0⟩, ⟨8, 255, 9, 1442307, 1445949, 0, 0, 0⟩, ⟨3, 188, 0, 1445950, 4486000, 0, 0, 0⟩, ⟨3, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_5 (i : Nat) : Bool := (i == 3) || (i == 8) || (i == 24)
private def pTbl_g3_1_5 : Nat → BTree Nat × BTree Nat
  | 3 => (baseRank_75_41, tailRank_75_41)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 24 => (baseRank_119_56, tailRank_119_56)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_5 : Nat → Nat × Nat × Nat × Nat
  | 3 => (344565, 52621621, 16804892, 9630892349)
  | 8 => (449350, 71934786, 24791822, 13698547324)
  | 24 => (1274976, 296909504, 98543956, 82509902816)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_5 : checkProfileCanon true 5 3 1 ivs_g3_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_5) (ySt := yStLit)
    (pSt := pSt_g3_1_5) (mask := mask_g3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_75_41.symm
      · exact rank_eq_85_42.symm
      · exact rank_eq_119_56.symm)
    (by
      intro i hi
      simp only [mask_g3_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_269_75_41.symm
      · exact groupStats_279_85_42.symm
      · exact groupStats_408_119_56.symm)
    (by decide +kernel)

private def ivs_g4_1_5 : List AQInterval := [⟨8, 248, 9, 651604, 1129508, 20382708419, 18635809348, 0⟩, ⟨8, 248, 9, 1129509, 1157513, 0, 0, 0⟩, ⟨8, 252, 7, 1157514, 1828743, 52664953496, 51298947089, 0⟩, ⟨8, 252, 7, 1828744, 1833721, 0, 0, 0⟩, ⟨8, 174, 0, 1833722, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_5 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_5 : Nat → Nat × Nat × Nat × Nat
  | 8 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_5 : checkProfileCanon true 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_5) (ySt := yStLit)
    (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_5, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_279_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_6 : List AQInterval := [⟨23, 337, 14, 786423, 800968, 123171916321, 119359672211, 0⟩, ⟨23, 336, 14, 800969, 1124632, 110480204427, 105011053396, 0⟩, ⟨23, 337, 14, 1124633, 1141956, 0, 0, 0⟩, ⟨8, 264, 9, 1141957, 1633015, 29937698381, 28188902645, 0⟩, ⟨8, 264, 9, 1633016, 1635786, 0, 0, 0⟩, ⟨3, 188, 0, 1635787, 4486000, 0, 0, 0⟩, ⟨3, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_6 (i : Nat) : Bool := (i == 3) || (i == 8) || (i == 23)
private def pTbl_g3_1_6 : Nat → BTree Nat × BTree Nat
  | 3 => (baseRank_75_41, tailRank_75_41)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 23 => (baseRank_107_50, tailRank_107_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_6 : Nat → Nat × Nat × Nat × Nat
  | 3 => (343083, 52222963, 16731039, 9523653347)
  | 8 => (447458, 71406918, 24684924, 13551272152)
  | 23 => (918459, 190534147, 63767102, 47132878981)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_6 : checkProfileCanon true 6 3 1 ivs_g3_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_6) (ySt := yStLit)
    (pSt := pSt_g3_1_6) (mask := mask_g3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_75_41.symm
      · exact rank_eq_85_42.symm
      · exact rank_eq_107_50.symm)
    (by
      intro i hi
      simp only [mask_g3_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_268_75_41.symm
      · exact groupStats_278_85_42.symm
      · exact groupStats_363_107_50.symm)
    (by decide +kernel)

private def ivs_g4_1_6 : List AQInterval := [⟨14, 265, 9, 782675, 933389, 32251371264, 30410561664, 0⟩, ⟨8, 247, 8, 933390, 1384183, 25463508114, 23909250849, 0⟩, ⟨8, 248, 8, 1384184, 1407117, 0, 0, 0⟩, ⟨8, 226, 4, 1407118, 2236381, 231385823352, 230565291887, 0⟩, ⟨8, 226, 4, 2236382, 2267656, 0, 0, 0⟩, ⟨8, 174, 0, 2267657, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 8) || (i == 14)
private def pTbl_g4_1_6 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | 14 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_6 : Nat → Nat × Nat × Nat × Nat
  | 8 => (438213, 69829334, 23899099, 13245747864)
  | 14 => (463680, 77381660, 25260520, 15439244500)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_6 : checkProfileCanon true 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_6) (ySt := yStLit)
    (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_84_42.symm
      · exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g4_1_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_278_84_42.symm
      · exact groupStats_293_84_39.symm)
    (by decide +kernel)

private def ivs_g3_1_7 : List AQInterval := [⟨36, 383, 15, 917494, 1268104, 2319541515, 0, 0⟩, ⟨24, 387, 15, 1268105, 1292025, 0, 0, 0⟩, ⟨8, 263, 8, 1292026, 1834521, 62063636791, 60502114400, 0⟩, ⟨8, 263, 8, 1834522, 1837296, 0, 0, 0⟩, ⟨4, 188, 0, 1837297, 4486000, 0, 0, 0⟩, ⟨4, 188, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g3_1_7 (i : Nat) : Bool := (i == 4) || (i == 8) || (i == 24) || (i == 36)
private def pTbl_g3_1_7 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_88_41, tailRank_88_41)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 24 => (baseRank_119_56, tailRank_119_56)
  | 36 => (baseRank_120_56, tailRank_120_56)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_7 : Nat → Nat × Nat × Nat × Nat
  | 4 => (451584, 69879768, 25679696, 12777885288)
  | 8 => (445566, 70880942, 24578026, 13405050824)
  | 24 => (1267680, 293936384, 97967268, 81298354592)
  | 36 => (1285635, 298399465, 100121868, 82558634795)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_7 : checkProfileCanon true 7 3 1 ivs_g3_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_7) (ySt := yStLit)
    (pSt := pSt_g3_1_7) (mask := mask_g3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact rank_eq_88_41.symm
      · exact rank_eq_85_42.symm
      · exact rank_eq_119_56.symm
      · exact rank_eq_120_56.symm)
    (by
      intro i hi
      simp only [mask_g3_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact groupStats_267_88_41.symm
      · exact groupStats_277_85_42.symm
      · exact groupStats_406_119_56.symm
      · exact groupStats_406_120_56.symm)
    (by decide +kernel)

private def ivs_g4_1_7 : List AQInterval := [⟨13, 273, 9, 913746, 1397328, 27638068575, 25594791832, 0⟩, ⟨13, 274, 9, 1397329, 1411789, 0, 0, 0⟩, ⟨13, 273, 7, 1411790, 2053153, 89615934253, 88019958132, 0⟩, ⟨13, 273, 7, 2053154, 2055912, 0, 0, 0⟩, ⟨13, 187, 0, 2055913, 4486000, 0, 0, 0⟩, ⟨13, 187, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 13)
private def pTbl_g4_1_7 : Nat → BTree Nat × BTree Nat
  | 13 => (baseRank_89_42, tailRank_89_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_7 : Nat → Nat × Nat × Nat × Nat
  | 13 => (514968, 86543864, 29712054, 17304467984)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_7 : checkProfileCanon true 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_7) (ySt := yStLit)
    (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_89_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_7, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_293_89_42.symm)
    (by decide +kernel)

private def ivs_g3_1_8 : List AQInterval := [⟨35, 506, 19, 1048565, 1084999, 233394191496, 209635956756, 0⟩, ⟨33, 462, 17, 1085000, 1106010, 0, 0, 0⟩, ⟨29, 476, 18, 1106011, 1416821, 97392598135, 75868918462, 0⟩, ⟨29, 478, 18, 1416822, 1437169, 0, 0, 0⟩, ⟨8, 270, 8, 1437170, 2005746, 15646411030, 14094102459, 0⟩, ⟨8, 271, 8, 2005747, 2018704, 0, 0, 0⟩, ⟨10, 222, 2, 2018705, 4550000, 0, 0, 0⟩]
private def mask_g3_1_8 (i : Nat) : Bool := (i == 8) || (i == 10) || (i == 29) || (i == 33) || (i == 35)
private def pTbl_g3_1_8 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 10 => (baseRank_105_48, tailRank_105_48)
  | 29 => (baseRank_165_81, tailRank_165_81)
  | 33 => (baseRank_148_73, tailRank_148_73)
  | 35 => (baseRank_161_80, tailRank_161_80)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_8 : Nat → Nat × Nat × Nat × Nat
  | 8 => (443674, 70356858, 24471128, 13259879556)
  | 10 => (680659, 116220748, 46011343, 23260655936)
  | 29 => (2861185, 817824950, 306107722, 275597445310)
  | 33 => (2311464, 642262206, 222391497, 212076848714)
  | 35 => (2992221, 909699390, 313314210, 328825438650)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_8 : checkProfileCanon true 8 3 1 ivs_g3_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_8) (ySt := yStLit)
    (pSt := pSt_g3_1_8) (mask := mask_g3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact rank_eq_85_42.symm
      · exact rank_eq_105_48.symm
      · exact rank_eq_165_81.symm
      · exact rank_eq_148_73.symm
      · exact rank_eq_161_80.symm)
    (by
      intro i hi
      simp only [mask_g3_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact groupStats_276_85_42.symm
      · exact groupStats_291_105_48.symm
      · exact groupStats_492_165_81.symm
      · exact groupStats_484_148_73.symm
      · exact groupStats_530_161_80.symm)
    (by decide +kernel)

private def ivs_g4_1_8 : List AQInterval := [⟨3, 245, 7, 1044817, 1047830, 37686119114, 36931926304, 0⟩, ⟨3, 244, 7, 1047831, 1066827, 36944130156, 36194468307, 0⟩, ⟨3, 243, 7, 1066828, 1340328, 22194049480, 21140293036, 0⟩, ⟨3, 250, 7, 1340329, 1554915, 0, 0, 0⟩, ⟨8, 257, 6, 1554916, 2326422, 52312674009, 51140387874, 0⟩, ⟨8, 257, 6, 2326423, 2329403, 0, 0, 0⟩, ⟨8, 174, 0, 2329404, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 3) || (i == 8)
private def pTbl_g4_1_8 : Nat → BTree Nat × BTree Nat
  | 3 => (baseRank_74_41, tailRank_74_41)
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_8 : Nat → Nat × Nat × Nat × Nat
  | 3 => (332120, 50142539, 15983408, 9074293467)
  | 8 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_8 : checkProfileCanon true 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_8) (ySt := yStLit)
    (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_74_41.symm
      · exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_266_74_41.symm
      · exact groupStats_276_84_42.symm)
    (by decide +kernel)

private def ivs_g3_1_9 : List AQInterval := [⟨33, 477, 17, 1179636, 1252495, 84289030674, 72783058368, 0⟩, ⟨29, 478, 17, 1252496, 1499319, 653334370183, 632972164811, 0⟩, ⟨8, 274, 8, 1499320, 2049903, 30686555842, 29131261802, 0⟩, ⟨8, 274, 8, 2049904, 2053854, 0, 0, 0⟩, ⟨4, 188, 0, 2053855, 4550000, 536256000000, 536149553184, 0⟩]
private def mask_g3_1_9 (i : Nat) : Bool := (i == 4) || (i == 8) || (i == 29) || (i == 33)
private def pTbl_g3_1_9 : Nat → BTree Nat × BTree Nat
  | 4 => (baseRank_88_41, tailRank_88_41)
  | 8 => (baseRank_85_42, tailRank_85_42)
  | 29 => (baseRank_165_81, tailRank_165_81)
  | 33 => (baseRank_148_73, tailRank_148_73)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_9 : Nat → Nat × Nat × Nat × Nat
  | 4 => (447552, 68805240, 25444314, 12491522568)
  | 8 => (441782, 69834666, 24364230, 13115754564)
  | 29 => (2854215, 814395710, 305342293, 273910259230)
  | 33 => (2305840, 639540190, 221837570, 210759392970)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_9 : checkProfileCanon true 9 3 1 ivs_g3_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_9) (ySt := yStLit)
    (pSt := pSt_g3_1_9) (mask := mask_g3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact rank_eq_88_41.symm
      · exact rank_eq_85_42.symm
      · exact rank_eq_165_81.symm
      · exact rank_eq_148_73.symm)
    (by
      intro i hi
      simp only [mask_g3_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact groupStats_265_88_41.symm
      · exact groupStats_275_85_42.symm
      · exact groupStats_491_165_81.symm
      · exact groupStats_483_148_73.symm)
    (by decide +kernel)

private def ivs_g4_1_9 : List AQInterval := [⟨14, 276, 8, 1175888, 1630390, 33985377152, 32348574191, 0⟩, ⟨14, 276, 8, 1630391, 1659482, 0, 0, 0⟩, ⟨14, 270, 6, 1659483, 2331270, 137415674539, 136176963599, 0⟩, ⟨14, 271, 6, 2331271, 2337738, 0, 0, 0⟩, ⟨14, 189, 0, 2337739, 4486000, 0, 0, 0⟩, ⟨14, 189, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 14)
private def pTbl_g4_1_9 : Nat → BTree Nat × BTree Nat
  | 14 => (baseRank_84_39, tailRank_84_39)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_9 : Nat → Nat × Nat × Nat × Nat
  | 14 => (458160, 75769820, 24953020, 14968583540)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_9 : checkProfileCanon true 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_9) (ySt := yStLit)
    (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_39.symm)
    (by
      intro i hi
      simp only [mask_g4_1_9, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_290_84_39.symm)
    (by decide +kernel)

private def ivs_g3_1_33 : List AQInterval := [⟨8, 292, 4, 4325340, 4550000, 0, 0, 0⟩]
private def mask_g3_1_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g3_1_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_85_42, tailRank_85_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g3_1_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (396374, 57869658, 21798678, 9960799156)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g3_1_33 : checkProfileCanon true 33 3 1 ivs_g3_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1_33) (ySt := yStLit)
    (pSt := pSt_g3_1_33) (mask := mask_g3_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g3_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_85_42.symm)
    (by
      intro i hi
      simp only [mask_g3_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_85_42.symm)
    (by decide +kernel)

private def ivs_g4_1_33 : List AQInterval := [⟨8, 264, 3, 4321592, 4550000, 56435107416, 56069549022, 0⟩]
private def mask_g4_1_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g4_1_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_84_42, tailRank_84_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g4_1_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (388290, 56599739, 21111538, 9736876527)
  | _ => (0, 0, 0, 0)
theorem standard_H1_g4_1_33 : checkProfileCanon true 33 4 1 ivs_g4_1_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1_33) (ySt := yStLit)
    (pSt := pSt_g4_1_33) (mask := mask_g4_1_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g4_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_84_42.symm)
    (by
      intro i hi
      simp only [mask_g4_1_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_84_42.symm)
    (by decide +kernel)

theorem groupHi_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, standard_H1_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, standard_H1_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, standard_H1_g3_1_4⟩
  | 5 => exact ⟨ivs_g3_1_5, standard_H1_g3_1_5⟩
  | 6 => exact ⟨ivs_g3_1_6, standard_H1_g3_1_6⟩
  | 7 => exact ⟨ivs_g3_1_7, standard_H1_g3_1_7⟩
  | 8 => exact ⟨ivs_g3_1_8, standard_H1_g3_1_8⟩
  | 9 => exact ⟨ivs_g3_1_9, standard_H1_g3_1_9⟩
  | 10 => exact ⟨ivs_g3_1_10, standard_H1_g3_1_10⟩
  | 11 => exact ⟨ivs_g3_1_11, standard_H1_g3_1_11⟩
  | 12 => exact ⟨ivs_g3_1_12, standard_H1_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, standard_H1_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, standard_H1_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, standard_H1_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, standard_H1_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, standard_H1_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, standard_H1_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, standard_H1_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, standard_H1_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, standard_H1_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, standard_H1_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, standard_H1_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, standard_H1_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, standard_H1_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, standard_H1_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, standard_H1_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, standard_H1_g3_1_28⟩
  | 29 => exact ⟨ivs_g3_1_29, standard_H1_g3_1_29⟩
  | 30 => exact ⟨ivs_g3_1_30, standard_H1_g3_1_30⟩
  | 31 => exact ⟨ivs_g3_1_31, standard_H1_g3_1_31⟩
  | 32 => exact ⟨ivs_g3_1_32, standard_H1_g3_1_32⟩
  | 33 => exact ⟨ivs_g3_1_33, standard_H1_g3_1_33⟩
  | _ + 34 => omega

theorem groupHi_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g4_1_3, standard_H1_g4_1_3⟩
  | 4 => exact ⟨ivs_g4_1_4, standard_H1_g4_1_4⟩
  | 5 => exact ⟨ivs_g4_1_5, standard_H1_g4_1_5⟩
  | 6 => exact ⟨ivs_g4_1_6, standard_H1_g4_1_6⟩
  | 7 => exact ⟨ivs_g4_1_7, standard_H1_g4_1_7⟩
  | 8 => exact ⟨ivs_g4_1_8, standard_H1_g4_1_8⟩
  | 9 => exact ⟨ivs_g4_1_9, standard_H1_g4_1_9⟩
  | 10 => exact ⟨ivs_g4_1_10, standard_H1_g4_1_10⟩
  | 11 => exact ⟨ivs_g4_1_11, standard_H1_g4_1_11⟩
  | 12 => exact ⟨ivs_g4_1_12, standard_H1_g4_1_12⟩
  | 13 => exact ⟨ivs_g4_1_13, standard_H1_g4_1_13⟩
  | 14 => exact ⟨ivs_g4_1_14, standard_H1_g4_1_14⟩
  | 15 => exact ⟨ivs_g4_1_15, standard_H1_g4_1_15⟩
  | 16 => exact ⟨ivs_g4_1_16, standard_H1_g4_1_16⟩
  | 17 => exact ⟨ivs_g4_1_17, standard_H1_g4_1_17⟩
  | 18 => exact ⟨ivs_g4_1_18, standard_H1_g4_1_18⟩
  | 19 => exact ⟨ivs_g4_1_19, standard_H1_g4_1_19⟩
  | 20 => exact ⟨ivs_g4_1_20, standard_H1_g4_1_20⟩
  | 21 => exact ⟨ivs_g4_1_21, standard_H1_g4_1_21⟩
  | 22 => exact ⟨ivs_g4_1_22, standard_H1_g4_1_22⟩
  | 23 => exact ⟨ivs_g4_1_23, standard_H1_g4_1_23⟩
  | 24 => exact ⟨ivs_g4_1_24, standard_H1_g4_1_24⟩
  | 25 => exact ⟨ivs_g4_1_25, standard_H1_g4_1_25⟩
  | 26 => exact ⟨ivs_g4_1_26, standard_H1_g4_1_26⟩
  | 27 => exact ⟨ivs_g4_1_27, standard_H1_g4_1_27⟩
  | 28 => exact ⟨ivs_g4_1_28, standard_H1_g4_1_28⟩
  | 29 => exact ⟨ivs_g4_1_29, standard_H1_g4_1_29⟩
  | 30 => exact ⟨ivs_g4_1_30, standard_H1_g4_1_30⟩
  | 31 => exact ⟨ivs_g4_1_31, standard_H1_g4_1_31⟩
  | 32 => exact ⟨ivs_g4_1_32, standard_H1_g4_1_32⟩
  | 33 => exact ⟨ivs_g4_1_33, standard_H1_g4_1_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
