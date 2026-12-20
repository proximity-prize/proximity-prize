import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank10
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g2_1_c_10 : List AQInterval := [⟨9, 299, 12, 1314455, 1477600, 0, 0, 0⟩, ⟨9, 299, 10, 1477601, 1561936, 169682518635, 166959615757, 0⟩, ⟨12, 308, 10, 1561937, 1990283, 51694959134, 49055526311, 0⟩, ⟨12, 308, 10, 1990284, 1994781, 0, 0, 0⟩, ⟨12, 199, 0, 1994782, 4486000, 1384996000000, 1384858539147, 0⟩, ⟨12, 199, 0, 4486001, 4550000, 1384996000000, 1384858539147, 0⟩]
private def mask_g2_1_c_10 (i : Nat) : Bool := (i == 9) || (i == 12)
private def pTbl_g2_1_c_10 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_102_48, tailRank_102_48)
  | 12 => (baseRank_98_46, tailRank_98_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_10 : Nat → Nat × Nat × Nat × Nat
  | 9 => (652190, 111241515, 42952910, 22303709505)
  | 12 => (615277, 105307025, 38986594, 21279922993)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_10 : checkProfileCanon true 10 2 1 ivs_g2_1_c_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_10) (ySt := yStLit)
    (pSt := pSt_g2_1_c_10) (mask := mask_g2_1_c_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_102_48.symm
      · exact rank_eq_98_46.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_10, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_292_102_48.symm
      · exact groupStats_295_98_46.symm)
    (by decide +kernel)

private def ivs_g2_1_c_11 : List AQInterval := [⟨9, 310, 11, 1445526, 1821199, 37494808749, 34421959022, 0⟩, ⟨9, 311, 11, 1821200, 1836775, 0, 0, 0⟩, ⟨9, 302, 8, 1836776, 2445378, 294711477971, 292450134499, 0⟩, ⟨9, 302, 8, 2445379, 2448216, 0, 0, 0⟩, ⟨9, 187, 0, 2448217, 4486000, 0, 0, 0⟩, ⟨9, 187, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_11 (i : Nat) : Bool := (i == 9)
private def pTbl_g2_1_c_11 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_102_48, tailRank_102_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_11 : Nat → Nat × Nat × Nat × Nat
  | 9 => (649495, 110454575, 42770385, 22073923025)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_11 : checkProfileCanon true 11 2 1 ivs_g2_1_c_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_11) (ySt := yStLit)
    (pSt := pSt_g2_1_c_11) (mask := mask_g2_1_c_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_102_48.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_11, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_291_102_48.symm)
    (by decide +kernel)

private def ivs_g2_1_c_12 : List AQInterval := [⟨2, 214, 7, 1576597, 1849167, 43748481908, 43104258288, 0⟩, ⟨2, 215, 7, 1849168, 1870636, 0, 0, 0⟩, ⟨2, 217, 6, 1870637, 2381241, 29367739082, 28816354404, 0⟩, ⟨2, 217, 6, 2381242, 2385311, 0, 0, 0⟩, ⟨2, 137, 0, 2385312, 4486000, 443920000000, 443875940940, 0⟩, ⟨2, 137, 0, 4486001, 4550000, 443920000000, 443875940940, 0⟩]
private def mask_g2_1_c_12 (i : Nat) : Bool := (i == 2)
private def pTbl_g2_1_c_12 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_69_30, tailRank_69_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_12 : Nat → Nat × Nat × Nat × Nat
  | 2 => (203980, 23580460, 9016660, 3207570000)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_12 : checkProfileCanon true 12 2 1 ivs_g2_1_c_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_12) (ySt := yStLit)
    (pSt := pSt_g2_1_c_12) (mask := mask_g2_1_c_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_69_30.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_12, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_198_69_30.symm)
    (by decide +kernel)

private def ivs_g2_1_c_13 : List AQInterval := [⟨2, 223, 7, 1707668, 2073051, 9448673788, 8807854423, 0⟩, ⟨2, 224, 7, 2073052, 2083152, 0, 0, 0⟩, ⟨2, 211, 5, 2083153, 2715492, 56074960046, 55612336332, 0⟩, ⟨2, 211, 5, 2715493, 2717950, 0, 0, 0⟩, ⟨2, 132, 0, 2717951, 4486000, 0, 0, 0⟩, ⟨2, 132, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_13 (i : Nat) : Bool := (i == 2)
private def pTbl_g2_1_c_13 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_69_30, tailRank_69_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_13 : Nat → Nat × Nat × Nat × Nat
  | 2 => (202740, 23334940, 8960240, 3158957040)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_13 : checkProfileCanon true 13 2 1 ivs_g2_1_c_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_13) (ySt := yStLit)
    (pSt := pSt_g2_1_c_13) (mask := mask_g2_1_c_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_69_30.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_13, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_197_69_30.symm)
    (by decide +kernel)

private def ivs_g2_1_c_14 : List AQInterval := [⟨2, 215, 6, 1838739, 2255327, 42154110528, 41601456803, 0⟩, ⟨2, 216, 6, 2255328, 2278893, 0, 0, 0⟩, ⟨2, 201, 4, 2278894, 2995108, 115344125814, 114967031290, 0⟩, ⟨2, 201, 4, 2995109, 2998788, 0, 0, 0⟩, ⟨2, 128, 0, 2998789, 4486000, 0, 0, 0⟩, ⟨2, 128, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_14 (i : Nat) : Bool := (i == 2)
private def pTbl_g2_1_c_14 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_69_30, tailRank_69_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_14 : Nat → Nat × Nat × Nat × Nat
  | 2 => (201500, 23090660, 8903820, 3110833880)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_14 : checkProfileCanon true 14 2 1 ivs_g2_1_c_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_14) (ySt := yStLit)
    (pSt := pSt_g2_1_c_14) (mask := mask_g2_1_c_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_69_30.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_14, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_196_69_30.symm)
    (by decide +kernel)

private def ivs_g2_1_c_15 : List AQInterval := [⟨2, 222, 6, 1969810, 2462814, 12085942185, 11536272726, 0⟩, ⟨2, 222, 6, 2462815, 2466359, 0, 0, 0⟩, ⟨2, 188, 3, 2466360, 3277092, 189753527908, 189460459906, 0⟩, ⟨2, 188, 3, 3277093, 3303692, 0, 0, 0⟩, ⟨2, 124, 0, 3303693, 4486000, 0, 0, 0⟩, ⟨2, 124, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_15 (i : Nat) : Bool := (i == 2)
private def pTbl_g2_1_c_15 : Nat → BTree Nat × BTree Nat
  | 2 => (baseRank_69_30, tailRank_69_30)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_15 : Nat → Nat × Nat × Nat × Nat
  | 2 => (200260, 22847620, 8847400, 3063198040)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_15 : checkProfileCanon true 15 2 1 ivs_g2_1_c_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_15) (ySt := yStLit)
    (pSt := pSt_g2_1_c_15) (mask := mask_g2_1_c_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_69_30.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_15, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_195_69_30.symm)
    (by decide +kernel)

private def ivs_g2_1_c_16 : List AQInterval := [⟨8, 294, 8, 2100881, 2428577, 19579201141, 18026111911, 0⟩, ⟨8, 295, 8, 2428578, 2454392, 0, 0, 0⟩, ⟨8, 285, 6, 2454393, 3214240, 62547400077, 61373082350, 0⟩, ⟨8, 285, 6, 3214241, 3217281, 0, 0, 0⟩, ⟨8, 174, 0, 3217282, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_16 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_16 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_16 : Nat → Nat × Nat × Nat × Nat
  | 8 => (437310, 67689525, 24370336, 12409030515)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_16 : checkProfileCanon true 16 2 1 ivs_g2_1_c_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_16) (ySt := yStLit)
    (pSt := pSt_g2_1_c_16) (mask := mask_g2_1_c_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_16, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_268_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_17 : List AQInterval := [⟨8, 281, 7, 2231952, 2495943, 37537874800, 36443764338, 0⟩, ⟨8, 285, 7, 2495944, 2608826, 0, 0, 0⟩, ⟨8, 292, 6, 2608827, 3425691, 38604189643, 37434624643, 0⟩, ⟨8, 292, 6, 3425692, 3428758, 0, 0, 0⟩, ⟨8, 174, 0, 3428759, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_17 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_17 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_17 : Nat → Nat × Nat × Nat × Nat
  | 8 => (435375, 67170945, 24259740, 12270051075)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_17 : checkProfileCanon true 17 2 1 ivs_g2_1_c_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_17) (ySt := yStLit)
    (pSt := pSt_g2_1_c_17) (mask := mask_g2_1_c_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_17, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_267_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_18 : List AQInterval := [⟨8, 293, 7, 2363023, 2823828, 16695688191, 15336821683, 0⟩, ⟨8, 294, 7, 2823829, 2848478, 0, 0, 0⟩, ⟨8, 281, 5, 2848479, 3816357, 66516319611, 65534864398, 0⟩, ⟨8, 281, 5, 3816358, 3821059, 0, 0, 0⟩, ⟨8, 174, 0, 3821060, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_18 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_18 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_18 : Nat → Nat × Nat × Nat × Nat
  | 8 => (433440, 66654300, 24149144, 12132106860)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_18 : checkProfileCanon true 18 2 1 ivs_g2_1_c_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_18) (ySt := yStLit)
    (pSt := pSt_g2_1_c_18) (mask := mask_g2_1_c_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_18, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_266_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_19 : List AQInterval := [⟨8, 302, 7, 2494094, 2999130, 23142757357, 21782611106, 0⟩, ⟨8, 302, 7, 2999131, 3038302, 0, 0, 0⟩, ⟨8, 302, 6, 3038303, 3040099, 0, 0, 0⟩, ⟨8, 265, 4, 3040100, 4130057, 127843248074, 127043269810, 0⟩, ⟨8, 265, 4, 4130058, 4134793, 0, 0, 0⟩, ⟨8, 174, 0, 4134794, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_19 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_19 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_19 : Nat → Nat × Nat × Nat × Nat
  | 8 => (431505, 66139590, 24038548, 11995194000)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_19 : checkProfileCanon true 19 2 1 ivs_g2_1_c_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_19) (ySt := yStLit)
    (pSt := pSt_g2_1_c_19) (mask := mask_g2_1_c_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_19, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_265_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_20 : List AQInterval := [⟨8, 309, 7, 2625165, 3162376, 1267425366, 0, 0⟩, ⟨8, 310, 7, 3162377, 3177907, 0, 0, 0⟩, ⟨8, 269, 4, 3177908, 4322412, 108564814827, 107768663332, 0⟩, ⟨8, 269, 4, 4322413, 4326923, 0, 0, 0⟩, ⟨8, 174, 0, 4326924, 4486000, 0, 0, 0⟩, ⟨8, 174, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_20 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_20 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_20 : Nat → Nat × Nat × Nat × Nat
  | 8 => (429570, 65626815, 23927952, 11859308625)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_20 : checkProfileCanon true 20 2 1 ivs_g2_1_c_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_20) (ySt := yStLit)
    (pSt := pSt_g2_1_c_20) (mask := mask_g2_1_c_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_20, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_264_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_21 : List AQInterval := [⟨8, 295, 6, 2756236, 3371456, 44509394969, 43338657785, 0⟩, ⟨8, 296, 6, 3371457, 3390306, 0, 0, 0⟩, ⟨8, 245, 3, 3390307, 4486000, 140526220267, 139917374778, 0⟩, ⟨8, 245, 3, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_21 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_21 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_21 : Nat → Nat × Nat × Nat × Nat
  | 8 => (427635, 65115975, 23817356, 11724446865)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_21 : checkProfileCanon true 21 2 1 ivs_g2_1_c_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_21) (ySt := yStLit)
    (pSt := pSt_g2_1_c_21) (mask := mask_g2_1_c_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_21, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_263_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_22 : List AQInterval := [⟨8, 302, 6, 2887307, 3575134, 23380663041, 22214119911, 0⟩, ⟨8, 302, 6, 3575135, 3581533, 0, 0, 0⟩, ⟨8, 240, 3, 3581534, 3926253, 123162608611, 122668583526, 0⟩, ⟨8, 228, 2, 3926254, 4486000, 277852796736, 277342967681, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 277852796736, 277342967681, 0⟩]
private def mask_g2_1_c_22 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_22 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_22 : Nat → Nat × Nat × Nat × Nat
  | 8 => (425700, 64607070, 23706760, 11590604850)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_22 : checkProfileCanon true 22 2 1 ivs_g2_1_c_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_22) (ySt := yStLit)
    (pSt := pSt_g2_1_c_22) (mask := mask_g2_1_c_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_22, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_262_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_23 : List AQInterval := [⟨8, 309, 6, 3018378, 3711477, 28821045481, 27653422435, 0⟩, ⟨8, 309, 6, 3711478, 3753425, 0, 0, 0⟩, ⟨8, 226, 2, 3753426, 4486000, 270835427208, 270554267838, 0⟩, ⟨8, 226, 2, 4486001, 4550000, 270835427208, 270554267838, 0⟩]
private def mask_g2_1_c_23 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_23 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_23 : Nat → Nat × Nat × Nat × Nat
  | 8 => (423765, 64100100, 23596164, 11457778710)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_23 : checkProfileCanon true 23 2 1 ivs_g2_1_c_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_23) (ySt := yStLit)
    (pSt := pSt_g2_1_c_23) (mask := mask_g2_1_c_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_23, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_261_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_24 : List AQInterval := [⟨8, 315, 6, 3149449, 3857065, 13914659376, 12749995247, 0⟩, ⟨8, 315, 6, 3857066, 3875582, 0, 0, 0⟩, ⟨8, 228, 2, 3875583, 4486000, 252745731854, 252100783983, 0⟩, ⟨8, 228, 2, 4486001, 4550000, 252745731854, 252100783983, 0⟩]
private def mask_g2_1_c_24 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_24 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_24 : Nat → Nat × Nat × Nat × Nat
  | 8 => (421830, 63595065, 23485568, 11325964575)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_24 : checkProfileCanon true 24 2 1 ivs_g2_1_c_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_24) (ySt := yStLit)
    (pSt := pSt_g2_1_c_24) (mask := mask_g2_1_c_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_24, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_260_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_25 : List AQInterval := [⟨8, 295, 5, 3280520, 4086262, 62725250514, 61744547827, 0⟩, ⟨8, 295, 5, 4086263, 4096519, 0, 0, 0⟩, ⟨8, 226, 2, 4096520, 4486000, 233559443400, 233292111540, 0⟩, ⟨8, 226, 2, 4486001, 4550000, 233559443400, 233292111540, 0⟩]
private def mask_g2_1_c_25 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_25 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_25 : Nat → Nat × Nat × Nat × Nat
  | 8 => (419895, 63091965, 23374972, 11195158575)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_25 : checkProfileCanon true 25 2 1 ivs_g2_1_c_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_25) (ySt := yStLit)
    (pSt := pSt_g2_1_c_25) (mask := mask_g2_1_c_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_25, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_259_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_26 : List AQInterval := [⟨8, 301, 5, 3411591, 4296802, 43813608756, 42836660031, 0⟩, ⟨8, 301, 5, 4296803, 4305183, 0, 0, 0⟩, ⟨8, 210, 1, 4305184, 4486000, 336877660712, 336764533266, 0⟩, ⟨8, 210, 1, 4486001, 4550000, 336877660712, 336764533266, 0⟩]
private def mask_g2_1_c_26 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_26 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_26 : Nat → Nat × Nat × Nat × Nat
  | 8 => (417960, 62590800, 23264376, 11065356840)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_26 : checkProfileCanon true 26 2 1 ivs_g2_1_c_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_26) (ySt := yStLit)
    (pSt := pSt_g2_1_c_26) (mask := mask_g2_1_c_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_26, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_258_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_27 : List AQInterval := [⟨8, 306, 5, 3542662, 4478703, 20883199380, 19910802341, 0⟩, ⟨8, 306, 5, 4478704, 4485608, 0, 0, 0⟩, ⟨8, 208, 1, 4485609, 4486000, 323557718664, 323381802009, 0⟩, ⟨8, 208, 1, 4486001, 4550000, 323557718664, 323381802009, 0⟩]
private def mask_g2_1_c_27 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_27 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_27 : Nat → Nat × Nat × Nat × Nat
  | 8 => (416025, 62091570, 23153780, 10936555500)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_27 : checkProfileCanon true 27 2 1 ivs_g2_1_c_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_27) (ySt := yStLit)
    (pSt := pSt_g2_1_c_27) (mask := mask_g2_1_c_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_27, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_257_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_28 : List AQInterval := [⟨8, 307, 5, 3673733, 4486000, 0, 0, 0⟩, ⟨8, 318, 5, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_28 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_28 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_28 : Nat → Nat × Nat × Nat × Nat
  | 8 => (414090, 61594275, 23043184, 10808750685)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_28 : checkProfileCanon true 28 2 1 ivs_g2_1_c_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_28) (ySt := yStLit)
    (pSt := pSt_g2_1_c_28) (mask := mask_g2_1_c_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_28, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_256_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_29 : List AQInterval := [⟨8, 277, 4, 3804804, 4486000, 34178702197, 33397316346, 0⟩, ⟨8, 277, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_29 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_29 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_29 : Nat → Nat × Nat × Nat × Nat
  | 8 => (412155, 61098915, 22932588, 10681938525)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_29 : checkProfileCanon true 29 2 1 ivs_g2_1_c_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_29) (ySt := yStLit)
    (pSt := pSt_g2_1_c_29) (mask := mask_g2_1_c_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_29, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_255_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_30 : List AQInterval := [⟨8, 277, 4, 3935875, 4486000, 0, 0, 0⟩, ⟨8, 289, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_30 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_30 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_30 : Nat → Nat × Nat × Nat × Nat
  | 8 => (410220, 60605490, 22821992, 10556115150)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_30 : checkProfileCanon true 30 2 1 ivs_g2_1_c_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_30) (ySt := yStLit)
    (pSt := pSt_g2_1_c_30) (mask := mask_g2_1_c_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_30, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_254_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_31 : List AQInterval := [⟨8, 278, 4, 4066946, 4486000, 0, 0, 0⟩, ⟨8, 289, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_31 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_31 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_31 : Nat → Nat × Nat × Nat × Nat
  | 8 => (408285, 60114000, 22711396, 10431276690)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_31 : checkProfileCanon true 31 2 1 ivs_g2_1_c_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_31) (ySt := yStLit)
    (pSt := pSt_g2_1_c_31) (mask := mask_g2_1_c_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_31, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_253_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_32 : List AQInterval := [⟨8, 279, 4, 4198017, 4486000, 0, 0, 0⟩, ⟨8, 289, 4, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_32 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_32 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_32 : Nat → Nat × Nat × Nat × Nat
  | 8 => (406350, 59624445, 22600800, 10307419275)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_32 : checkProfileCanon true 32 2 1 ivs_g2_1_c_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_32) (ySt := yStLit)
    (pSt := pSt_g2_1_c_32) (mask := mask_g2_1_c_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_32, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_252_86_42.symm)
    (by decide +kernel)

private def ivs_g2_1_c_8 : List AQInterval := [⟨34, 501, 24, 1052313, 1071780, 902597271706, 879624007598, 0⟩, ⟨34, 507, 25, 1071781, 1072390, 322040766861, 298108537740, 0⟩, ⟨34, 508, 25, 1072391, 1073389, 340669566075, 316656487110, 0⟩, ⟨34, 501, 24, 1073390, 1073797, 902597271706, 879624007598, 2792⟩, ⟨34, 507, 25, 1073798, 1074010, 322040766861, 298108537740, 2792⟩, ⟨34, 507, 25, 1074011, 1074736, 322040766861, 298108537740, 2872⟩, ⟨34, 500, 24, 1074737, 1079237, 180083992000, 146705931890, 3192⟩, ⟨34, 498, 23, 1079238, 1108047, 0, 0, 0⟩, ⟨26, 402, 18, 1108048, 1445108, 65619190760, 52874641896, 0⟩, ⟨26, 403, 18, 1445109, 1454638, 0, 0, 0⟩, ⟨26, 393, 13, 1454639, 1973876, 945722007464, 936462743807, 0⟩, ⟨26, 394, 13, 1973877, 1982381, 0, 0, 0⟩, ⟨10, 217, 2, 1982382, 4486000, 0, 0, 0⟩, ⟨10, 217, 2, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_c_8 (i : Nat) : Bool := (i == 10) || (i == 26) || (i == 34)
private def pTbl_g2_1_c_8 : Nat → BTree Nat × BTree Nat
  | 10 => (baseRank_106_48, tailRank_106_48)
  | 26 => (baseRank_146_67, tailRank_146_67)
  | 34 => (baseRank_184_83, tailRank_184_83)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_8 : Nat → Nat × Nat × Nat × Nat
  | 10 => (690949, 118134933, 47102083, 23655581481)
  | 26 => (1697280, 385330160, 159416752, 102024745200)
  | 34 => (3367224, 963528006, 398242782, 321488896554)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_8 : checkProfileCanon true 8 2 1 ivs_g2_1_c_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_8) (ySt := yStLit)
    (pSt := pSt_g2_1_c_8) (mask := mask_g2_1_c_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_106_48.symm
      · exact rank_eq_146_67.symm
      · exact rank_eq_184_83.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_8, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_291_106_48.symm
      · exact groupStats_384_146_67.symm
      · exact groupStats_484_184_83.symm)
    (by decide +kernel)

private def ivs_g2_1_c_9 : List AQInterval := [⟨11, 308, 13, 1183384, 1435313, 95869477968, 93270715571, 0⟩, ⟨9, 299, 10, 1435314, 1872779, 174032533245, 171225143818, 0⟩, ⟨9, 299, 10, 1872780, 1874306, 0, 0, 0⟩, ⟨9, 195, 0, 1874307, 4486000, 1444520000000, 1444376631390, 0⟩, ⟨9, 195, 0, 4486001, 4550000, 1444520000000, 1444376631390, 0⟩]
private def mask_g2_1_c_9 (i : Nat) : Bool := (i == 9) || (i == 11)
private def pTbl_g2_1_c_9 : Nat → BTree Nat × BTree Nat
  | 9 => (baseRank_102_48, tailRank_102_48)
  | 11 => (baseRank_105_48, tailRank_105_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_9 : Nat → Nat × Nat × Nat × Nat
  | 9 => (654885, 112031150, 43135435, 22535072560)
  | 11 => (692027, 119557256, 46802595, 24239935244)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_9 : checkProfileCanon true 9 2 1 ivs_g2_1_c_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_9) (ySt := yStLit)
    (pSt := pSt_g2_1_c_9) (mask := mask_g2_1_c_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact rank_eq_102_48.symm
      · exact rank_eq_105_48.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_9, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with rfl | rfl
      · exact groupStats_293_102_48.symm
      · exact groupStats_295_105_48.symm)
    (by decide +kernel)

private def ivs_g2_1_c_33 : List AQInterval := [⟨8, 286, 4, 4329088, 4550000, 1604830128, 1140072153, 0⟩]
private def mask_g2_1_c_33 (i : Nat) : Bool := (i == 8)
private def pTbl_g2_1_c_33 : Nat → BTree Nat × BTree Nat
  | 8 => (baseRank_86_42, tailRank_86_42)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_c_33 : Nat → Nat × Nat × Nat × Nat
  | 8 => (404415, 59136825, 22490204, 10184539035)
  | _ => (0, 0, 0, 0)
theorem standard_H0c_g2_1_c_33 : checkProfileCanon true 33 2 1 ivs_g2_1_c_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c_33) (ySt := yStLit)
    (pSt := pSt_g2_1_c_33) (mask := mask_g2_1_c_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_c_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_86_42.symm)
    (by
      intro i hi
      simp only [mask_g2_1_c_33, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_251_86_42.symm)
    (by decide +kernel)

theorem groupHi_2_1_c_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g2_1_c_8, standard_H0c_g2_1_c_8⟩
  | 9 => exact ⟨ivs_g2_1_c_9, standard_H0c_g2_1_c_9⟩
  | 10 => exact ⟨ivs_g2_1_c_10, standard_H0c_g2_1_c_10⟩
  | 11 => exact ⟨ivs_g2_1_c_11, standard_H0c_g2_1_c_11⟩
  | 12 => exact ⟨ivs_g2_1_c_12, standard_H0c_g2_1_c_12⟩
  | 13 => exact ⟨ivs_g2_1_c_13, standard_H0c_g2_1_c_13⟩
  | 14 => exact ⟨ivs_g2_1_c_14, standard_H0c_g2_1_c_14⟩
  | 15 => exact ⟨ivs_g2_1_c_15, standard_H0c_g2_1_c_15⟩
  | 16 => exact ⟨ivs_g2_1_c_16, standard_H0c_g2_1_c_16⟩
  | 17 => exact ⟨ivs_g2_1_c_17, standard_H0c_g2_1_c_17⟩
  | 18 => exact ⟨ivs_g2_1_c_18, standard_H0c_g2_1_c_18⟩
  | 19 => exact ⟨ivs_g2_1_c_19, standard_H0c_g2_1_c_19⟩
  | 20 => exact ⟨ivs_g2_1_c_20, standard_H0c_g2_1_c_20⟩
  | 21 => exact ⟨ivs_g2_1_c_21, standard_H0c_g2_1_c_21⟩
  | 22 => exact ⟨ivs_g2_1_c_22, standard_H0c_g2_1_c_22⟩
  | 23 => exact ⟨ivs_g2_1_c_23, standard_H0c_g2_1_c_23⟩
  | 24 => exact ⟨ivs_g2_1_c_24, standard_H0c_g2_1_c_24⟩
  | 25 => exact ⟨ivs_g2_1_c_25, standard_H0c_g2_1_c_25⟩
  | 26 => exact ⟨ivs_g2_1_c_26, standard_H0c_g2_1_c_26⟩
  | 27 => exact ⟨ivs_g2_1_c_27, standard_H0c_g2_1_c_27⟩
  | 28 => exact ⟨ivs_g2_1_c_28, standard_H0c_g2_1_c_28⟩
  | 29 => exact ⟨ivs_g2_1_c_29, standard_H0c_g2_1_c_29⟩
  | 30 => exact ⟨ivs_g2_1_c_30, standard_H0c_g2_1_c_30⟩
  | 31 => exact ⟨ivs_g2_1_c_31, standard_H0c_g2_1_c_31⟩
  | 32 => exact ⟨ivs_g2_1_c_32, standard_H0c_g2_1_c_32⟩
  | 33 => exact ⟨ivs_g2_1_c_33, standard_H0c_g2_1_c_33⟩
  | _ + 34 => omega

end Koala7000.Anchor25QCert
