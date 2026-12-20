import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup3
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g2_1_a_1 : List AQInterval := [⟨18, 355, 27, 134816, 174478, 672644780112, 661797399840, 0⟩, ⟨18, 354, 27, 174479, 277853, 458333956123, 443544342970, 0⟩, ⟨18, 355, 27, 277854, 285724, 0, 0, 0⟩, ⟨23, 308, 25, 285725, 464173, 62518755787, 52760645833, 0⟩, ⟨23, 308, 25, 464174, 465042, 0, 0, 0⟩, ⟨1, 181, 0, 465043, 4486000, 0, 0, 1⟩, ⟨1, 181, 0, 4486001, 4550000, 0, 0, 1⟩]
private def mask_g2_1_a_1 (i : Nat) : Bool := (i == 1) || (i == 18) || (i == 23)
private def pTbl_g2_1_a_1 : Nat → BTree Nat × BTree Nat
  | 1 => (baseRank_66_27, tailRank_66_27)
  | 18 => (baseRank_118_47, tailRank_118_47)
  | 23 => (baseRank_108_50, tailRank_108_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_1 : Nat → Nat × Nat × Nat × Nat
  | 1 => (259840, 38475080, 11012512, 6888278600)
  | 18 => (1330560, 332892576, 100521992, 100135563552)
  | 23 => (947835, 199230905, 66392905, 49954329745)
  | _ => (0, 0, 0, 0)
theorem standard_H0a_g2_1_a_1 : checkProfileCanon true 1 2 1 ivs_g2_1_a_1 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_1) (ySt := yStLit)
    (pSt := pSt_g2_1_a_1) (mask := mask_g2_1_a_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_1, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_66_27.symm
      · exact rank_eq_118_47.symm
      · exact rank_eq_108_50.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_1, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_264_66_27.symm
      · exact groupStats_443_118_47.symm
      · exact groupStats_368_108_50.symm)
    (by decide +kernel)

private def ivs_g2_1_a_2 : List AQInterval := [⟨18, 367, 26, 265887, 348768, 239825030559, 229897513182, 0⟩, ⟨18, 366, 26, 348769, 351271, 237478623240, 227588043537, 0⟩, ⟨18, 368, 27, 351272, 355520, 16802618424, 6526604919, 0⟩, ⟨18, 368, 27, 355521, 355531, 16802618424, 6526604919, 5332⟩, ⟨18, 368, 27, 355532, 355541, 16802618424, 6526604919, 5252⟩, ⟨18, 368, 27, 355542, 355563, 16802618424, 6526604919, 5092⟩, ⟨18, 368, 27, 355564, 355585, 16802618424, 6526604919, 4932⟩, ⟨19, 622, 43, 355586, 358404, 2800546437956, 2681309908687, 5364⟩, ⟨19, 622, 43, 358405, 361349, 0, 0, 5364⟩, ⟨18, 365, 25, 361350, 390327, 0, 0, 0⟩, ⟨23, 310, 22, 390328, 554506, 0, 0, 1⟩, ⟨23, 311, 22, 554507, 563201, 0, 0, 1⟩, ⟨23, 311, 21, 563202, 563701, 0, 0, 1⟩, ⟨23, 331, 20, 563702, 827521, 20151201609, 12346537635, 0⟩, ⟨23, 331, 20, 827522, 827791, 0, 0, 0⟩, ⟨23, 331, 19, 827792, 828116, 12041609953, 4443861815, 0⟩, ⟨1, 181, 0, 828117, 4486000, 0, 0, 0⟩, ⟨1, 181, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_a_2 (i : Nat) : Bool := (i == 1) || (i == 18) || (i == 19) || (i == 23)
private def pTbl_g2_1_a_2 : Nat → BTree Nat × BTree Nat
  | 1 => (baseRank_66_27, tailRank_66_27)
  | 18 => (baseRank_118_47, tailRank_118_47)
  | 19 => (baseRank_206_91, tailRank_206_91)
  | 23 => (baseRank_108_50, tailRank_108_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_2 : Nat → Nat × Nat × Nat × Nat
  | 1 => (258720, 38179400, 10964086, 6810219080)
  | 18 => (1327104, 331361568, 100255296, 99457327008)
  | 19 => (6830080, 2875962596, 911724232, 1450346824340)
  | 23 => (944826, 198123593, 66177294, 49546838929)
  | _ => (0, 0, 0, 0)
theorem standard_H0a_g2_1_a_2 : checkProfileCanon true 2 2 1 ivs_g2_1_a_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_2) (ySt := yStLit)
    (pSt := pSt_g2_1_a_2) (mask := mask_g2_1_a_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_2, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact rank_eq_66_27.symm
      · exact rank_eq_118_47.symm
      · exact rank_eq_206_91.symm
      · exact rank_eq_108_50.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_2, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact groupStats_263_66_27.symm
      · exact groupStats_442_118_47.symm
      · exact groupStats_742_206_91.symm
      · exact groupStats_367_108_50.symm)
    (by decide +kernel)

private def ivs_g2_1_a_3 : List AQInterval := [⟨19, 654, 43, 396958, 481898, 0, 0, 1⟩, ⟨19, 656, 43, 481899, 489446, 0, 0, 1⟩, ⟨19, 656, 42, 489447, 490589, 0, 0, 1⟩, ⟨23, 321, 20, 490590, 693277, 0, 0, 1⟩, ⟨23, 322, 20, 693278, 701842, 0, 0, 1⟩, ⟨23, 323, 20, 701843, 702496, 0, 0, 1⟩, ⟨8, 259, 14, 702497, 993681, 5368337524, 2656167081, 0⟩, ⟨8, 259, 14, 993682, 994076, 0, 0, 0⟩, ⟨8, 259, 13, 994077, 994344, 4225633907, 1671638626, 0⟩, ⟨0, 117, 0, 994345, 4486000, 0, 0, 0⟩, ⟨0, 117, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_a_3 (i : Nat) : Bool := (i == 0) || (i == 8) || (i == 19) || (i == 23)
private def pTbl_g2_1_a_3 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_56_24, tailRank_56_24)
  | 8 => (baseRank_86_42, tailRank_86_42)
  | 19 => (baseRank_206_91, tailRank_206_91)
  | 23 => (baseRank_108_50, tailRank_108_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_3 : Nat → Nat × Nat × Nat × Nat
  | 0 => (123750, 12625525, 4442300, 1528932625)
  | 8 => (462465, 74607150, 25808084, 14311729560)
  | 19 => (6819408, 2868043972, 910269206, 1444471205332)
  | 23 => (941817, 197019290, 65961683, 49141559728)
  | _ => (0, 0, 0, 0)
theorem standard_H0a_g2_1_a_3 : checkProfileCanon true 3 2 1 ivs_g2_1_a_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_3) (ySt := yStLit)
    (pSt := pSt_g2_1_a_3) (mask := mask_g2_1_a_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_3, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact rank_eq_56_24.symm
      · exact rank_eq_86_42.symm
      · exact rank_eq_206_91.symm
      · exact rank_eq_108_50.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_3, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact groupStats_177_56_24.symm
      · exact groupStats_281_86_42.symm
      · exact groupStats_741_206_91.symm
      · exact groupStats_366_108_50.symm)
    (by decide +kernel)

private def ivs_g2_1_a_4 : List AQInterval := [⟨23, 332, 18, 652508, 894842, 0, 0, 2⟩, ⟨23, 332, 17, 894843, 895514, 0, 0, 2⟩, ⟨8, 220, 6, 895515, 1260098, 279064126933, 277846830634, 0⟩, ⟨8, 221, 6, 1260099, 1306504, 0, 0, 0⟩, ⟨0, 107, 0, 1306505, 4486000, 0, 0, 0⟩, ⟨0, 107, 0, 4486001, 4550000, 0, 0, 0⟩]
private def mask_g2_1_a_4 (i : Nat) : Bool := (i == 0) || (i == 8) || (i == 23)
private def pTbl_g2_1_a_4 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_56_24, tailRank_56_24)
  | 8 => (baseRank_86_42, tailRank_86_42)
  | 23 => (baseRank_108_50, tailRank_108_50)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_4 : Nat → Nat × Nat × Nat × Nat
  | 0 => (122925, 12479500, 4411900, 1503086200)
  | 8 => (460530, 74063415, 25697488, 14158940025)
  | 23 => (938808, 195917996, 65746072, 48738486124)
  | _ => (0, 0, 0, 0)
theorem standard_tail_H0a_g2_1_a_4 : checkProfileCanon true 4 2 1 ivs_g2_1_a_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_4) (ySt := yStLit)
    (pSt := pSt_g2_1_a_4) (mask := mask_g2_1_a_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_4, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_56_24.symm
      · exact rank_eq_86_42.symm
      · exact rank_eq_108_50.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_4, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_176_56_24.symm
      · exact groupStats_280_86_42.symm
      · exact groupStats_365_108_50.symm)
    (by decide +kernel)

theorem standard_tail_H0a_g2_1_a_4_exists :
    ∃ ivs : List AQInterval, checkProfileCanon true 4 2 1 ivs = true :=
  ⟨ivs_g2_1_a_4, standard_tail_H0a_g2_1_a_4⟩

theorem groupHi_2_1_a_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 4) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_g2_1_a_1, standard_H0a_g2_1_a_1⟩
  | 2 => exact ⟨ivs_g2_1_a_2, standard_H0a_g2_1_a_2⟩
  | 3 => exact ⟨ivs_g2_1_a_3, standard_H0a_g2_1_a_3⟩
  | 4 => exact ⟨ivs_g2_1_a_4, standard_tail_H0a_g2_1_a_4⟩
  | _ + 5 => omega

end Koala7000.Anchor25QCert
