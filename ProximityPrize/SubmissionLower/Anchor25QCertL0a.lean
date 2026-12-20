import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRetunedExtraRank10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def ivs_g2_1_a_1 : List AQInterval := [⟨6, 291, 25, 133669, 177422, 407839823314, 401149493959, 0⟩, ⟨6, 290, 25, 177423, 179060, 405949894675, 399288034587, 0⟩, ⟨6, 291, 26, 179061, 179084, 283406989831, 276474315796, 0⟩, ⟨6, 289, 25, 179085, 217914, 8183498477, 0, 0⟩, ⟨6, 291, 25, 217915, 221133, 0, 0, 0⟩, ⟨6, 301, 25, 221134, 308400, 0, 0, 0⟩, ⟨6, 301, 24, 308401, 310143, 0, 0, 0⟩, ⟨6, 308, 24, 310144, 368456, 134445057273, 125692059508, 0⟩, ⟨6, 308, 24, 368457, 369608, 0, 0, 0⟩, ⟨6, 308, 23, 369609, 370647, 122753235069, 113553144370, 0⟩, ⟨6, 310, 22, 370648, 431994, 0, 0, 0⟩, ⟨6, 310, 21, 431995, 434411, 0, 0, 0⟩, ⟨6, 319, 22, 434412, 506045, 22261162891, 16766192993, 0⟩, ⟨6, 319, 21, 506046, 508291, 22256166165, 14009305593, 0⟩, ⟨6, 289, 10, 508292, 618406, 1750662276083, 1746890606001, 0⟩, ⟨6, 286, 9, 618407, 653233, 0, 0, 0⟩, ⟨6, 256, 0, 653234, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_1 (i : Nat) : Bool := (i == 6)
private def pTbl_g2_1_a_1 : Nat → BTree Nat × BTree Nat
  | 6 => (baseRank_106_47, tailRank_106_47)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_1 : Nat → Nat × Nat × Nat × Nat
  | 6 => (884160, 181428720, 60565592, 44390041200)
  | _ => (0, 0, 0, 0)
theorem standard_L0a_g2_1_a_1 : checkProfileCanon false 1 2 1 ivs_g2_1_a_1 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_1) (ySt := yStLit)
    (pSt := pSt_g2_1_a_1) (mask := mask_g2_1_a_1) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_1, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_106_47.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_1, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_359_106_47.symm)
    (by decide +kernel)

private def ivs_g2_1_a_2 : List AQInterval := [⟨6, 308, 23, 264740, 355148, 267565694998, 261549337060, 0⟩, ⟨6, 307, 23, 355149, 369127, 501586139, 0, 0⟩, ⟨6, 308, 23, 369128, 372200, 0, 0, 0⟩, ⟨6, 310, 22, 372201, 425597, 0, 0, 0⟩, ⟨6, 310, 21, 425598, 427931, 140489796399, 135396437259, 0⟩, ⟨6, 319, 22, 427932, 500679, 19085962891, 13591226429, 0⟩, ⟨6, 319, 21, 500680, 502826, 19047645874, 10837422969, 0⟩, ⟨6, 327, 22, 502827, 556530, 47171466593, 39153477850, 0⟩, ⟨6, 327, 22, 556531, 557097, 0, 0, 0⟩, ⟨6, 327, 21, 557098, 559121, 28586152822, 19921275056, 0⟩, ⟨6, 326, 20, 559122, 617727, 0, 0, 0⟩, ⟨6, 326, 19, 617728, 620631, 0, 0, 0⟩, ⟨6, 334, 20, 620632, 690234, 0, 0, 0⟩, ⟨6, 335, 20, 690235, 698939, 0, 0, 0⟩, ⟨6, 335, 19, 698940, 701616, 0, 0, 0⟩, ⟨6, 260, 0, 701617, 3930000, 3172548600000, 3172315358927, 0⟩]
private def mask_g2_1_a_2 (i : Nat) : Bool := (i == 6)
private def pTbl_g2_1_a_2 : Nat → BTree Nat × BTree Nat
  | 6 => (baseRank_106_47, tailRank_106_47)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_2 : Nat → Nat × Nat × Nat × Nat
  | 6 => (881280, 180394800, 60363696, 44018863920)
  | _ => (0, 0, 0, 0)
theorem standard_L0a_g2_1_a_2 : checkProfileCanon false 2 2 1 ivs_g2_1_a_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_2) (ySt := yStLit)
    (pSt := pSt_g2_1_a_2) (mask := mask_g2_1_a_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_106_47.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_2, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_358_106_47.symm)
    (by decide +kernel)

private def ivs_g2_1_a_3 : List AQInterval := [⟨6, 324, 22, 395811, 528964, 31478639552, 25854626392, 0⟩, ⟨6, 325, 22, 528965, 535377, 34777975262, 29128196405, 0⟩, ⟨6, 325, 21, 535378, 537551, 194807468758, 189341842718, 0⟩, ⟨6, 322, 20, 537552, 569832, 0, 0, 0⟩, ⟨6, 322, 19, 569833, 573220, 106303728813, 101741851438, 0⟩, ⟨6, 328, 20, 573221, 629836, 0, 0, 0⟩, ⟨6, 328, 19, 629837, 632504, 0, 0, 0⟩, ⟨6, 336, 20, 632505, 701117, 0, 0, 0⟩, ⟨6, 336, 19, 701118, 703723, 0, 0, 0⟩, ⟨6, 334, 18, 703724, 762365, 114141903352, 107576176636, 0⟩, ⟨6, 334, 18, 762366, 766688, 0, 0, 0⟩, ⟨6, 334, 17, 766689, 768083, 58953941119, 50607611695, 0⟩, ⟨6, 342, 18, 768084, 851617, 0, 0, 0⟩, ⟨6, 342, 17, 851618, 854717, 0, 0, 0⟩, ⟨6, 307, 10, 854718, 905583, 1413282285758, 1409535419353, 0⟩, ⟨6, 304, 9, 905584, 1003035, 0, 0, 0⟩, ⟨6, 256, 0, 1003036, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_3 (i : Nat) : Bool := (i == 6)
private def pTbl_g2_1_a_3 : Nat → BTree Nat × BTree Nat
  | 6 => (baseRank_106_47, tailRank_106_47)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_3 : Nat → Nat × Nat × Nat × Nat
  | 6 => (878400, 179363760, 60161800, 43649751600)
  | _ => (0, 0, 0, 0)
theorem standard_L0a_g2_1_a_3 : checkProfileCanon false 3 2 1 ivs_g2_1_a_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_3) (ySt := yStLit)
    (pSt := pSt_g2_1_a_3) (mask := mask_g2_1_a_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact rank_eq_106_47.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_3, Bool.or_eq_true, beq_iff_eq] at hi
      subst i
      exact groupStats_357_106_47.symm)
    (by decide +kernel)

private def ivs_g2_1_a_4 : List AQInterval := [⟨17, 485, 29, 526882, 536577, 1028373491715, 1005876889230, 0⟩, ⟨17, 484, 29, 536578, 626598, 24781879775, 0, 0⟩, ⟨17, 485, 29, 626599, 632041, 0, 0, 0⟩, ⟨8, 265, 16, 632042, 726914, 3091503830, 0, 0⟩, ⟨8, 265, 16, 726915, 726925, 1380885439, 0, 0⟩, ⟨8, 265, 15, 726926, 731632, 1380885439, 0, 0⟩, ⟨8, 263, 14, 731633, 830816, 12809565741, 11046621339, 0⟩, ⟨8, 263, 13, 830817, 836773, 12804417486, 10362409284, 0⟩, ⟨8, 268, 13, 836774, 966476, 54883531686, 52355182822, 0⟩, ⟨8, 268, 13, 966477, 973521, 0, 0, 0⟩, ⟨8, 241, 7, 973522, 1183766, 277658852811, 276248185115, 0⟩, ⟨8, 241, 7, 1183767, 1204097, 0, 0, 0⟩, ⟨6, 256, 0, 1204098, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_4 (i : Nat) : Bool := (i == 6) || (i == 8) || (i == 17)
private def pTbl_g2_1_a_4 : Nat → BTree Nat × BTree Nat
  | 6 => (baseRank_106_47, tailRank_106_47)
  | 8 => (baseRank_86_42, tailRank_86_42)
  | 17 => (baseRank_149_66, tailRank_149_66)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_4 : Nat → Nat × Nat × Nat × Nat
  | 6 => (875520, 178335600, 59959904, 43282698480)
  | 8 => (460530, 74063415, 25697488, 14158940025)
  | 17 => (2563554, 770845586, 247340550, 277342519664)
  | _ => (0, 0, 0, 0)
theorem standard_L0a_g2_1_a_4 : checkProfileCanon false 4 2 1 ivs_g2_1_a_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_4) (ySt := yStLit)
    (pSt := pSt_g2_1_a_4) (mask := mask_g2_1_a_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_4, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_106_47.symm
      · exact rank_eq_86_42.symm
      · exact rank_eq_149_66.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_4, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_356_106_47.symm
      · exact groupStats_280_86_42.symm
      · exact groupStats_529_149_66.symm)
    (by decide +kernel)

private def ivs_g2_1_a_5 : List AQInterval := [⟨28, 487, 27, 657953, 691496, 1160819161938, 1138977548712, 0⟩, ⟨28, 486, 27, 691497, 756157, 1076446411239, 1045668828216, 0⟩, ⟨28, 487, 27, 756158, 766882, 0, 0, 0⟩, ⟨29, 486, 27, 766883, 884444, 86096282358, 64368116646, 0⟩, ⟨29, 487, 27, 884445, 890813, 103854093016, 82049673926, 0⟩, ⟨29, 487, 26, 890814, 894679, 98027819808, 60368642805, 0⟩, ⟨8, 271, 13, 894680, 1012079, 797159533, 0, 0⟩, ⟨8, 272, 13, 1012080, 1027313, 797159533, 0, 0⟩, ⟨8, 272, 12, 1027314, 1033765, 797159533, 0, 0⟩, ⟨26, 394, 18, 1033766, 1206934, 730343357375, 717558209204, 0⟩, ⟨26, 394, 18, 1206935, 1213407, 14448571239, 6337469400, 0⟩, ⟨0, 128, 0, 1213408, 3930000, 310188000000, 310157213841, 0⟩]
private def mask_g2_1_a_5 (i : Nat) : Bool := (i == 0) || (i == 8) || (i == 26) || (i == 28) || (i == 29)
private def pTbl_g2_1_a_5 : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_56_24, tailRank_56_24)
  | 8 => (baseRank_86_42, tailRank_86_42)
  | 26 => (baseRank_146_67, tailRank_146_67)
  | 28 => (baseRank_158_71, tailRank_158_71)
  | 29 => (baseRank_166_81, tailRank_166_81)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_5 : Nat → Nat × Nat × Nat × Nat
  | 0 => (122100, 12334300, 4381500, 1477531000)
  | 8 => (458595, 73521615, 25586892, 14007236025)
  | 26 => (1713600, 391629680, 160997650, 104456370800)
  | 28 => (2768832, 818930640, 283026684, 287763337488)
  | 29 => (2912476, 837557225, 313447255, 283966365925)
  | _ => (0, 0, 0, 0)
theorem standard_L0a_g2_1_a_5 : checkProfileCanon false 5 2 1 ivs_g2_1_a_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_5) (ySt := yStLit)
    (pSt := pSt_g2_1_a_5) (mask := mask_g2_1_a_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_5, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact rank_eq_56_24.symm
      · exact rank_eq_86_42.symm
      · exact rank_eq_146_67.symm
      · exact rank_eq_158_71.symm
      · exact rank_eq_166_81.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_5, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact groupStats_175_56_24.symm
      · exact groupStats_279_86_42.symm
      · exact groupStats_387_146_67.symm
      · exact groupStats_515_158_71.symm
      · exact groupStats_495_166_81.symm)
    (by decide +kernel)

private def ivs_g2_1_a_6 : List AQInterval := [⟨12, 298, 16, 789024, 908878, 21682011066, 17464975768, 0⟩, ⟨12, 299, 16, 908879, 918925, 0, 0, 0⟩, ⟨12, 299, 15, 918926, 922151, 25399918877, 21082194068, 0⟩, ⟨11, 301, 15, 922152, 1050272, 0, 0, 0⟩, ⟨11, 301, 14, 1050273, 1055052, 0, 0, 0⟩, ⟨10, 296, 13, 1055053, 1208524, 134575397405, 130753221845, 0⟩, ⟨10, 296, 13, 1208525, 1217540, 48529846310, 46082014182, 0⟩, ⟨10, 302, 12, 1217541, 1431296, 36842302085, 34576572666, 0⟩, ⟨10, 302, 11, 1431297, 1437923, 28788470514, 25399755996, 0⟩, ⟨5, 187, 0, 1437924, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_6 (i : Nat) : Bool := (i == 5) || (i == 10) || (i == 11) || (i == 12)
private def pTbl_g2_1_a_6 : Nat → BTree Nat × BTree Nat
  | 5 => (baseRank_90_38, tailRank_90_38)
  | 10 => (baseRank_106_48, tailRank_106_48)
  | 11 => (baseRank_105_48, tailRank_105_48)
  | 12 => (baseRank_98_46, tailRank_98_46)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_6 : Nat → Nat × Nat × Nat × Nat
  | 5 => (444405, 67176811, 25572222, 11946206519)
  | 10 => (696731, 119826168, 47508097, 24150269164)
  | 11 => (700553, 122089478, 47396034, 24992010862)
  | 12 => (625241, 108271315, 39634818, 22161811723)
  | _ => (0, 0, 0, 0)
theorem standard_L0a_g2_1_a_6 : checkProfileCanon false 6 2 1 ivs_g2_1_a_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_6) (ySt := yStLit)
    (pSt := pSt_g2_1_a_6) (mask := mask_g2_1_a_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact rank_eq_90_38.symm
      · exact rank_eq_106_48.symm
      · exact rank_eq_105_48.symm
      · exact rank_eq_98_46.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_6, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((rfl | rfl) | rfl) | rfl
      · exact groupStats_259_90_38.symm
      · exact groupStats_293_106_48.symm
      · exact groupStats_298_105_48.symm
      · exact groupStats_299_98_46.symm)
    (by decide +kernel)

private def ivs_g2_1_a_7 : List AQInterval := [⟨11, 304, 15, 920095, 1084135, 3840559670, 886366746, 6720⟩, ⟨10, 298, 13, 1084136, 1236882, 56925770660, 54447072179, 0⟩, ⟨10, 299, 13, 1236883, 1250951, 63057732989, 60563470520, 0⟩, ⟨10, 299, 12, 1250952, 1256540, 61591439148, 57887386041, 0⟩, ⟨10, 305, 12, 1256541, 1467624, 21471127817, 17953163929, 0⟩, ⟨10, 306, 12, 1467625, 1483235, 0, 0, 0⟩, ⟨10, 306, 11, 1483236, 1487523, 59203582779, 55743427692, 0⟩, ⟨10, 239, 3, 1487524, 2653671, 1272461395284, 1271456145271, 0⟩, ⟨10, 240, 3, 2653672, 2732819, 0, 0, 0⟩, ⟨5, 187, 0, 2732820, 3930000, 0, 0, 0⟩]
private def mask_g2_1_a_7 (i : Nat) : Bool := (i == 5) || (i == 10) || (i == 11)
private def pTbl_g2_1_a_7 : Nat → BTree Nat × BTree Nat
  | 5 => (baseRank_90_38, tailRank_90_38)
  | 10 => (baseRank_106_48, tailRank_106_48)
  | 11 => (baseRank_105_48, tailRank_105_48)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)
private def pSt_g2_1_a_7 : Nat → Nat × Nat × Nat × Nat
  | 5 => (442338, 66641458, 25449814, 11807550092)
  | 10 => (693840, 118979105, 47305090, 23902079705)
  | 11 => (697711, 121242562, 47198221, 24739629894)
  | _ => (0, 0, 0, 0)
theorem standard_L0a_g2_1_a_7 : checkProfileCanon false 7 2 1 ivs_g2_1_a_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_a_7) (ySt := yStLit)
    (pSt := pSt_g2_1_a_7) (mask := mask_g2_1_a_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by
      intro i hi
      simp only [mask_g2_1_a_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact rank_eq_90_38.symm
      · exact rank_eq_106_48.symm
      · exact rank_eq_105_48.symm)
    (by
      intro i hi
      simp only [mask_g2_1_a_7, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (rfl | rfl) | rfl
      · exact groupStats_258_90_38.symm
      · exact groupStats_292_106_48.symm
      · exact groupStats_297_105_48.symm)
    (by decide +kernel)

theorem groupLo_2_1_a_ok (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 7) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => exact ⟨ivs_g2_1_a_1, standard_L0a_g2_1_a_1⟩
  | 2 => exact ⟨ivs_g2_1_a_2, standard_L0a_g2_1_a_2⟩
  | 3 => exact ⟨ivs_g2_1_a_3, standard_L0a_g2_1_a_3⟩
  | 4 => exact ⟨ivs_g2_1_a_4, standard_L0a_g2_1_a_4⟩
  | 5 => exact ⟨ivs_g2_1_a_5, standard_L0a_g2_1_a_5⟩
  | 6 => exact ⟨ivs_g2_1_a_6, standard_L0a_g2_1_a_6⟩
  | 7 => exact ⟨ivs_g2_1_a_7, standard_L0a_g2_1_a_7⟩
  | _ + 8 => omega

end Koala7000.Anchor25QCert
