import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG10
import ProximityPrize.SubmissionLower.RouteStats7039AG6
import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.RouteStats7039AG8
import ProximityPrize.SubmissionLower.RouteStats7039AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2030_4_2
def book : Nat → BankSpec
  | 0 => ⟨323, 97, 48, 4200000, 1520⟩
  | 1 => ⟨287, 83, 38, 3200000, 2370⟩
  | 2 => ⟨239, 75, 34, 3200000, 2314⟩
  | 3 => ⟨217, 68, 31, 3200000, 2285⟩
  | 4 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨323, 97, 48, 4200000, 1520⟩
theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 293, 18, 526312, 581007, 0, 0, 1⟩, ⟨1, 259, 15, 581008, 659738, 0, 0, 2⟩, ⟨2, 220, 12, 659739, 767522, 0, 0, 2⟩, ⟨3, 206, 11, 767523, 884918, 0, 0, 0⟩, ⟨4, 184, 9, 884919, 1050795, 1447984016, 1138276199, 0⟩, ⟨4, 139, 1, 1050796, 6000000, 174649213658, 174750885766, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_48,tailRank_97_48)
  | 1 => (baseRank_83_38,tailRank_83_38)
  | 2 => (baseRank_75_34,tailRank_75_34)
  | 3 => (baseRank_68_31,tailRank_68_31)
  | 4 => (baseRank_66_30,tailRank_66_30)
  | _ => (baseRank_97_48,tailRank_97_48)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_97_48.symm
  | 1, _ => rank_eq_83_38.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_68_31.symm
  | 4, _ => rank_eq_66_30.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (674975, 124876500, 42535675, 27509869100)
  | 1 => (442221, 72363083, 23775518, 14147143439)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (223744, 27954928, 9821536, 4146890448)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | _ => (674975, 124876500, 42535675, 27509869100)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_323_97_48.symm
  | 1, _ => scalarA_287_83_38.symm
  | 2, _ => scalarA_239_75_34.symm
  | 3, _ => scalarA_217_68_31.symm
  | 4, _ => scalarA_191_66_30.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_95_47,tailRank_95_47)
  | 1 => (baseRank_81_37,tailRank_81_37)
  | 2 => (baseRank_73_33,tailRank_73_33)
  | 3 => (baseRank_66_30,tailRank_66_30)
  | 4 => (baseRank_64_29,tailRank_64_29)
  | _ => (baseRank_95_47,tailRank_95_47)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_95_47.symm
  | 1, _ => rank_eq_81_37.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_66_30.symm
  | 4, _ => rank_eq_64_29.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (640920, 116987696, 39562992, 25445102984)
  | 1 => (416385, 67103250, 21847321, 12931477140)
  | 2 => (278103, 37587816, 13104399, 6035401064)
  | 3 => (207607, 25424402, 8844858, 3700421578)
  | 4 => (168480, 18349830, 6935640, 2355560730)
  | _ => (640920, 116987696, 39562992, 25445102984)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_319_95_47.symm
  | 1, _ => scalarA_283_81_37.symm
  | 2, _ => scalarA_235_73_33.symm
  | 3, _ => scalarA_213_66_30.symm
  | 4, _ => scalarA_187_64_29.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 5 book 391 2030 hMaxLo (323, 109, 54, 4200000) 4 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_4_2

namespace block2030_5_2
def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 290, 16, 657383, 772453, 0, 0, 2⟩, ⟨0, 293, 16, 772454, 832031, 8452898996, 4371178784, 0⟩, ⟨1, 185, 10, 832032, 917635, 24423592373, 23686966314, 0⟩, ⟨1, 185, 9, 917636, 1059305, 15153502093, 15106638516, 0⟩, ⟨1, 187, 8, 1059306, 1268478, 14174129079, 13570029524, 0⟩, ⟨1, 137, 1, 1268479, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47,tailRank_100_47)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_100_47,tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_305_100_47.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_46,tailRank_98_46)
  | 1 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_98_46,tailRank_98_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_98_46.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (627732, 109018615, 39796874, 22386001723)
  | 1 => (190320, 20850544, 8419488, 2673187712)
  | _ => (627732, 109018615, 39796874, 22386001723)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_300_98_46.symm
  | 1, _ => scalarA_186_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 391 2030 hMaxLo (323, 109, 54, 4200000) 5 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_5_2

namespace block2030_6_2
def book : Nat → BankSpec
  | 0 => ⟨306, 99, 47, 3200000, 2405⟩
  | 1 => ⟨289, 101, 45, 3200000, 2390⟩
  | 2 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨306, 99, 47, 3200000, 2405⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 300, 16, 788454, 904845, 17237722480, 13020627041, 0⟩, ⟨1, 282, 14, 904846, 1000269, 0, 0, 0⟩, ⟨2, 191, 9, 1000270, 1158204, 25280118703, 24590058371, 0⟩, ⟨2, 193, 8, 1158205, 1388671, 19293794610, 18675132671, 0⟩, ⟨2, 141, 1, 1388672, 6000000, 133117030315, 133193984220, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_47,tailRank_99_47)
  | 1 => (baseRank_101_45,tailRank_101_45)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_99_47,tailRank_99_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_99_47.symm
  | 1, _ => rank_eq_101_45.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (655080, 115898704, 41993128, 24263804072)
  | 1 => (627969, 106011830, 40786429, 21038027780)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (655080, 115898704, 41993128, 24263804072)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_306_99_47.symm
  | 1, _ => scalarA_289_101_45.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_46,tailRank_97_46)
  | 1 => (baseRank_99_44,tailRank_99_44)
  | 2 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_97_46,tailRank_97_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_97_46.symm
  | 1, _ => rank_eq_99_44.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (617110, 107031314, 38755918, 21968006424)
  | 1 => (590940, 97702080, 37609110, 18987887100)
  | 2 => (189072, 20618416, 8362544, 2630011904)
  | _ => (617110, 107031314, 38755918, 21968006424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_300_97_46.symm
  | 1, _ => scalarA_283_99_44.symm
  | 2, _ => scalarA_185_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2030 hMaxLo (323, 109, 54, 4200000) 6 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_6_2

namespace block2030_7_2
def book : Nat → BankSpec
  | 0 => ⟨305, 105, 52, 4200000, 1510⟩
  | 1 => ⟨259, 101, 48, 3200000, 2360⟩
  | 2 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 105, 52, 4200000, 1510⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 304, 15, 919525, 1019778, 0, 0, 0⟩, ⟨1, 267, 13, 1019779, 1156481, 34886320358, 32189874054, 0⟩, ⟨2, 193, 8, 1156482, 1370146, 27484682249, 26864298557, 0⟩, ⟨2, 195, 7, 1370147, 1683570, 1258216584, 721235179, 0⟩, ⟨2, 166, 2, 1683571, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52,tailRank_105_52)
  | 1 => (baseRank_101_48,tailRank_101_48)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_105_52,tailRank_105_52)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_101_48.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725517, 129003696, 49300335, 26995644234)
  | 1 => (554337, 85197672, 36019949, 15243875010)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (725517, 129003696, 49300335, 26995644234)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_305_105_52.symm
  | 1, _ => scalarA_259_101_48.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51,tailRank_103_51)
  | 1 => (baseRank_99_47,tailRank_99_47)
  | 2 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_103_51,tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_99_47.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (682110, 118565876, 45458842, 24247327962)
  | 1 => (517704, 77502112, 32959576, 13498585688)
  | 2 => (187824, 20387536, 8305600, 2587299104)
  | _ => (682110, 118565876, 45458842, 24247327962)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_298_103_51.symm
  | 1, _ => scalarA_252_99_47.symm
  | 2, _ => scalarA_184_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2030 hMaxLo (323, 109, 54, 4200000) 7 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_7_2

namespace block2030_8_2
def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 227, 11, 1050596, 1077562, 0, 0, 0⟩, ⟨0, 224, 10, 1077563, 1222669, 0, 0, 0⟩, ⟨1, 196, 8, 1222670, 1433783, 5387032811, 4803557881, 0⟩, ⟨1, 188, 6, 1433784, 1747743, 53860644833, 53257580283, 0⟩, ⟨1, 141, 1, 1747744, 6000000, 83148784851, 83299963502, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38,tailRank_83_38)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_83_38,tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_223_83_38.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_37,tailRank_81_37)
  | 1 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_81_37,tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_81_37.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (300105, 38091390, 15608253, 5648221200)
  | 1 => (186576, 20157904, 8248656, 2545046816)
  | _ => (300105, 38091390, 15608253, 5648221200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_215_81_37.symm
  | 1, _ => scalarA_183_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 391 2030 hMaxLo (323, 109, 54, 4200000) 8 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_8_2

end Koala7000.Anchor25QCert
