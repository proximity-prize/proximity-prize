import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG10
import ProximityPrize.SubmissionLower.RouteStats7039AG5
import ProximityPrize.SubmissionLower.RouteStats7039AG6
import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.RouteStats7039AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2600_5_3
def book : Nat → BankSpec
  | 0 => ⟨269, 77, 38, 3200000, 2346⟩
  | 1 => ⟨259, 70, 34, 3200000, 2329⟩
  | 2 => ⟨191, 55, 25, 3200000, 2246⟩
  | 3 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨269, 77, 38, 3200000, 2346⟩
theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 236, 10, 655352, 770624, 32061232212, 30622974714, 0⟩, ⟨1, 229, 9, 770625, 903902, 6410046667, 5397595597, 0⟩, ⟨0, 241, 9, 903903, 1024569, 11674636454, 10518000291, 0⟩, ⟨2, 173, 6, 1024570, 1210378, 7579669294, 6943253728, 0⟩, ⟨3, 180, 6, 1210379, 1472963, 12091129282, 11680633776, 0⟩, ⟨3, 137, 1, 1472964, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_77_38,tailRank_77_38)
  | 1 => (baseRank_70_34,tailRank_70_34)
  | 2 => (baseRank_55_25,tailRank_55_25)
  | 3 => (baseRank_66_30,tailRank_66_30)
  | _ => (baseRank_77_38,tailRank_77_38)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_77_38.symm
  | 1, _ => rank_eq_70_34.symm
  | 2, _ => rank_eq_55_25.symm
  | 3, _ => rank_eq_66_30.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (361140, 55322540, 18072860, 10134431840)
  | 1 => (291375, 42692265, 13265280, 7515886035)
  | 2 => (132587, 14430221, 4712500, 1878510751)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | _ => (361140, 55322540, 18072860, 10134431840)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_269_77_38.symm
  | 1, _ => scalarA_259_70_34.symm
  | 2, _ => scalarA_191_55_25.symm
  | 3, _ => scalarA_191_66_30.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_37,tailRank_74_37)
  | 1 => (baseRank_67_33,tailRank_67_33)
  | 2 => (baseRank_52_24,tailRank_52_24)
  | 3 => (baseRank_63_29,tailRank_63_29)
  | _ => (baseRank_74_37,tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_74_37.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_52_24.symm
  | 3, _ => rank_eq_63_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (329232, 49375775, 15841402, 8870716903)
  | 1 => (263585, 37772385, 11493615, 6516602435)
  | 2 => (116725, 12328625, 3928500, 1561392625)
  | 3 => (163275, 17663275, 6625915, 2254212275)
  | _ => (329232, 49375775, 15841402, 8870716903)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_264_74_37.symm
  | 1, _ => scalarA_254_67_33.symm
  | 2, _ => scalarA_186_52_24.symm
  | 3, _ => scalarA_186_63_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 4 book 391 2600 hMaxLo (323, 109, 54, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_5_3

namespace block2600_6_3
def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨274, 79, 36, 3200000, 2353⟩
  | 2 => ⟨259, 74, 36, 3200000, 2333⟩
  | 3 => ⟨269, 77, 38, 3200000, 2346⟩
  | 4 => ⟨217, 63, 28, 3200000, 2280⟩
  | 5 => ⟨191, 60, 27, 3200000, 2251⟩
  | 6 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
theorem valid : ∀ i : Fin 7, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 277, 12, 786423, 854070, 0, 0, 0⟩, ⟨1, 247, 10, 854071, 902563, 24193161893, 22672065665, 0⟩, ⟨2, 231, 9, 902564, 918326, 0, 0, 0⟩, ⟨3, 240, 9, 918327, 979471, 10378574614, 9174337890, 0⟩, ⟨3, 245, 9, 979472, 1083991, 7005544145, 5736467463, 0⟩, ⟨4, 200, 7, 1083992, 1237018, 0, 0, 0⟩, ⟨5, 181, 6, 1237019, 1472697, 0, 0, 0⟩, ⟨6, 163, 3, 1472698, 2199436, 185752431332, 185516255473, 0⟩, ⟨6, 210, 3, 2199437, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43,tailRank_93_43)
  | 1 => (baseRank_79_36,tailRank_79_36)
  | 2 => (baseRank_74_36,tailRank_74_36)
  | 3 => (baseRank_77_38,tailRank_77_38)
  | 4 => (baseRank_63_28,tailRank_63_28)
  | 5 => (baseRank_60_27,tailRank_60_27)
  | 6 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_93_43,tailRank_93_43)
private theorem hyT : ∀ i, i < 7 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_79_36.symm
  | 2, _ => rank_eq_74_36.symm
  | 3, _ => rank_eq_77_38.symm
  | 4, _ => rank_eq_63_28.symm
  | 5, _ => rank_eq_60_27.symm
  | 6, _ => rank_eq_71_32.symm
  | k + 7, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | 2 => (321789, 47451131, 15469885, 8369284079)
  | 3 => (361140, 55322540, 18072860, 10134431840)
  | 4 => (194706, 24099348, 7916188, 3564468474)
  | 5 => (154224, 16964878, 5963048, 2215853066)
  | 6 => (206580, 23247400, 9406804, 3060776620)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 7 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_300_93_43.symm
  | 1, _ => scalarA_274_79_36.symm
  | 2, _ => scalarA_259_74_36.symm
  | 3, _ => scalarA_269_77_38.symm
  | 4, _ => scalarA_217_63_28.symm
  | 5, _ => scalarA_191_60_27.symm
  | 6, _ => scalarA_191_71_32.symm
  | k + 7, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42,tailRank_90_42)
  | 1 => (baseRank_76_35,tailRank_76_35)
  | 2 => (baseRank_71_35,tailRank_71_35)
  | 3 => (baseRank_74_37,tailRank_74_37)
  | 4 => (baseRank_60_27,tailRank_60_27)
  | 5 => (baseRank_57_26,tailRank_57_26)
  | 6 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_90_42,tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 7) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_76_35.symm
  | 2, _ => rank_eq_71_35.symm
  | 3, _ => rank_eq_74_37.symm
  | 4, _ => rank_eq_60_27.symm
  | 5, _ => rank_eq_57_26.symm
  | 6, _ => rank_eq_68_31.symm
  | k + 7, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (526750, 88911186, 30708622, 17843913304)
  | 1 => (349272, 53245962, 17204418, 9714755358)
  | 2 => (291042, 41835012, 13431888, 7203566778)
  | 3 => (327788, 48994559, 15770399, 8770075879)
  | 4 => (173264, 20801438, 6718208, 2989552986)
  | 5 => (136080, 14463504, 5005278, 1828469664)
  | 6 => (184832, 20114160, 8069984, 2563658448)
  | _ => (526750, 88911186, 30708622, 17843913304)
private theorem hpS : ∀ i, decide (i < 7) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_294_90_42.symm
  | 1, _ => scalarA_268_76_35.symm
  | 2, _ => scalarA_253_71_35.symm
  | 3, _ => scalarA_263_74_37.symm
  | 4, _ => scalarA_211_60_27.symm
  | 5, _ => scalarA_185_57_26.symm
  | 6, _ => scalarA_185_68_31.symm
  | k + 7, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 7 book 391 2600 hMaxLo (323, 109, 54, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 7)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_6_3

namespace block2600_10_3
def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 298, 10, 1310707, 1405323, 18549927687, 15784140687, 0⟩, ⟨0, 302, 10, 1405324, 1469594, 0, 0, 0⟩, ⟨1, 188, 6, 1469595, 1655419, 0, 0, 0⟩, ⟨1, 186, 5, 1655420, 1977313, 41171725487, 40631967252, 0⟩, ⟨1, 184, 4, 1977314, 2513015, 48670272190, 48262416509, 0⟩, ⟨1, 174, 2, 2513016, 6000000, 0, 0, 0⟩]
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
  | 0 => (baseRank_97_46,tailRank_97_46)
  | 1 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_97_46,tailRank_97_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_97_46.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (604890, 103389754, 37968668, 20882797104)
  | 1 => (179968, 19221616, 7851040, 2399870544)
  | _ => (604890, 103389754, 37968668, 20882797104)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_295_97_46.symm
  | 1, _ => scalarA_181_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 391 2600 hMaxLo (323, 109, 54, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_10_3

namespace block2600_11_3
def book : Nat → BankSpec
  | 0 => ⟨305, 109, 50, 4200000, 1514⟩
  | 1 => ⟨259, 101, 48, 3200000, 2360⟩
  | 2 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 109, 50, 4200000, 1514⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 310, 10, 1441778, 1639134, 0, 0, 0⟩, ⟨1, 267, 8, 1639135, 1933201, 0, 0, 0⟩, ⟨2, 182, 4, 1933202, 2373166, 63664777812, 63205646279, 0⟩, ⟨2, 146, 1, 2373167, 6000000, 170105834301, 170070023585, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_50,tailRank_109_50)
  | 1 => (baseRank_101_48,tailRank_101_48)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_109_50,tailRank_109_50)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_50.symm
  | 1, _ => rank_eq_101_48.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (769590, 137543430, 54043510, 28836601560)
  | 1 => (554337, 85197672, 36019949, 15243875010)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (769590, 137543430, 54043510, 28836601560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_305_109_50.symm
  | 1, _ => scalarA_259_101_48.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_49,tailRank_106_49)
  | 1 => (baseRank_98_47,tailRank_98_47)
  | 2 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_106_49,tailRank_106_49)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_49.symm
  | 1, _ => rank_eq_98_47.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701800, 121053975, 47933200, 24476344375)
  | 1 => (499200, 73610576, 31465952, 12621941072)
  | 2 => (178752, 19001520, 7796304, 2360033168)
  | _ => (701800, 121053975, 47933200, 24476344375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_294_106_49.symm
  | 1, _ => scalarA_248_98_47.symm
  | 2, _ => scalarA_180_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2600 hMaxLo (323, 109, 54, 4200000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_11_3

end Koala7000.Anchor25QCert
