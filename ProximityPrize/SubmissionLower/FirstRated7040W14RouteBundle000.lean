import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W14RouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040W14RouteCore
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W14Route7040

open Koala7000.Anchor25QCert.UpperLow7040
open Koala7000.Anchor25QCert.TailLow7040
namespace R2

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 228, 10, 1182837, 1718316, 3236921945, 2049331752, 0⟩, ⟨0, 135, 1, 1718317, 6201544, 300760453083, 301248242374, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_37, tailRank_81_37)
  | _ => (baseRank_81_37, tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (298395, 37723740, 15516502, 5569176450)
  | _ => (298395, 37723740, 15516502, 5569176450)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_214_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3200 6201544 (384, 129, 62, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 232, 9, 1313908, 2031776, 12781976786, 11655722502, 0⟩, ⟨0, 163, 2, 2031777, 6201544, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_37, tailRank_81_37)
  | _ => (baseRank_81_37, tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296685, 37357800, 15424751, 5490865290)
  | _ => (296685, 37357800, 15424751, 5490865290)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_213_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3200 6201544 (384, 129, 62, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
private def bonds : List AQInterval := [⟨0, 198, 7, 1444979, 2367560, 2650153931, 2108657993, 0⟩, ⟨0, 149, 2, 2367561, 6201544, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182832, 19476496, 8077824, 2421028064)
  | _ => (182832, 19476496, 8077824, 2421028064)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_180_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 3101 3200 6201544 (384, 129, 62, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

end R2

end Koala7000.Anchor25QCert.W14Route7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W14Route7040

open Koala7000.Anchor25QCert.UpperLow7040
open Koala7000.Anchor25QCert.TailLow7040
namespace R3

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨377, 104, 50, 4100000, 2081⟩
  | 1 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨377, 104, 50, 4100000, 2081⟩
private def bonds : List AQInterval := [⟨0, 330, 14, 655352, 985702, 70161166328, 65021664894, 0⟩, ⟨1, 169, 6, 985703, 1997791, 0, 0, 0⟩, ⟨1, 192, 3, 1997792, 6201544, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_50, tailRank_104_50)
  | 1 => (baseRank_55_25, tailRank_55_25)
  | _ => (baseRank_104_50, tailRank_104_50)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_104_50.symm
  | 1, _ => rank_eq_55_25.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (914430, 195487930, 61891900, 50103871180)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | _ => (914430, 195487930, 61891900, 50103871180)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_377_104_50.symm
  | 1, _ => groupStats_191_55_25.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_49, tailRank_101_49)
  | 1 => (baseRank_52_24, tailRank_52_24)
  | _ => (baseRank_101_49, tailRank_101_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_101_49.symm
  | 1, _ => rank_eq_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (854625, 179953550, 56208850, 45487501750)
  | 1 => (116725, 12328625, 3928500, 1561392625)
  | _ => (854625, 179953550, 56208850, 45487501750)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_372_101_49.symm
  | 1, _ => groupStats_186_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3200 6201544 (384, 129, 62, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨360, 100, 47, 4100000, 1898⟩
  | 1 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨360, 100, 47, 4100000, 1898⟩
private def bonds : List AQInterval := [⟨0, 321, 13, 786423, 1107127, 31756320544, 27592900556, 0⟩, ⟨1, 163, 5, 1107128, 2205428, 36383582895, 36213478320, 0⟩, ⟨1, 194, 3, 2205429, 6201544, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_55_25, tailRank_55_25)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_55_25.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (806112, 164689416, 52392280, 40318328664)
  | 1 => (132587, 14430221, 4712500, 1878510751)
  | _ => (806112, 164689416, 52392280, 40318328664)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_100_47.symm
  | 1, _ => groupStats_191_55_25.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_46, tailRank_97_46)
  | 1 => (baseRank_52_24, tailRank_52_24)
  | _ => (baseRank_97_46, tailRank_97_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_97_46.symm
  | 1, _ => rank_eq_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (749086, 150253454, 47258218, 36155316444)
  | 1 => (116000, 12193775, 3903550, 1536310525)
  | _ => (749086, 150253454, 47258218, 36155316444)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_354_97_46.symm
  | 1, _ => groupStats_185_52_24.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3200 6201544 (384, 129, 62, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 129, 62, 4200000, 1613⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨384, 129, 62, 4200000, 1613⟩
private def bonds : List AQInterval := [⟨0, 378, 13, 1310707, 1629111, 5720957658, 939605979, 0⟩, ⟨1, 166, 4, 1629112, 3050893, 82722709152, 82517579649, 0⟩, ⟨1, 198, 3, 3050894, 6201544, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_129_62, tailRank_129_62)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_129_62, tailRank_129_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_129_62.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1373022, 306366690, 114703302, 80603311488)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (1373022, 306366690, 114703302, 80603311488)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_129_62.symm
  | 1, _ => groupStats_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_126_61, tailRank_126_61)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_126_61, tailRank_126_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_126_61.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1276704, 277562065, 104186474, 71134518125)
  | 1 => (179968, 19221616, 7851040, 2399870544)
  | _ => (1276704, 277562065, 104186474, 71134518125)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_374_126_61.symm
  | 1, _ => groupStats_181_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3200 6201544 (384, 129, 62, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

end R3

end Koala7000.Anchor25QCert.W14Route7040

end BundlePiece1
