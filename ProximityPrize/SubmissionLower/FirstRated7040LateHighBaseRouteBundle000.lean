import ProximityPrize.SubmissionLower.FirstRated7040LateHighBaseRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040LateHighBaseRouteCore
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighBaseRoute7040

open Koala7000.Anchor25QCert.UpperLow7040
open Koala7000.Anchor25QCert.TailLow7040
namespace R2

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨223, 84, 38, 3200000, 2306⟩
  | 1 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 84, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 227, 10, 1182986, 1718316, 3069799701, 2195899878, 0⟩, ⟨1, 135, 1, 1718317, 6201544, 300760453083, 301248242374, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (baseRank_83_38, tailRank_83_38)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => rank_eq_83_38.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333606, 43918069, 17982354, 6754074041)
  | 1 => (327405, 43027595, 17461470, 6612745295)
  | _ => (333606, 43918069, 17982354, 6754074041)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_223_84_38.symm
  | 1, _ => groupStats_223_83_38.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_82_37, tailRank_82_37)
  | 1 => (baseRank_81_37, tailRank_81_37)
  | _ => (baseRank_82_37, tailRank_82_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_82_37.symm
  | 1, _ => rank_eq_81_37.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (304152, 38520239, 15988576, 5690730679)
  | 1 => (298395, 37723740, 15516502, 5569176450)
  | _ => (304152, 38520239, 15988576, 5690730679)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_214_82_37.symm
  | 1, _ => groupStats_214_81_37.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 3101 3349 6201544 (384, 129, 62, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 232, 9, 1314057, 2031776, 16058814978, 15268768701, 0⟩, ⟨0, 163, 2, 2031777, 6201544, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6201544 (384, 129, 62, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨191, 71, 32, 3200000, 2262⟩
private def bonds : List AQInterval := [⟨0, 198, 7, 1445128, 2367560, 4351046841, 3972102798, 0⟩, ⟨0, 149, 2, 2367561, 6201544, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 1 book 3101 3349 6201544 (384, 129, 62, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

end R2

end Koala7000.Anchor25QCert.LateHighBaseRoute7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighBaseRoute7040

open Koala7000.Anchor25QCert.TailLow7040
namespace R3

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨381, 104, 50, 4100000, 1933⟩
  | 1 => ⟨381, 103, 50, 4200000, 639⟩
  | 2 => ⟨381, 104, 50, 4100000, 798⟩
  | 3 => ⟨191, 55, 25, 3200000, 2246⟩
  | _ => ⟨381, 104, 50, 4100000, 1933⟩
private def bonds : List AQInterval := [⟨0, 330, 14, 655352, 696645, 126082387860, 122492358942, 0⟩, ⟨1, 331, 14, 696646, 717292, 43003657242, 37940716242, 0⟩, ⟨2, 331, 14, 717293, 737939, 0, 0, 0⟩, ⟨0, 330, 14, 737940, 820527, 0, 0, 0⟩, ⟨0, 330, 14, 820528, 985702, 0, 0, 0⟩, ⟨3, 169, 6, 985703, 1997791, 0, 0, 0⟩, ⟨3, 192, 3, 1997792, 6201544, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_50, tailRank_104_50)
  | 1 => (baseRank_103_50, tailRank_103_50)
  | 2 => (baseRank_104_50, tailRank_104_50)
  | 3 => (baseRank_55_25, tailRank_55_25)
  | _ => (baseRank_104_50, tailRank_104_50)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_104_50.symm
  | 1, _ => rank_eq_103_50.symm
  | 2, _ => rank_eq_104_50.symm
  | 3, _ => rank_eq_55_25.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (925650, 199745920, 62667440, 51719792410)
  | 1 => (910197, 196197255, 61060328, 50784970383)
  | 2 => (925650, 199745920, 62667440, 51719792410)
  | 3 => (132587, 14430221, 4712500, 1878510751)
  | _ => (925650, 199745920, 62667440, 51719792410)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_381_104_50.symm
  | 1, _ => groupStats_381_103_50.symm
  | 2, _ => groupStats_381_104_50.symm
  | 3, _ => groupStats_191_55_25.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_49, tailRank_101_49)
  | 1 => (baseRank_100_49, tailRank_100_49)
  | 2 => (baseRank_101_49, tailRank_101_49)
  | 3 => (baseRank_52_24, tailRank_52_24)
  | _ => (baseRank_101_49, tailRank_101_49)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_101_49.symm
  | 1, _ => rank_eq_100_49.symm
  | 2, _ => rank_eq_101_49.symm
  | 3, _ => rank_eq_52_24.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (865225, 183923250, 56920550, 46974167650)
  | 1 => (850200, 180529050, 55403025, 46092781150)
  | 2 => (865225, 183923250, 56920550, 46974167650)
  | 3 => (116725, 12328625, 3928500, 1561392625)
  | _ => (865225, 183923250, 56920550, 46974167650)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_376_101_49.symm
  | 1, _ => groupStats_376_100_49.symm
  | 2, _ => groupStats_376_101_49.symm
  | 3, _ => groupStats_186_52_24.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 3101 3349 6201544 (384, 129, 62, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

end R3

end Koala7000.Anchor25QCert.LateHighBaseRoute7040

end BundlePiece1
