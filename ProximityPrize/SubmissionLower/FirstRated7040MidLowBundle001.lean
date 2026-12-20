import ProximityPrize.SubmissionLower.FirstRated7040MidLowBundle000
import ProximityPrize.SubmissionLower.FirstRated7040MidLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040MidLowCore
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R6H3

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472404⟩
  | 2 => ⟨239, 75, 34, 3200000, 472712⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 252, 7, 388767, 920714, 27807859203, 26217327453, 0⟩, ⟨1, 198, 5, 920715, 1229945, 0, 0, 0⟩, ⟨2, 199, 5, 1229946, 1559501, 0, 0, 0⟩, ⟨3, 185, 1, 1559502, 3309790, 414553395085, 414420613274, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_40, tailRank_87_40)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_87_40, tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_87_40.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500856, 84944128, 28229484, 17192593304)
  | 1 => (252720, 34048144, 11266688, 5477474912)
  | 2 => (252720, 34048144, 11266688, 5477474912)
  | 3 => (252720, 34048144, 11266688, 5477474912)
  | _ => (500856, 84944128, 28229484, 17192593304)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_297_87_40.symm
  | 1, _ => groupStats_236_69_31.symm
  | 2, _ => groupStats_236_69_31.symm
  | 3, _ => groupStats_236_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 3 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93524⟩
  | 1 => ⟨239, 75, 34, 3200000, 472422⟩
  | 2 => ⟨239, 75, 34, 3200000, 472720⟩
  | 3 => ⟨239, 75, 34, 3200000, 472717⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 93524⟩
private def bonds : List AQInterval := [⟨0, 192, 5, 519838, 971854, 65460911625, 64861905321, 0⟩, ⟨1, 199, 5, 971855, 1272320, 149411635, 0, 0⟩, ⟨2, 200, 5, 1272321, 1587638, 0, 0, 0⟩, ⟨3, 200, 4, 1587639, 2060354, 38815241490, 38509297410, 0⟩, ⟨4, 200, 2, 2060355, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | 4 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | 4, _ => rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251472, 33753616, 11209744, 5407966304)
  | 1 => (251472, 33753616, 11209744, 5407966304)
  | 2 => (251472, 33753616, 11209744, 5407966304)
  | 3 => (251472, 33753616, 11209744, 5407966304)
  | 4 => (251472, 33753616, 11209744, 5407966304)
  | _ => (251472, 33753616, 11209744, 5407966304)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_235_69_31.symm
  | 1, _ => groupStats_235_69_31.symm
  | 2, _ => groupStats_235_69_31.symm
  | 3, _ => groupStats_235_69_31.symm
  | 4, _ => groupStats_235_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 4 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 472373⟩
  | 2 => ⟨239, 75, 34, 3200000, 472670⟩
  | 3 => ⟨239, 75, 34, 3200000, 472824⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 198, 5, 650909, 1143875, 11802887248, 11210537893, 0⟩, ⟨1, 205, 5, 1143876, 1442914, 0, 0, 0⟩, ⟨2, 206, 5, 1442915, 1797885, 0, 0, 0⟩, ⟨3, 192, 3, 1797886, 2460861, 110197855365, 109967963781, 0⟩, ⟨0, 202, 2, 2460862, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250224, 33460336, 11152800, 5339045504)
  | 1 => (250224, 33460336, 11152800, 5339045504)
  | 2 => (250224, 33460336, 11152800, 5339045504)
  | 3 => (250224, 33460336, 11152800, 5339045504)
  | _ => (250224, 33460336, 11152800, 5339045504)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_234_69_31.symm
  | 1, _ => groupStats_234_69_31.symm
  | 2, _ => groupStats_234_69_31.symm
  | 3, _ => groupStats_234_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 5 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 209990⟩
  | 1 => ⟨239, 75, 34, 3200000, 140168⟩
  | 2 => ⟨239, 75, 34, 3200000, 472671⟩
  | 3 => ⟨239, 75, 34, 3200000, 472728⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 209990⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 781980, 1278632, 17537711625, 16944650793, 0⟩, ⟨1, 210, 5, 1278633, 1551470, 0, 0, 0⟩, ⟨2, 209, 5, 1551471, 1913014, 0, 0, 0⟩, ⟨3, 207, 4, 1913015, 2386289, 0, 0, 0⟩, ⟨4, 203, 2, 2386290, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | 4 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | 4, _ => rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248976, 33168304, 11095856, 5270710016)
  | 1 => (248976, 33168304, 11095856, 5270710016)
  | 2 => (248976, 33168304, 11095856, 5270710016)
  | 3 => (248976, 33168304, 11095856, 5270710016)
  | 4 => (248976, 33168304, 11095856, 5270710016)
  | _ => (248976, 33168304, 11095856, 5270710016)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_233_69_31.symm
  | 1, _ => groupStats_233_69_31.symm
  | 2, _ => groupStats_233_69_31.symm
  | 3, _ => groupStats_233_69_31.symm
  | 4, _ => groupStats_233_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 6 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 140105⟩
  | 1 => ⟨239, 75, 34, 3200000, 62522⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 472732⟩
  | _ => ⟨239, 75, 34, 3200000, 140105⟩
private def bonds : List AQInterval := [⟨0, 205, 5, 913051, 1374377, 0, 0, 0⟩, ⟨1, 203, 5, 1374378, 1658984, 0, 0, 0⟩, ⟨2, 212, 4, 1658985, 2006835, 29087194780, 28763913710, 0⟩, ⟨3, 209, 4, 2006836, 2435745, 0, 0, 0⟩, ⟨2, 205, 2, 2435746, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (247728, 32877520, 11038912, 5202957344)
  | 1 => (247728, 32877520, 11038912, 5202957344)
  | 2 => (247728, 32877520, 11038912, 5202957344)
  | 3 => (247728, 32877520, 11038912, 5202957344)
  | _ => (247728, 32877520, 11038912, 5202957344)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_232_69_31.symm
  | 1, _ => groupStats_232_69_31.symm
  | 2, _ => groupStats_232_69_31.symm
  | 3, _ => groupStats_232_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 7 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 62196⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472693⟩
  | _ => ⟨323, 109, 54, 4200000, 62196⟩
private def bonds : List AQInterval := [⟨0, 288, 7, 1044122, 1516416, 89353389580, 87038206268, 0⟩, ⟨1, 208, 4, 1516417, 1828570, 48962394780, 48636647943, 0⟩, ⟨2, 217, 4, 1828571, 2187894, 10543188996, 10219912293, 0⟩, ⟨3, 214, 4, 2187895, 2647481, 0, 0, 0⟩, ⟨1, 206, 2, 2647482, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (728962, 132949440, 48668204, 28664206558)
  | 1 => (246480, 32587984, 10981968, 5135784992)
  | 2 => (246480, 32587984, 10981968, 5135784992)
  | 3 => (246480, 32587984, 10981968, 5135784992)
  | _ => (728962, 132949440, 48668204, 28664206558)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_315_103_51.symm
  | 1, _ => groupStats_231_69_31.symm
  | 2, _ => groupStats_231_69_31.symm
  | 3, _ => groupStats_231_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93096⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472738⟩
  | _ => ⟨323, 109, 54, 4200000, 93096⟩
private def bonds : List AQInterval := [⟨0, 291, 7, 1175193, 1564063, 0, 0, 0⟩, ⟨1, 209, 4, 1564064, 1878814, 50223188996, 49894989493, 0⟩, ⟨2, 218, 4, 1878815, 2236911, 11915983229, 11590246714, 0⟩, ⟨3, 214, 4, 2236912, 2663479, 0, 0, 0⟩, ⟨1, 208, 2, 2663480, 3309790, 229077983015, 228884019931, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726206, 132081300, 48479418, 28390742458)
  | 1 => (245232, 32299696, 10925024, 5069190464)
  | 2 => (245232, 32299696, 10925024, 5069190464)
  | 3 => (245232, 32299696, 10925024, 5069190464)
  | _ => (726206, 132081300, 48479418, 28390742458)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_314_103_51.symm
  | 1, _ => groupStats_230_69_31.symm
  | 2, _ => groupStats_230_69_31.symm
  | 3, _ => groupStats_230_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 9 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472713⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 6, 1306264, 1650428, 60389618688, 58801545243, 0⟩, ⟨1, 212, 4, 1650429, 1965840, 28911194780, 28587935545, 0⟩, ⟨2, 221, 4, 1965841, 2298805, 16111166041, 15778085423, 0⟩, ⟨3, 216, 4, 2298806, 2729715, 0, 0, 0⟩, ⟨2, 208, 2, 2729716, 3309790, 211490788735, 211301278403, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_44, tailRank_94_44)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_94_44, tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_94_44.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571455, 97276635, 34766235, 19621311345)
  | 1 => (243984, 32012656, 10868080, 5003171264)
  | 2 => (243984, 32012656, 10868080, 5003171264)
  | 3 => (243984, 32012656, 10868080, 5003171264)
  | _ => (571455, 97276635, 34766235, 19621311345)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_295_94_44.symm
  | 1, _ => groupStats_229_69_31.symm
  | 2, _ => groupStats_229_69_31.symm
  | 3, _ => groupStats_229_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472377⟩
  | 3 => ⟨239, 75, 34, 3200000, 472693⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1437335, 1825964, 39626291355, 38940093132, 0⟩, ⟨1, 217, 4, 1825965, 2150277, 10287188996, 9963944053, 0⟩, ⟨2, 221, 4, 2150278, 2501034, 0, 0, 0⟩, ⟨3, 221, 4, 2501035, 2979856, 0, 0, 0⟩, ⟨4, 211, 2, 2979857, 3309790, 202303585870, 202114077920, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_82_40, tailRank_82_40)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | 4 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_82_40, tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_82_40.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | 4, _ => rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (410779, 64233142, 21864357, 11962663726)
  | 1 => (242736, 31726864, 10811136, 4937724896)
  | 2 => (242736, 31726864, 10811136, 4937724896)
  | 3 => (242736, 31726864, 10811136, 4937724896)
  | 4 => (242736, 31726864, 10811136, 4937724896)
  | _ => (410779, 64233142, 21864357, 11962663726)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_273_82_40.symm
  | 1, _ => groupStats_228_69_31.symm
  | 2, _ => groupStats_228_69_31.symm
  | 3, _ => groupStats_228_69_31.symm
  | 4, _ => groupStats_228_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 11 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472737⟩
  | 3 => ⟨239, 75, 34, 3200000, 472675⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 215, 4, 1568406, 1998797, 52741905805, 52262654464, 0⟩, ⟨1, 222, 4, 1998798, 2325459, 0, 0, 0⟩, ⟨2, 216, 4, 2325460, 2704797, 0, 0, 0⟩, ⟨3, 226, 4, 2704798, 3191567, 0, 0, 0⟩, ⟨0, 212, 2, 3191568, 3309790, 187529188735, 187342651139, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241488, 31442320, 10754192, 4872848864)
  | 1 => (241488, 31442320, 10754192, 4872848864)
  | 2 => (241488, 31442320, 10754192, 4872848864)
  | 3 => (241488, 31442320, 10754192, 4872848864)
  | _ => (241488, 31442320, 10754192, 4872848864)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_227_69_31.symm
  | 1, _ => groupStats_227_69_31.symm
  | 2, _ => groupStats_227_69_31.symm
  | 3, _ => groupStats_227_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 12 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 315031⟩
  | 2 => ⟨239, 75, 34, 3200000, 472718⟩
  | 3 => ⟨239, 75, 34, 3200000, 140237⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 219, 4, 1699477, 2119159, 33598809300, 33121932900, 0⟩, ⟨1, 220, 4, 2119160, 2439027, 0, 0, 0⟩, ⟨2, 219, 4, 2439028, 2842645, 0, 0, 0⟩, ⟨3, 232, 4, 2842646, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240240, 31159024, 10697248, 4808540672)
  | 1 => (240240, 31159024, 10697248, 4808540672)
  | 2 => (240240, 31159024, 10697248, 4808540672)
  | 3 => (240240, 31159024, 10697248, 4808540672)
  | _ => (240240, 31159024, 10697248, 4808540672)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_226_69_31.symm
  | 1, _ => groupStats_226_69_31.symm
  | 2, _ => groupStats_226_69_31.symm
  | 3, _ => groupStats_226_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 93552⟩
  | 2 => ⟨239, 75, 34, 3200000, 315246⟩
  | 3 => ⟨239, 75, 34, 3200000, 210331⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 222, 4, 1830548, 2239598, 13630809300, 13156410180, 0⟩, ⟨1, 224, 4, 2239599, 2567745, 0, 0, 0⟩, ⟨2, 222, 4, 2567746, 2992033, 0, 0, 0⟩, ⟨3, 228, 4, 2992034, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238992, 30876976, 10640304, 4744797824)
  | 1 => (238992, 30876976, 10640304, 4744797824)
  | 2 => (238992, 30876976, 10640304, 4744797824)
  | 3 => (238992, 30876976, 10640304, 4744797824)
  | _ => (238992, 30876976, 10640304, 4744797824)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_225_69_31.symm
  | 1, _ => groupStats_225_69_31.symm
  | 2, _ => groupStats_225_69_31.symm
  | 3, _ => groupStats_225_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 14 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 3950⟩
  | 1 => ⟨323, 109, 54, 4200000, 470255⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 3950⟩
private def bonds : List AQInterval := [⟨0, 218, 4, 1961619, 2379624, 0, 0, 0⟩, ⟨1, 294, 5, 2379625, 2717401, 95765744274, 94702368658, 0⟩, ⟨2, 214, 3, 2717402, 3147810, 239450955, 21450315, 0⟩, ⟨3, 226, 3, 3147811, 3309790, 23279398255, 23037617315, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_103_51, tailRank_103_51)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_103_51.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237744, 30596176, 10583360, 4681617824)
  | 1 => (709670, 126930336, 47346702, 26786168942)
  | 2 => (237744, 30596176, 10583360, 4681617824)
  | 3 => (237744, 30596176, 10583360, 4681617824)
  | _ => (237744, 30596176, 10583360, 4681617824)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_224_69_31.symm
  | 1, _ => groupStats_308_103_51.symm
  | 2, _ => groupStats_224_69_31.symm
  | 3, _ => groupStats_224_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 15 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210253⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 5, 2092690, 2479101, 87668647893, 86340620370, 0⟩, ⟨1, 207, 3, 2479102, 2805373, 73481028915, 73245191859, 0⟩, ⟨2, 216, 3, 2805374, 3223348, 0, 0, 0⟩, ⟨3, 228, 3, 3223349, 3309790, 5276202610, 5038384127, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_44, tailRank_94_44)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_94_44, tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_94_44.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (557685, 93248910, 33907185, 18443161620)
  | 1 => (236496, 30316624, 10526416, 4618998176)
  | 2 => (236496, 30316624, 10526416, 4618998176)
  | 3 => (236496, 30316624, 10526416, 4618998176)
  | _ => (557685, 93248910, 33907185, 18443161620)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_289_94_44.symm
  | 1, _ => groupStats_223_69_31.symm
  | 2, _ => groupStats_223_69_31.symm
  | 3, _ => groupStats_223_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 16 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 27908⟩
  | 1 => ⟨239, 75, 34, 3200000, 472599⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 27908⟩
private def bonds : List AQInterval := [⟨0, 298, 5, 2223761, 2658460, 206372608299, 205244795613, 0⟩, ⟨1, 212, 3, 2658461, 3030609, 61298620120, 61060802828, 0⟩, ⟨2, 228, 3, 3030610, 3309790, 49221776665, 48968206016, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (704158, 125235396, 46969130, 26264973514)
  | 1 => (235248, 30038320, 10469472, 4556936384)
  | 2 => (235248, 30038320, 10469472, 4556936384)
  | _ => (704158, 125235396, 46969130, 26264973514)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_306_103_51.symm
  | 1, _ => groupStats_222_69_31.symm
  | 2, _ => groupStats_222_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93190⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 93190⟩
private def bonds : List AQInterval := [⟨0, 299, 5, 2354832, 2761497, 118071868421, 116976270697, 0⟩, ⟨1, 215, 3, 2761498, 3122375, 2101846545, 1881864081, 0⟩, ⟨2, 225, 3, 3122376, 3309790, 21186602610, 20946810243, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (234000, 29761264, 10412528, 4495429952)
  | 2 => (234000, 29761264, 10412528, 4495429952)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_305_103_51.symm
  | 1, _ => groupStats_221_69_31.symm
  | 2, _ => groupStats_221_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41677⟩
  | 1 => ⟨239, 75, 34, 3200000, 93602⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 41677⟩
private def bonds : List AQInterval := [⟨0, 297, 5, 2485903, 2707291, 107475298679, 106392715012, 0⟩, ⟨1, 213, 3, 2707292, 3043751, 41529028915, 41297155904, 0⟩, ⟨2, 223, 3, 3043752, 3309790, 38962598255, 38718871618, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (232752, 29485456, 10355584, 4434476384)
  | 2 => (232752, 29485456, 10355584, 4434476384)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_304_103_51.symm
  | 1, _ => groupStats_220_69_31.symm
  | 2, _ => groupStats_220_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2616974, 2929368, 87508334021, 86362268466, 0⟩, ⟨1, 225, 3, 2929369, 3289681, 42623389579, 42375764402, 0⟩, ⟨1, 229, 3, 3289682, 3309790, 7119398255, 6879622165, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (231504, 29210896, 10298640, 4374073184)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_303_103_51.symm
  | 1, _ => groupStats_219_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2748045, 3127694, 18057134021, 16602904687, 0⟩, ⟨1, 225, 3, 3127695, 3309790, 20949802610, 20710039621, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (230256, 28937584, 10241696, 4314217856)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_302_103_51.symm
  | 1, _ => groupStats_218_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2879116, 3258047, 0, 0, 0⟩, ⟨1, 228, 3, 3258048, 3309790, 4975402610, 4737621445, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (229008, 28665520, 10184752, 4254907904)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_301_103_51.symm
  | 1, _ => groupStats_217_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 22 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 223, 3, 3010187, 3309790, 38178598255, 37934968883, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227760, 28394704, 10127808, 4196140832)
  | _ => (227760, 28394704, 10127808, 4196140832)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_216_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 3, 3141258, 3309790, 25720989579, 25475461356, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226512, 28125136, 10070864, 4137914144)
  | _ => (226512, 28125136, 10070864, 4137914144)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_215_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3272329, 3309790, 11480985260, 11235509044, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225264, 27856816, 10013920, 4080225344)
  | _ => (225264, 27856816, 10013920, 4080225344)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_214_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 6 - 3 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 6 876 1480 ≤ 3309790) : HasBook d 6 3 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | _ + 26 => omega

end R6H3

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R7H1

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 41652⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472674⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 41652⟩
private def bonds : List AQInterval := [⟨0, 250, 6, 780499, 1374443, 0, 0, 0⟩, ⟨1, 205, 4, 1374444, 1763746, 6494027724, 6020514011, 0⟩, ⟨2, 205, 4, 1763747, 2224594, 0, 0, 0⟩, ⟨3, 190, 1, 2224595, 3309790, 369798193650, 369670394586, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_42, tailRank_86_42)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_86_42, tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_86_42.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487620, 81851790, 27245832, 16398538050)
  | 1 => (244800, 32555850, 10803500, 5170494750)
  | 2 => (244800, 32555850, 10803500, 5170494750)
  | 3 => (244800, 32555850, 10803500, 5170494750)
  | _ => (487620, 81851790, 27245832, 16398538050)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_294_86_42.symm
  | 1, _ => groupStats_233_68_33.symm
  | 2, _ => groupStats_233_68_33.symm
  | 3, _ => groupStats_233_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 6 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472675⟩
  | 3 => ⟨239, 75, 34, 3200000, 472871⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 246, 5, 911570, 1516913, 27880909225, 26907123140, 0⟩, ⟨1, 209, 4, 1516914, 1898733, 5453126014, 4979741438, 0⟩, ⟨2, 208, 4, 1898734, 2379715, 0, 0, 0⟩, ⟨3, 174, 1, 2379716, 3309790, 308169418455, 308059112799, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_42, tailRank_81_42)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_81_42, tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_81_42.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (408975, 64677746, 21522417, 12209407630)
  | 1 => (243576, 32270658, 10748233, 5104045014)
  | 2 => (243576, 32270658, 10748233, 5104045014)
  | 3 => (243576, 32270658, 10748233, 5104045014)
  | _ => (408975, 64677746, 21522417, 12209407630)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_277_81_42.symm
  | 1, _ => groupStats_232_68_33.symm
  | 2, _ => groupStats_232_68_33.symm
  | 3, _ => groupStats_232_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 7 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472651⟩
  | 3 => ⟨239, 75, 34, 3200000, 472853⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1042641, 1631345, 62275058818, 61794624771, 0⟩, ⟨1, 213, 4, 1631346, 2006871, 0, 0, 0⟩, ⟨2, 211, 4, 2006872, 2492918, 0, 0, 0⟩, ⟨3, 189, 2, 2492919, 3309790, 175295632500, 175127987340, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242352, 31986690, 10692966, 5038164438)
  | 1 => (242352, 31986690, 10692966, 5038164438)
  | 2 => (242352, 31986690, 10692966, 5038164438)
  | 3 => (242352, 31986690, 10692966, 5038164438)
  | _ => (242352, 31986690, 10692966, 5038164438)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_231_68_33.symm
  | 1, _ => groupStats_231_68_33.symm
  | 2, _ => groupStats_231_68_33.symm
  | 3, _ => groupStats_231_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472647⟩
  | 2 => ⟨239, 75, 34, 3200000, 472744⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1173712, 1704155, 32103951883, 31627260938, 0⟩, ⟨0, 215, 4, 1704156, 2047114, 0, 0, 0⟩, ⟨1, 212, 4, 2047115, 2514941, 0, 0, 0⟩, ⟨2, 206, 3, 2514942, 3116158, 22837846545, 22615291521, 0⟩, ⟨3, 212, 2, 3116159, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241128, 31703946, 10637699, 4972850574)
  | 1 => (241128, 31703946, 10637699, 4972850574)
  | 2 => (241128, 31703946, 10637699, 4972850574)
  | 3 => (241128, 31703946, 10637699, 4972850574)
  | _ => (241128, 31703946, 10637699, 4972850574)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_230_68_33.symm
  | 1, _ => groupStats_230_68_33.symm
  | 2, _ => groupStats_230_68_33.symm
  | 3, _ => groupStats_230_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 9 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472727⟩
  | 2 => ⟨239, 75, 34, 3200000, 472631⟩
  | 3 => ⟨239, 75, 34, 3200000, 472731⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 1304783, 1866525, 20639148975, 20163880382, 0⟩, ⟨1, 206, 4, 1866526, 2253399, 0, 0, 0⟩, ⟨2, 217, 4, 2253400, 2733644, 0, 0, 0⟩, ⟨3, 210, 3, 2733645, 3309790, 8725842135, 8503287111, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239904, 31422426, 10582432, 4908100974)
  | 1 => (239904, 31422426, 10582432, 4908100974)
  | 2 => (239904, 31422426, 10582432, 4908100974)
  | 3 => (239904, 31422426, 10582432, 4908100974)
  | _ => (239904, 31422426, 10582432, 4908100974)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_229_68_33.symm
  | 1, _ => groupStats_229_68_33.symm
  | 2, _ => groupStats_229_68_33.symm
  | 3, _ => groupStats_229_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315227⟩
  | 2 => ⟨239, 75, 34, 3200000, 140278⟩
  | 3 => ⟨239, 75, 34, 3200000, 472715⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 4, 1435854, 1999009, 5445750173, 4972366511, 0⟩, ⟨1, 210, 4, 1999010, 2415588, 0, 0, 0⟩, ⟨2, 219, 4, 2415589, 2889718, 0, 0, 0⟩, ⟨3, 213, 3, 2889719, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238680, 31142130, 10527165, 4843913190)
  | 1 => (238680, 31142130, 10527165, 4843913190)
  | 2 => (238680, 31142130, 10527165, 4843913190)
  | 3 => (238680, 31142130, 10527165, 4843913190)
  | _ => (238680, 31142130, 10527165, 4843913190)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_228_68_33.symm
  | 1, _ => groupStats_228_68_33.symm
  | 2, _ => groupStats_228_68_33.symm
  | 3, _ => groupStats_228_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 11 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 8497⟩
  | 1 => ⟨239, 75, 34, 3200000, 315230⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472735⟩
  | _ => ⟨239, 75, 34, 3200000, 8497⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 1566925, 2075398, 0, 0, 0⟩, ⟨1, 200, 3, 2075399, 2500205, 74517833319, 74283616023, 0⟩, ⟨2, 213, 3, 2500206, 2978175, 0, 0, 0⟩, ⟨3, 214, 3, 2978176, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237456, 30863058, 10471898, 4780284774)
  | 1 => (237456, 30863058, 10471898, 4780284774)
  | 2 => (237456, 30863058, 10471898, 4780284774)
  | 3 => (237456, 30863058, 10471898, 4780284774)
  | _ => (237456, 30863058, 10471898, 4780284774)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_227_68_33.symm
  | 1, _ => groupStats_227_68_33.symm
  | 2, _ => groupStats_227_68_33.symm
  | 3, _ => groupStats_227_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 12 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315216⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472744⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 5, 1697996, 2163370, 59147397506, 57822908401, 0⟩, ⟨1, 202, 3, 2163371, 2580949, 57285837726, 57055507854, 0⟩, ⟨2, 215, 3, 2580950, 3051494, 4850428244, 4495295452, 0⟩, ⟨3, 215, 3, 3051495, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_46, tailRank_93_46)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_93_46, tailRank_93_46)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_93_46.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556104, 93696568, 33537696, 18706698608)
  | 1 => (236232, 30585210, 10416631, 4717213278)
  | 2 => (236232, 30585210, 10416631, 4717213278)
  | 3 => (236232, 30585210, 10416631, 4717213278)
  | _ => (556104, 93696568, 33537696, 18706698608)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_292_93_46.symm
  | 1, _ => groupStats_226_68_33.symm
  | 2, _ => groupStats_226_68_33.symm
  | 3, _ => groupStats_226_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315172⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 5, 1829067, 2303286, 170366987577, 168703214348, 0⟩, ⟨1, 206, 3, 2303287, 2720364, 63615420120, 63377315400, 0⟩, ⟨2, 222, 3, 2720365, 3207894, 28485789579, 28239918348, 0⟩, ⟨3, 218, 3, 3207895, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | 3 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | 3, _ => rank_eq_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (700336, 125451404, 46290218, 26544247964)
  | 1 => (235008, 30308586, 10361364, 4654696254)
  | 2 => (235008, 30308586, 10361364, 4654696254)
  | 3 => (235008, 30308586, 10361364, 4654696254)
  | _ => (700336, 125451404, 46290218, 26544247964)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_309_102_53.symm
  | 1, _ => groupStats_225_68_33.symm
  | 2, _ => groupStats_225_68_33.symm
  | 3, _ => groupStats_225_68_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 14 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 303, 5, 1960138, 2449604, 149062249700, 147400490276, 0⟩, ⟨1, 211, 3, 2449605, 2839915, 10284237726, 10059738990, 0⟩, ⟨1, 225, 3, 2839916, 3309790, 33788176665, 33536520747, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (697632, 124615868, 46106788, 26286067340)
  | 1 => (233784, 30033186, 10306097, 4592731254)
  | _ => (697632, 124615868, 46106788, 26286067340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_308_102_53.symm
  | 1, _ => groupStats_224_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 15 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 8576⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 8576⟩
private def bonds : List AQInterval := [⟨0, 289, 5, 2091209, 2616480, 70809268421, 69718138138, 0⟩, ⟨1, 216, 3, 2616481, 3046333, 18497052738, 18140226912, 0⟩, ⟨1, 224, 3, 3046334, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (694928, 123783036, 45923358, 26029555084)
  | 1 => (232560, 29759010, 10250830, 4531315830)
  | _ => (694928, 123783036, 45923358, 26029555084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_307_102_53.symm
  | 1, _ => groupStats_223_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 16 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 27922⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472754⟩
  | _ => ⟨323, 109, 54, 4200000, 27922⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 2222280, 2748214, 0, 0, 0⟩, ⟨1, 222, 3, 2748215, 3185736, 28248989579, 28003147726, 0⟩, ⟨2, 217, 3, 3185737, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (692224, 122952908, 45739928, 25774705788)
  | 1 => (231336, 29486058, 10195563, 4470447534)
  | 2 => (231336, 29486058, 10195563, 4470447534)
  | _ => (692224, 122952908, 45739928, 25774705788)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_306_102_53.symm
  | 1, _ => groupStats_222_68_33.symm
  | 2, _ => groupStats_222_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 18739⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472774⟩
  | _ => ⟨323, 109, 54, 4200000, 18739⟩
private def bonds : List AQInterval := [⟨0, 308, 5, 2353351, 2777008, 0, 0, 0⟩, ⟨1, 223, 3, 2777009, 3215294, 29784985260, 29537238204, 0⟩, ⟨2, 217, 3, 3215295, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_53, tailRank_102_53)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | 2 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_102_53, tailRank_102_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_102_53.symm
  | 1, _ => rank_eq_68_33.symm
  | 2, _ => rank_eq_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (689520, 122125484, 45556498, 25521514044)
  | 1 => (230112, 29214330, 10140296, 4410123918)
  | 2 => (230112, 29214330, 10140296, 4410123918)
  | _ => (689520, 122125484, 45556498, 25521514044)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_305_102_53.symm
  | 1, _ => groupStats_221_68_33.symm
  | 2, _ => groupStats_221_68_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 4, 2484422, 2950462, 85153732121, 84236263829, 0⟩, ⟨1, 222, 3, 2950463, 3309790, 3040934382, 2686026080, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_42, tailRank_86_42)
  | 1 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_86_42, tailRank_86_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_86_42.symm
  | 1, _ => rank_eq_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462465, 74607150, 25808084, 14311729560)
  | 1 => (228888, 28943826, 10085029, 4350342534)
  | _ => (462465, 74607150, 25808084, 14311729560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_281_86_42.symm
  | 1, _ => groupStats_220_68_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 19 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2615493, 3119491, 39485470409, 39126040707, 0⟩, ⟨0, 226, 3, 3119492, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227664, 28674546, 10029762, 4291100934)
  | _ => (227664, 28674546, 10029762, 4291100934)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_219_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 20 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2746564, 3254497, 12300461221, 11944404159, 0⟩, ⟨0, 229, 3, 3254498, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226440, 28406490, 9974495, 4232396670)
  | _ => (226440, 28406490, 9974495, 4232396670)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_218_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 21 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 2877635, 3309790, 11797789579, 11553988703, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225216, 28139658, 9919228, 4174227294)
  | _ => (225216, 28139658, 9919228, 4174227294)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_217_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3008706, 3309790, 9416706975, 9061007679, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223992, 27874050, 9863961, 4116590358)
  | _ => (223992, 27874050, 9863961, 4116590358)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_216_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 3139777, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222768, 27609666, 9808694, 4059483414)
  | _ => (222768, 27609666, 9808694, 4059483414)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_215_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3270848, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_33, tailRank_68_33)
  | _ => (baseRank_68_33, tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 1)
  | 0, _ => rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (221544, 27346506, 9753427, 4002904014)
  | _ => (221544, 27346506, 9753427, 4002904014)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 1)
  | 0, _ => groupStats_214_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 7 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 7 - 1 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 7 876 1480 ≤ 3309790) : HasBook d 7 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | _ + 26 => omega

end R7H1

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R7H2

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 313732⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472734⟩
  | _ => ⟨300, 93, 43, 3200000, 313732⟩
private def bonds : List AQInterval := [⟨0, 245, 6, 649428, 1199404, 0, 0, 0⟩, ⟨1, 202, 4, 1199405, 1578300, 43103183229, 42773577552, 0⟩, ⟨2, 211, 4, 1578301, 1961988, 5227977480, 4900788342, 0⟩, ⟨3, 197, 3, 1961989, 2755646, 85519433319, 85283851137, 0⟩, ⟨1, 206, 2, 2755647, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_41, tailRank_86_41)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_86_41, tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_86_41.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (488796, 82294345, 27291915, 16541205205)
  | 1 => (245421, 32761465, 10818368, 5224658593)
  | 2 => (245421, 32761465, 10818368, 5224658593)
  | 3 => (245421, 32761465, 10818368, 5224658593)
  | _ => (488796, 82294345, 27291915, 16541205205)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_295_86_41.symm
  | 1, _ => groupStats_234_68_32.symm
  | 2, _ => groupStats_234_68_32.symm
  | 3, _ => groupStats_234_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 5 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472674⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 239, 5, 780499, 1374443, 35233543118, 34258297536, 0⟩, ⟨1, 205, 4, 1374444, 1763859, 0, 0, 0⟩, ⟨2, 205, 4, 1763860, 2224740, 0, 0, 0⟩, ⟨3, 190, 1, 2224741, 3309790, 367273393650, 367145907819, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_41, tailRank_81_41)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_81_41, tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_81_41.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (410697, 65156462, 21615118, 12342490678)
  | 1 => (244200, 32475751, 10763302, 5157801517)
  | 2 => (244200, 32475751, 10763302, 5157801517)
  | 3 => (244200, 32475751, 10763302, 5157801517)
  | _ => (410697, 65156462, 21615118, 12342490678)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_278_81_41.symm
  | 1, _ => groupStats_233_68_32.symm
  | 2, _ => groupStats_233_68_32.symm
  | 3, _ => groupStats_233_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 6 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 18720⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472673⟩
  | 3 => ⟨239, 75, 34, 3200000, 472801⟩
  | _ => ⟨239, 75, 34, 3200000, 18720⟩
private def bonds : List AQInterval := [⟨0, 201, 4, 911570, 1516913, 65157566041, 64818400604, 0⟩, ⟨1, 210, 4, 1516914, 1896185, 4031183229, 3706424922, 0⟩, ⟨2, 208, 4, 1896186, 2377344, 0, 0, 0⟩, ⟨3, 189, 2, 2377345, 3309790, 171983632500, 171816398235, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242979, 32191258, 10708236, 5091514648)
  | 1 => (242979, 32191258, 10708236, 5091514648)
  | 2 => (242979, 32191258, 10708236, 5091514648)
  | 3 => (242979, 32191258, 10708236, 5091514648)
  | _ => (242979, 32191258, 10708236, 5091514648)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_232_68_32.symm
  | 1, _ => groupStats_232_68_32.symm
  | 2, _ => groupStats_232_68_32.symm
  | 3, _ => groupStats_232_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 7 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472675⟩
  | 3 => ⟨239, 75, 34, 3200000, 472715⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1042641, 1631345, 52783597423, 52304340910, 0⟩, ⟨1, 213, 4, 1631346, 1987871, 0, 0, 0⟩, ⟨2, 210, 4, 1987872, 2471292, 0, 0, 0⟩, ⟨3, 206, 3, 2471293, 3246691, 38633033319, 38403267981, 0⟩, ⟨0, 210, 2, 3246692, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241758, 31907986, 10653170, 5025795544)
  | 1 => (241758, 31907986, 10653170, 5025795544)
  | 2 => (241758, 31907986, 10653170, 5025795544)
  | 3 => (241758, 31907986, 10653170, 5025795544)
  | _ => (241758, 31907986, 10653170, 5025795544)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_231_68_32.symm
  | 1, _ => groupStats_231_68_32.symm
  | 2, _ => groupStats_231_68_32.symm
  | 3, _ => groupStats_231_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472762⟩
  | 2 => ⟨239, 75, 34, 3200000, 472661⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 207, 4, 1173712, 1726771, 25830840848, 25354928161, 0⟩, ⟨1, 202, 4, 1726772, 2062522, 0, 0, 0⟩, ⟨2, 212, 4, 2062523, 2540781, 0, 0, 0⟩, ⟨1, 206, 3, 2540782, 3182661, 18441046545, 18219036999, 0⟩, ⟨3, 212, 2, 3182662, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240537, 31625935, 10598104, 4960641763)
  | 1 => (240537, 31625935, 10598104, 4960641763)
  | 2 => (240537, 31625935, 10598104, 4960641763)
  | 3 => (240537, 31625935, 10598104, 4960641763)
  | _ => (240537, 31625935, 10598104, 4960641763)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_230_68_32.symm
  | 1, _ => groupStats_230_68_32.symm
  | 2, _ => groupStats_230_68_32.symm
  | 3, _ => groupStats_230_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 9 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472695⟩
  | 2 => ⟨239, 75, 34, 3200000, 472686⟩
  | 3 => ⟨239, 75, 34, 3200000, 472731⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 4, 1304783, 1876237, 10050230311, 9576275406, 0⟩, ⟨1, 207, 4, 1876238, 2269580, 0, 0, 0⟩, ⟨2, 216, 4, 2269581, 2733961, 0, 0, 0⟩, ⟨3, 210, 3, 2733962, 3309790, 4329042135, 4107032589, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239316, 31345105, 10543038, 4896050863)
  | 1 => (239316, 31345105, 10543038, 4896050863)
  | 2 => (239316, 31345105, 10543038, 4896050863)
  | 3 => (239316, 31345105, 10543038, 4896050863)
  | _ => (239316, 31345105, 10543038, 4896050863)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_229_68_32.symm
  | 1, _ => groupStats_229_68_32.symm
  | 2, _ => groupStats_229_68_32.symm
  | 3, _ => groupStats_229_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210255⟩
  | 2 => ⟨239, 75, 34, 3200000, 140373⟩
  | 3 => ⟨239, 75, 34, 3200000, 472717⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 215, 4, 1435854, 1998561, 0, 0, 0⟩, ⟨1, 210, 4, 1998562, 2414971, 0, 0, 0⟩, ⟨2, 211, 4, 2414972, 2891805, 0, 0, 0⟩, ⟨3, 213, 3, 2891806, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238095, 31065496, 10487972, 4832020402)
  | 1 => (238095, 31065496, 10487972, 4832020402)
  | 2 => (238095, 31065496, 10487972, 4832020402)
  | 3 => (238095, 31065496, 10487972, 4832020402)
  | _ => (238095, 31065496, 10487972, 4832020402)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_228_68_32.symm
  | 1, _ => groupStats_228_68_32.symm
  | 2, _ => groupStats_228_68_32.symm
  | 3, _ => groupStats_228_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 11 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210260⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 5, 1566925, 2023960, 0, 0, 0⟩, ⟨1, 199, 3, 2023961, 2428573, 68364237726, 68132533440, 0⟩, ⟨2, 212, 3, 2428574, 2893539, 7707589656, 7352102397, 0⟩, ⟨2, 227, 3, 2893540, 3309790, 11695380955, 11448169055, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_41, tailRank_86_41)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_86_41, tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_86_41.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (475272, 78345337, 26519528, 15388040773)
  | 1 => (236874, 30787108, 10432906, 4768547938)
  | 2 => (236874, 30787108, 10432906, 4768547938)
  | _ => (475272, 78345337, 26519528, 15388040773)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_288_86_41.symm
  | 1, _ => groupStats_227_68_32.symm
  | 2, _ => groupStats_227_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 12 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315192⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472751⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1697996, 2168564, 50895882240, 49572416838, 0⟩, ⟨1, 203, 3, 2168565, 2590577, 54261833319, 54030129033, 0⟩, ⟨2, 216, 3, 2590578, 3062265, 14205439008, 13849145610, 0⟩, ⟨3, 215, 3, 3062266, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_45, tailRank_93_45)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_93_45, tailRank_93_45)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_93_45.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (555611, 93613128, 33492094, 18690080094)
  | 1 => (235653, 30509941, 10377840, 4705631029)
  | 2 => (235653, 30509941, 10377840, 4705631029)
  | 3 => (235653, 30509941, 10377840, 4705631029)
  | _ => (555611, 93613128, 33492094, 18690080094)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_292_93_45.symm
  | 1, _ => groupStats_226_68_32.symm
  | 2, _ => groupStats_226_68_32.symm
  | 3, _ => groupStats_226_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315189⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472736⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 295, 5, 1829067, 2281774, 180710504625, 179543959031, 0⟩, ⟨1, 205, 3, 2281775, 2684717, 57346624515, 57111042333, 0⟩, ⟨2, 221, 3, 2684718, 3159652, 42680980955, 42429924904, 0⟩, ⟨3, 217, 3, 3159653, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | 3 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | 3, _ => rank_eq_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (700336, 125451404, 46290218, 26544247964)
  | 1 => (234432, 30233995, 10322774, 4643267233)
  | 2 => (234432, 30233995, 10322774, 4643267233)
  | 3 => (234432, 30233995, 10322774, 4643267233)
  | _ => (700336, 125451404, 46290218, 26544247964)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_309_102_52.symm
  | 1, _ => groupStats_225_68_32.symm
  | 2, _ => groupStats_225_68_32.symm
  | 3, _ => groupStats_225_68_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 14 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 303, 5, 1960138, 2449604, 149062249700, 147400490276, 0⟩, ⟨1, 212, 3, 2449605, 2868381, 8367203141, 8011634049, 0⟩, ⟨1, 226, 3, 2868382, 3309790, 9752985260, 9507723424, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (697632, 124615868, 46106788, 26286067340)
  | 1 => (233211, 29959270, 10267708, 4581454108)
  | _ => (697632, 124615868, 46106788, 26286067340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_308_102_52.symm
  | 1, _ => groupStats_224_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 15 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 8576⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 8576⟩
private def bonds : List AQInterval := [⟨0, 289, 5, 2091209, 2616480, 70809268421, 69718138138, 0⟩, ⟨1, 216, 3, 2616481, 3046497, 11408379225, 11052432838, 0⟩, ⟨1, 224, 3, 3046498, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (694928, 123783036, 45923358, 26029555084)
  | 1 => (231990, 29685766, 10212642, 4520189212)
  | _ => (694928, 123783036, 45923358, 26029555084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_307_102_52.symm
  | 1, _ => groupStats_223_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 16 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 27922⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472755⟩
  | _ => ⟨323, 109, 54, 4200000, 27922⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 2222280, 2748214, 0, 0, 0⟩, ⟨1, 222, 3, 2748215, 3187730, 23391389579, 23146150372, 0⟩, ⟨2, 217, 3, 3187731, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (692224, 122952908, 45739928, 25774705788)
  | 1 => (230769, 29413483, 10157576, 4459470103)
  | 2 => (230769, 29413483, 10157576, 4459470103)
  | _ => (692224, 122952908, 45739928, 25774705788)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_306_102_52.symm
  | 1, _ => groupStats_222_68_32.symm
  | 2, _ => groupStats_222_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 8568⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472784⟩
  | _ => ⟨323, 109, 54, 4200000, 8568⟩
private def bonds : List AQInterval := [⟨0, 307, 5, 2353351, 2793421, 0, 0, 0⟩, ⟨1, 224, 3, 2793422, 3230841, 26527380955, 26278328960, 0⟩, ⟨2, 217, 3, 3230842, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | 2 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | 1, _ => rank_eq_68_32.symm
  | 2, _ => rank_eq_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (689520, 122125484, 45556498, 25521514044)
  | 1 => (229548, 29142421, 10102510, 4399294339)
  | 2 => (229548, 29142421, 10102510, 4399294339)
  | _ => (689520, 122125484, 45556498, 25521514044)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_305_102_52.symm
  | 1, _ => groupStats_221_68_32.symm
  | 2, _ => groupStats_221_68_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 4, 2484422, 2974033, 75437034806, 74520771991, 0⟩, ⟨1, 223, 3, 2974034, 3309790, 4373798255, 4134362791, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_41, tailRank_86_41)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_86_41, tailRank_86_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_86_41.symm
  | 1, _ => rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461748, 74490997, 25747141, 14289499777)
  | 1 => (228327, 28872580, 10047444, 4339659478)
  | _ => (461748, 74490997, 25747141, 14289499777)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_281_86_41.symm
  | 1, _ => groupStats_220_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 19 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2615493, 3119849, 32330000759, 31971458783, 0⟩, ⟨0, 226, 3, 3119850, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227106, 28603960, 9992378, 4280563078)
  | _ => (227106, 28603960, 9992378, 4280563078)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_219_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 20 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472807⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2746564, 3263764, 3539879726, 3184909524, 0⟩, ⟨1, 217, 3, 3263765, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | 1 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | 1, _ => rank_eq_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225885, 28336561, 9937312, 4222002697)
  | 1 => (225885, 28336561, 9937312, 4222002697)
  | _ => (225885, 28336561, 9937312, 4222002697)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_218_68_32.symm
  | 1, _ => groupStats_218_68_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 2877635, 3309790, 6978589579, 6735386585, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224664, 28070383, 9882246, 4163975893)
  | _ => (224664, 28070383, 9882246, 4163975893)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_217_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3008706, 3309790, 2389506975, 2034679491, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223443, 27805426, 9827180, 4106480224)
  | _ => (223443, 27805426, 9827180, 4106480224)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_216_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3139777, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_32, tailRank_68_32)
  | _ => (baseRank_68_32, tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222222, 27541690, 9772114, 4049513248)
  | _ => (222222, 27541690, 9772114, 4049513248)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_215_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3270848, 3309790, 24693857150, 23840811340, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_52, tailRank_102_52)
  | _ => (baseRank_102_52, tailRank_102_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 2)
  | 0, _ => rank_eq_102_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (670592, 116409228, 44272488, 23795129020)
  | _ => (670592, 116409228, 44272488, 23795129020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 2)
  | 0, _ => groupStats_298_102_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 7 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 7 - 2 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 7 876 1480 ≤ 3309790) : HasBook d 7 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | _ + 26 => omega

end R7H2

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R7H3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93106⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 93106⟩
private def bonds : List AQInterval := [⟨0, 264, 7, 518357, 1094693, 36063789580, 33753643404, 0⟩, ⟨1, 197, 4, 1094694, 1470357, 0, 0, 0⟩, ⟨1, 208, 4, 1470358, 1864830, 0, 0, 0⟩, ⟨1, 183, 1, 1864831, 3309790, 362819000869, 362694933605, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (727376, 133955484, 48124518, 29219004204)
  | 1 => (245632, 32912560, 10806784, 5270383248)
  | _ => (727376, 133955484, 48124518, 29219004204)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_319_102_51.symm
  | 1, _ => groupStats_235_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 4 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 93209⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472718⟩
  | 3 => ⟨239, 75, 34, 3200000, 472790⟩
  | _ => ⟨300, 93, 43, 3200000, 93209⟩
private def bonds : List AQInterval := [⟨0, 248, 6, 649428, 1199404, 0, 0, 0⟩, ⟨1, 200, 4, 1199405, 1588414, 0, 0, 0⟩, ⟨2, 200, 4, 1588415, 1993093, 0, 0, 0⟩, ⟨3, 185, 2, 1993094, 3309790, 189810832500, 189641386548, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_40, tailRank_86_40)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_86_40, tailRank_86_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_86_40.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487531, 82080565, 27185665, 16498328455)
  | 1 => (244416, 32626800, 10752048, 5203229648)
  | 2 => (244416, 32626800, 10752048, 5203229648)
  | 3 => (244416, 32626800, 10752048, 5203229648)
  | _ => (487531, 82080565, 27185665, 16498328455)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_295_86_40.symm
  | 1, _ => groupStats_234_68_31.symm
  | 2, _ => groupStats_234_68_31.symm
  | 3, _ => groupStats_234_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 5 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41732⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472679⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 41732⟩
private def bonds : List AQInterval := [⟨0, 197, 4, 780499, 1374443, 73413566041, 73073376344, 0⟩, ⟨1, 206, 4, 1374444, 1769553, 276019333, 0, 0⟩, ⟨2, 205, 4, 1769554, 2231963, 0, 0, 0⟩, ⟨3, 189, 1, 2231964, 3309790, 359874995085, 359748996813, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243200, 32342256, 10697312, 5136646352)
  | 1 => (243200, 32342256, 10697312, 5136646352)
  | 2 => (243200, 32342256, 10697312, 5136646352)
  | 3 => (243200, 32342256, 10697312, 5136646352)
  | _ => (243200, 32342256, 10697312, 5136646352)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_233_68_31.symm
  | 1, _ => groupStats_233_68_31.symm
  | 2, _ => groupStats_233_68_31.symm
  | 3, _ => groupStats_233_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 6 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472669⟩
  | 3 => ⟨239, 75, 34, 3200000, 472800⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 201, 4, 911570, 1516913, 41408660548, 40930815238, 0⟩, ⟨1, 210, 4, 1516914, 1892348, 0, 0, 0⟩, ⟨2, 208, 4, 1892349, 2373949, 0, 0, 0⟩, ⟨3, 189, 2, 2373950, 3309790, 166463632500, 166297083060, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241984, 32058928, 10642576, 5070630928)
  | 1 => (241984, 32058928, 10642576, 5070630928)
  | 2 => (241984, 32058928, 10642576, 5070630928)
  | 3 => (241984, 32058928, 10642576, 5070630928)
  | _ => (241984, 32058928, 10642576, 5070630928)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_232_68_31.symm
  | 1, _ => groupStats_232_68_31.symm
  | 2, _ => groupStats_232_68_31.symm
  | 3, _ => groupStats_232_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 7 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472687⟩
  | 3 => ⟨239, 75, 34, 3200000, 472727⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 1042641, 1631345, 36964495096, 36487201141, 0⟩, ⟨1, 215, 4, 1631346, 1956968, 0, 0, 0⟩, ⟨2, 209, 4, 1956969, 2429696, 0, 0, 0⟩, ⟨3, 205, 3, 2429697, 3146606, 29586637726, 29359744286, 0⟩, ⟨0, 210, 2, 3146607, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240768, 31776816, 10587840, 5005180944)
  | 1 => (240768, 31776816, 10587840, 5005180944)
  | 2 => (240768, 31776816, 10587840, 5005180944)
  | 3 => (240768, 31776816, 10587840, 5005180944)
  | _ => (240768, 31776816, 10587840, 5005180944)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_231_68_31.symm
  | 1, _ => groupStats_231_68_31.symm
  | 2, _ => groupStats_231_68_31.symm
  | 3, _ => groupStats_231_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472744⟩
  | 2 => ⟨239, 75, 34, 3200000, 472663⟩
  | 3 => ⟨239, 75, 34, 3200000, 472716⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 208, 4, 1173712, 1751752, 12483409895, 12009153124, 0⟩, ⟨1, 203, 4, 1751753, 2109055, 0, 0, 0⟩, ⟨2, 213, 4, 2109056, 2592275, 0, 0, 0⟩, ⟨3, 208, 3, 2592276, 3309382, 14021837726, 13796875294, 0⟩, ⟨4, 212, 2, 3309383, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | 4 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | 4, _ => rank_eq_68_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239552, 31495920, 10533104, 4940293968)
  | 1 => (239552, 31495920, 10533104, 4940293968)
  | 2 => (239552, 31495920, 10533104, 4940293968)
  | 3 => (239552, 31495920, 10533104, 4940293968)
  | 4 => (239552, 31495920, 10533104, 4940293968)
  | _ => (239552, 31495920, 10533104, 4940293968)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_230_68_31.symm
  | 1, _ => groupStats_230_68_31.symm
  | 2, _ => groupStats_230_68_31.symm
  | 3, _ => groupStats_230_68_31.symm
  | 4, _ => groupStats_230_68_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 9 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 7 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315242⟩
  | 2 => ⟨239, 75, 34, 3200000, 315431⟩
  | 3 => ⟨239, 75, 34, 3200000, 472718⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 212, 4, 1304783, 1888984, 0, 0, 0⟩, ⟨1, 207, 4, 1888985, 2293979, 0, 0, 0⟩, ⟨2, 209, 4, 2293980, 2774233, 0, 0, 0⟩, ⟨3, 211, 3, 2774234, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238336, 31216240, 10478368, 4875967568)
  | 1 => (238336, 31216240, 10478368, 4875967568)
  | 2 => (238336, 31216240, 10478368, 4875967568)
  | 3 => (238336, 31216240, 10478368, 4875967568)
  | _ => (238336, 31216240, 10478368, 4875967568)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_229_68_31.symm
  | 1, _ => groupStats_229_68_31.symm
  | 2, _ => groupStats_229_68_31.symm
  | 3, _ => groupStats_229_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315256⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472720⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 5, 1435854, 1953917, 1033944510, 0, 0⟩, ⟨1, 197, 3, 1953918, 2360936, 77743433319, 77508815847, 0⟩, ⟨2, 210, 3, 2360937, 2837129, 0, 0, 0⟩, ⟨3, 212, 3, 2837130, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_40, tailRank_86_40)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_86_40, tailRank_86_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_86_40.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (475969, 78698680, 26526139, 15509093370)
  | 1 => (237120, 30937776, 10423632, 4812199312)
  | 2 => (237120, 30937776, 10423632, 4812199312)
  | 3 => (237120, 30937776, 10423632, 4812199312)
  | _ => (475969, 78698680, 26526139, 15509093370)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_289_86_40.symm
  | 1, _ => groupStats_228_68_31.symm
  | 2, _ => groupStats_228_68_31.symm
  | 3, _ => groupStats_228_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 11 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315238⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472770⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 5, 1566925, 2032130, 75164682240, 73838205990, 0⟩, ⟨1, 199, 3, 2032131, 2440123, 60716237726, 60485482270, 0⟩, ⟨2, 212, 3, 2440124, 2911385, 0, 0, 0⟩, ⟨3, 212, 3, 2911386, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_44, tailRank_93_44)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_93_44, tailRank_93_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_93_44.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556875, 94105500, 33540825, 18850003500)
  | 1 => (235904, 30660528, 10368896, 4748986768)
  | 2 => (235904, 30660528, 10368896, 4748986768)
  | 3 => (235904, 30660528, 10368896, 4748986768)
  | _ => (556875, 94105500, 33540825, 18850003500)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_293_93_44.symm
  | 1, _ => groupStats_227_68_31.symm
  | 2, _ => groupStats_227_68_31.symm
  | 3, _ => groupStats_227_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 12 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472641⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472724⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1697996, 2182412, 31764533607, 30443441688, 0⟩, ⟨1, 203, 3, 2182413, 2604275, 46613833319, 46383077863, 0⟩, ⟨2, 219, 3, 2604276, 3081409, 31096989579, 30850794396, 0⟩, ⟨3, 216, 3, 3081410, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_44, tailRank_93_44)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_93_44, tailRank_93_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_93_44.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (554625, 93446250, 33401880, 18656843250)
  | 1 => (234688, 30384496, 10314160, 4686327504)
  | 2 => (234688, 30384496, 10314160, 4686327504)
  | 3 => (234688, 30384496, 10314160, 4686327504)
  | _ => (554625, 93446250, 33401880, 18656843250)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_292_93_44.symm
  | 1, _ => groupStats_226_68_31.symm
  | 2, _ => groupStats_226_68_31.symm
  | 3, _ => groupStats_226_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315188⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472740⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 5, 1829067, 2219835, 173373134021, 172218952198, 0⟩, ⟨1, 204, 3, 2219836, 2637370, 48085828915, 47853142451, 0⟩, ⟨2, 220, 3, 2637371, 3104940, 32709785260, 32461675346, 0⟩, ⟨3, 216, 3, 3104941, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | 3 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (700336, 125451404, 46290218, 26544247964)
  | 1 => (233472, 30109680, 10259424, 4624219088)
  | 2 => (233472, 30109680, 10259424, 4624219088)
  | 3 => (233472, 30109680, 10259424, 4624219088)
  | _ => (700336, 125451404, 46290218, 26544247964)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_309_102_51.symm
  | 1, _ => groupStats_225_68_31.symm
  | 2, _ => groupStats_225_68_31.symm
  | 3, _ => groupStats_225_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 14 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 7 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 303, 5, 1960138, 2449604, 149062249700, 147400490276, 0⟩, ⟨1, 212, 3, 2449605, 2869873, 0, 0, 0⟩, ⟨1, 226, 3, 2869874, 3309790, 1656985260, 1412727834, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (697632, 124615868, 46106788, 26286067340)
  | 1 => (232256, 29836080, 10204688, 4562659088)
  | _ => (697632, 124615868, 46106788, 26286067340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_308_102_51.symm
  | 1, _ => groupStats_224_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 15 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 8576⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 8576⟩
private def bonds : List AQInterval := [⟨0, 289, 5, 2091209, 2616480, 70809268421, 69718138138, 0⟩, ⟨1, 219, 3, 2616481, 3038420, 30860189579, 30614023774, 0⟩, ⟨1, 224, 3, 3038421, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (694928, 123783036, 45923358, 26029555084)
  | 1 => (231040, 29563696, 10149952, 4501645072)
  | _ => (694928, 123783036, 45923358, 26029555084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_307_102_51.symm
  | 1, _ => groupStats_223_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 16 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 27922⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472755⟩
  | _ => ⟨323, 109, 54, 4200000, 27922⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 2222280, 2748214, 0, 0, 0⟩, ⟨1, 222, 3, 2748215, 3188038, 15295389579, 15051154782, 0⟩, ⟨2, 217, 3, 3188039, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (692224, 122952908, 45739928, 25774705788)
  | 1 => (229824, 29292528, 10095216, 4441174608)
  | 2 => (229824, 29292528, 10095216, 4441174608)
  | _ => (692224, 122952908, 45739928, 25774705788)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_306_102_51.symm
  | 1, _ => groupStats_222_68_31.symm
  | 2, _ => groupStats_222_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472743⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 4, 2353351, 2829696, 70023994947, 69378101355, 0⟩, ⟨1, 225, 3, 2829697, 3289069, 19880976665, 19631046109, 0⟩, ⟨2, 219, 3, 3289070, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_86_40, tailRank_86_40)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | 2 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_86_40, tailRank_86_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_86_40.symm
  | 1, _ => rank_eq_68_31.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462480, 74840826, 25756692, 14405693170)
  | 1 => (228608, 29022576, 10040480, 4381245264)
  | 2 => (228608, 29022576, 10040480, 4381245264)
  | _ => (462480, 74840826, 25756692, 14405693170)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_282_86_40.symm
  | 1, _ => groupStats_221_68_31.symm
  | 2, _ => groupStats_221_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 7 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 2484422, 3000864, 35857001563, 35498022017, 0⟩, ⟨0, 223, 3, 3000865, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227392, 28753840, 9985744, 4321854608)
  | _ => (227392, 28753840, 9985744, 4321854608)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_220_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 19 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2615493, 3135224, 25654942560, 25297228708, 0⟩, ⟨0, 227, 3, 3135225, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226176, 28486320, 9931008, 4263000208)
  | _ => (226176, 28486320, 9931008, 4263000208)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_219_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 20 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315317⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 2746564, 3283412, 21596168134, 21342637979, 0⟩, ⟨1, 217, 3, 3283413, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | 1 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224960, 28220016, 9876272, 4204679632)
  | 1 => (224960, 28220016, 9876272, 4204679632)
  | _ => (224960, 28220016, 9876272, 4204679632)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_218_68_31.symm
  | 1, _ => groupStats_218_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 7 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 2877635, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223744, 27954928, 9821536, 4146890448)
  | _ => (223744, 27954928, 9821536, 4146890448)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_217_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3008706, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_31, tailRank_68_31)
  | _ => (baseRank_68_31, tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222528, 27691056, 9766800, 4089630224)
  | _ => (222528, 27691056, 9766800, 4089630224)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_216_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3139777, 3309790, 68198928670, 66874346654, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (673296, 117217724, 44455918, 24036869324)
  | _ => (673296, 117217724, 44455918, 24036869324)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_299_102_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139645⟩
  | _ => ⟨323, 109, 54, 4200000, 139645⟩
private def bonds : List AQInterval := [⟨0, 300, 4, 3270848, 3309790, 14815481509, 13973039966, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_102_51, tailRank_102_51)
  | _ => (baseRank_102_51, tailRank_102_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 7) (b.u - 3)
  | 0, _ => rank_eq_102_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (670592, 116409228, 44272488, 23795129020)
  | _ => (670592, 116409228, 44272488, 23795129020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 7) (b.u - 3)
  | 0, _ => groupStats_298_102_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 7 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 7 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 7 - 3 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 7 876 1480 ≤ 3309790) : HasBook d 7 3 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | _ + 26 => omega

end R7H3

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R8H1

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 27911⟩
  | 1 => ⟨239, 75, 34, 3200000, 472707⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 27911⟩
private def bonds : List AQInterval := [⟨0, 206, 4, 910089, 1564601, 0, 0, 0⟩, ⟨1, 191, 3, 1564602, 2077907, 75388233319, 75153908039, 0⟩, ⟨2, 206, 3, 2077908, 2614312, 0, 0, 0⟩, ⟨2, 203, 2, 2614313, 3309790, 156770797386, 156591510201, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237405, 31397555, 10328605, 4963277585)
  | 1 => (237405, 31397555, 10328605, 4963277585)
  | 2 => (237405, 31397555, 10328605, 4963277585)
  | _ => (237405, 31397555, 10328605, 4963277585)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_232_67_33.symm
  | 1, _ => groupStats_232_67_33.symm
  | 2, _ => groupStats_232_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 7 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 472689⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472795⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 239, 4, 1041160, 1596919, 79518421601, 78728035815, 0⟩, ⟨1, 192, 3, 1596920, 2105696, 76527428915, 76291213915, 0⟩, ⟨2, 214, 3, 2105697, 2632214, 47848972391, 47593875277, 0⟩, ⟨3, 192, 2, 2632215, 3309790, 134063629560, 133899932565, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_42, tailRank_80_42)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_80_42, tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_80_42.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (398397, 62711386, 20712380, 11791754406)
  | 1 => (236215, 31121475, 10275650, 4899227025)
  | 2 => (236215, 31121475, 10275650, 4899227025)
  | 3 => (236215, 31121475, 10275650, 4899227025)
  | _ => (398397, 62711386, 20712380, 11791754406)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_276_80_42.symm
  | 1, _ => groupStats_231_67_33.symm
  | 2, _ => groupStats_231_67_33.symm
  | 3, _ => groupStats_231_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472789⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 1172231, 1813679, 62189527247, 61402581246, 0⟩, ⟨1, 207, 3, 1813680, 2284721, 57244189579, 56994750509, 0⟩, ⟨1, 213, 3, 2284722, 2797529, 18941818786, 18584937781, 0⟩, ⟨2, 194, 2, 2797530, 3309790, 122639629560, 122477349855, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_42, tailRank_80_42)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_80_42, tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_80_42.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396716, 62247430, 20623000, 11663702550)
  | 1 => (235025, 30846585, 10222695, 4835727435)
  | 2 => (235025, 30846585, 10222695, 4835727435)
  | _ => (396716, 62247430, 20623000, 11663702550)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_275_80_42.symm
  | 1, _ => groupStats_230_67_33.symm
  | 2, _ => groupStats_230_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 9 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 62210⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 62210⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1303302, 1985239, 178546249700, 176881703336, 0⟩, ⟨1, 211, 3, 1985240, 2478196, 43388185260, 43138750557, 0⟩, ⟨1, 218, 3, 2478197, 2997766, 14415380955, 14167831605, 0⟩, ⟨2, 197, 2, 2997767, 3309790, 70525457153, 70280353564, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698802, 126421282, 45764238, 27068196688)
  | 1 => (233835, 30572885, 10169740, 4772776435)
  | 2 => (233835, 30572885, 10169740, 4772776435)
  | _ => (698802, 126421282, 45764238, 27068196688)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_313_101_53.symm
  | 1, _ => groupStats_229_67_33.symm
  | 2, _ => groupStats_229_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 10 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93152⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472736⟩
  | _ => ⟨323, 109, 54, 4200000, 93152⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1434373, 2130656, 96189808299, 95072410511, 0⟩, ⟨1, 207, 3, 2130657, 2622525, 0, 0, 0⟩, ⟨2, 208, 3, 2622526, 3207528, 0, 0, 0⟩, ⟨1, 215, 2, 3207529, 3309790, 135941980171, 135758442704, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (696150, 125591206, 45586112, 26808382900)
  | 1 => (232645, 30300375, 10116785, 4710371645)
  | 2 => (232645, 30300375, 10116785, 4710371645)
  | _ => (696150, 125591206, 45586112, 26808382900)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_312_101_53.symm
  | 1, _ => groupStats_228_67_33.symm
  | 2, _ => groupStats_228_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 11 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139521⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472711⟩
  | _ => ⟨323, 109, 54, 4200000, 139521⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1565444, 2252529, 44885449700, 43233537464, 0⟩, ⟨1, 210, 3, 2252530, 2705025, 0, 0, 0⟩, ⟨2, 210, 3, 2705026, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693498, 124763782, 45407986, 26550226612)
  | 1 => (231455, 30029055, 10063830, 4648510685)
  | 2 => (231455, 30029055, 10063830, 4648510685)
  | _ => (693498, 124763782, 45407986, 26550226612)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_311_101_53.symm
  | 1, _ => groupStats_227_67_33.symm
  | 2, _ => groupStats_227_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 12 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93099⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472720⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 93099⟩
private def bonds : List AQInterval := [⟨0, 292, 5, 1696515, 2283225, 0, 0, 0⟩, ⟨1, 210, 3, 2283226, 2718113, 0, 0, 0⟩, ⟨2, 210, 3, 2718114, 3303125, 0, 0, 0⟩, ⟨3, 223, 3, 3303126, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | 3 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | 3, _ => rank_eq_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690846, 123939010, 45229860, 26293722520)
  | 1 => (230265, 29758925, 10010875, 4587191175)
  | 2 => (230265, 29758925, 10010875, 4587191175)
  | 3 => (230265, 29758925, 10010875, 4587191175)
  | _ => (690846, 123939010, 45229860, 26293722520)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_310_101_53.symm
  | 1, _ => groupStats_226_67_33.symm
  | 2, _ => groupStats_226_67_33.symm
  | 3, _ => groupStats_226_67_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472694⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 1827586, 2457435, 84127175361, 83209834426, 0⟩, ⟨1, 217, 3, 2457436, 2917807, 12792985260, 12547346274, 0⟩, ⟨2, 214, 3, 2917808, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_85_42, tailRank_85_42)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_85_42, tailRank_85_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_85_42.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (462594, 75682838, 25540108, 14759299016)
  | 1 => (229075, 29489985, 9957920, 4526410735)
  | 2 => (229075, 29489985, 9957920, 4526410735)
  | _ => (462594, 75682838, 25540108, 14759299016)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_286_85_42.symm
  | 1, _ => groupStats_225_67_33.symm
  | 2, _ => groupStats_225_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 14 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41744⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472658⟩
  | _ => ⟨239, 75, 34, 3200000, 41744⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 1958657, 2602439, 59055380955, 58802293455, 0⟩, ⟨1, 221, 3, 2602440, 3043322, 0, 0, 0⟩, ⟨2, 217, 3, 3043323, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227885, 29222235, 9904965, 4466166985)
  | 1 => (227885, 29222235, 9904965, 4466166985)
  | 2 => (227885, 29222235, 9904965, 4466166985)
  | _ => (227885, 29222235, 9904965, 4466166985)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_224_67_33.symm
  | 1, _ => groupStats_224_67_33.symm
  | 2, _ => groupStats_224_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 15 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93528⟩
  | 1 => ⟨239, 75, 34, 3200000, 472770⟩
  | 2 => ⟨239, 75, 34, 3200000, 472678⟩
  | _ => ⟨239, 75, 34, 3200000, 93528⟩
private def bonds : List AQInterval := [⟨0, 212, 3, 2089728, 2731507, 43823380955, 43572183175, 0⟩, ⟨1, 209, 3, 2731508, 3192335, 0, 0, 0⟩, ⟨2, 219, 3, 3192336, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226695, 28955675, 9852010, 4406457545)
  | 1 => (226695, 28955675, 9852010, 4406457545)
  | 2 => (226695, 28955675, 9852010, 4406457545)
  | _ => (226695, 28955675, 9852010, 4406457545)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_223_67_33.symm
  | 1, _ => groupStats_223_67_33.symm
  | 2, _ => groupStats_223_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 16 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472770⟩
  | 2 => ⟨239, 75, 34, 3200000, 472677⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 216, 3, 2220799, 2792410, 20867375976, 20510256081, 0⟩, ⟨1, 210, 3, 2792411, 3250509, 0, 0, 0⟩, ⟨2, 220, 3, 3250510, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | 2 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225505, 28690305, 9799055, 4347280035)
  | 1 => (225505, 28690305, 9799055, 4347280035)
  | 2 => (225505, 28690305, 9799055, 4347280035)
  | _ => (225505, 28690305, 9799055, 4347280035)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_222_67_33.symm
  | 1, _ => groupStats_222_67_33.symm
  | 2, _ => groupStats_222_67_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315244⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2351870, 2942140, 11220264154, 10864341104, 0⟩, ⟨1, 214, 3, 2942141, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224315, 28426125, 9746100, 4288632075)
  | 1 => (224315, 28426125, 9746100, 4288632075)
  | _ => (224315, 28426125, 9746100, 4288632075)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_221_67_33.symm
  | 1, _ => groupStats_221_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 18 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 93628⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 3, 2482941, 3079685, 0, 0, 0⟩, ⟨1, 216, 3, 3079686, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_33, tailRank_67_33)
  | 1 => (baseRank_67_33, tailRank_67_33)
  | _ => (baseRank_67_33, tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_67_33.symm
  | 1, _ => rank_eq_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223125, 28163135, 9693145, 4230511285)
  | 1 => (223125, 28163135, 9693145, 4230511285)
  | _ => (223125, 28163135, 9693145, 4230511285)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_220_67_33.symm
  | 1, _ => groupStats_220_67_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 19 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93195⟩
  | 1 => ⟨323, 109, 54, 4200000, 470603⟩
  | _ => ⟨323, 109, 54, 4200000, 93195⟩
private def bonds : List AQInterval := [⟨0, 291, 4, 2614012, 3092708, 123112396638, 122226024663, 0⟩, ⟨1, 288, 4, 3092709, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_101_53, tailRank_101_53)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_101_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672282, 118239862, 43982978, 24544009828)
  | 1 => (672282, 118239862, 43982978, 24544009828)
  | _ => (672282, 118239862, 43982978, 24544009828)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_303_101_53.symm
  | 1, _ => groupStats_303_101_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 93302⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 2745083, 3037387, 83266948712, 82365316454, 0⟩, ⟨1, 287, 4, 3037388, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_101_53, tailRank_101_53)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_101_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669630, 117436306, 43804852, 24300532360)
  | 1 => (669630, 117436306, 43804852, 24300532360)
  | _ => (669630, 117436306, 43804852, 24300532360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_302_101_53.symm
  | 1, _ => groupStats_302_101_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 2876154, 2998447, 19678972615, 18792840428, 0⟩, ⟨1, 304, 4, 2998448, 3309790, 20730575221, 19410480094, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | 1 => (baseRank_101_53, tailRank_101_53)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | 1, _ => rank_eq_101_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666978, 116635402, 43626726, 24058659352)
  | 1 => (666978, 116635402, 43626726, 24058659352)
  | _ => (666978, 116635402, 43626726, 24058659352)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_301_101_53.symm
  | 1, _ => groupStats_301_101_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 22 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 3007225, 3309790, 5834679760, 4515992650, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664326, 115837150, 43448600, 23818385500)
  | _ => (664326, 115837150, 43448600, 23818385500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_300_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 3138296, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (661674, 115041550, 43270474, 23579705500)
  | _ => (661674, 115041550, 43270474, 23579705500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_299_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 312, 4, 3269367, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_53, tailRank_101_53)
  | _ => (baseRank_101_53, tailRank_101_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 1)
  | 0, _ => rank_eq_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (659022, 114248602, 43092348, 23342614048)
  | _ => (659022, 114248602, 43092348, 23342614048)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 1)
  | 0, _ => groupStats_298_101_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 8 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 8 - 1 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 8 876 1480 ≤ 3309790) : HasBook d 8 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | _ + 26 => omega

end R8H1

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R8H2

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 314709⟩
  | 1 => ⟨239, 75, 34, 3200000, 472723⟩
  | 2 => ⟨239, 75, 34, 3200000, 315391⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 314709⟩
private def bonds : List AQInterval := [⟨0, 202, 4, 779018, 1504955, 862809300, 389994210, 0⟩, ⟨1, 198, 4, 1504956, 1914226, 0, 0, 0⟩, ⟨2, 202, 4, 1914227, 2459497, 0, 0, 0⟩, ⟨3, 202, 2, 2459498, 3309790, 167897194494, 167715378816, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | 3 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | 3, _ => rank_eq_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238194, 31621392, 10354894, 5019418206)
  | 1 => (238194, 31621392, 10354894, 5019418206)
  | 2 => (238194, 31621392, 10354894, 5019418206)
  | 3 => (238194, 31621392, 10354894, 5019418206)
  | _ => (238194, 31621392, 10354894, 5019418206)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_233_67_32.symm
  | 1, _ => groupStats_233_67_32.symm
  | 2, _ => groupStats_233_67_32.symm
  | 3, _ => groupStats_233_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 6 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 12581⟩
  | 1 => ⟨239, 75, 34, 3200000, 472718⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 12581⟩
private def bonds : List AQInterval := [⟨0, 204, 4, 910089, 1521713, 0, 0, 0⟩, ⟨1, 190, 3, 1521714, 2026459, 71109837726, 70877792814, 0⟩, ⟨2, 212, 3, 2026460, 2561043, 41493780955, 41242872191, 0⟩, ⟨2, 185, 1, 2561044, 3309790, 307295803782, 307179781326, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237006, 31344588, 10302072, 4954922874)
  | 1 => (237006, 31344588, 10302072, 4954922874)
  | 2 => (237006, 31344588, 10302072, 4954922874)
  | _ => (237006, 31344588, 10302072, 4954922874)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_232_67_32.symm
  | 1, _ => groupStats_232_67_32.symm
  | 2, _ => groupStats_232_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 7 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 472689⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472792⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 239, 4, 1041160, 1596919, 79518421601, 78728035815, 0⟩, ⟨1, 192, 3, 1596920, 2105696, 73327428915, 73091610915, 0⟩, ⟨2, 214, 3, 2105697, 2624606, 44392972391, 44138304037, 0⟩, ⟨3, 192, 2, 2624607, 3309790, 131846029560, 131682607686, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_41, tailRank_80_41)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | 3 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_80_41, tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_80_41.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | 3, _ => rank_eq_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (398397, 62711386, 20712380, 11791754406)
  | 1 => (235818, 31068972, 10249250, 4890979962)
  | 2 => (235818, 31068972, 10249250, 4890979962)
  | 3 => (235818, 31068972, 10249250, 4890979962)
  | _ => (398397, 62711386, 20712380, 11791754406)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_276_80_41.symm
  | 1, _ => groupStats_231_67_32.symm
  | 2, _ => groupStats_231_67_32.symm
  | 3, _ => groupStats_231_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 1172231, 1813679, 62189527247, 61402581246, 0⟩, ⟨1, 207, 3, 1813680, 2292742, 53864989579, 53615969741, 0⟩, ⟨1, 213, 3, 2292743, 2809165, 9512472376, 9156761199, 0⟩, ⟨2, 195, 2, 2809166, 3309790, 60693595963, 60449712140, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_41, tailRank_80_41)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_80_41, tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_80_41.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396716, 62247430, 20623000, 11663702550)
  | 1 => (234630, 30794544, 10196428, 4827587094)
  | 2 => (234630, 30794544, 10196428, 4827587094)
  | _ => (396716, 62247430, 20623000, 11663702550)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_275_80_41.symm
  | 1, _ => groupStats_230_67_32.symm
  | 2, _ => groupStats_230_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 9 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 62210⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472763⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 62210⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1303302, 1985239, 178546249700, 176881703336, 0⟩, ⟨1, 211, 3, 1985240, 2483100, 40008985260, 39759969789, 0⟩, ⟨2, 205, 3, 2483101, 3002411, 0, 0, 0⟩, ⟨3, 197, 2, 3002412, 3309790, 66591183320, 66346567828, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | 3 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | 3, _ => rank_eq_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698802, 126421282, 45764238, 27068196688)
  | 1 => (233442, 30521304, 10143606, 4764741894)
  | 2 => (233442, 30521304, 10143606, 4764741894)
  | 3 => (233442, 30521304, 10143606, 4764741894)
  | _ => (698802, 126421282, 45764238, 27068196688)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_313_101_52.symm
  | 1, _ => groupStats_229_67_32.symm
  | 2, _ => groupStats_229_67_32.symm
  | 3, _ => groupStats_229_67_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93152⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472736⟩
  | _ => ⟨323, 109, 54, 4200000, 93152⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1434373, 2130656, 96189808299, 95072410511, 0⟩, ⟨1, 207, 3, 2130657, 2622450, 0, 0, 0⟩, ⟨2, 208, 3, 2622451, 3207422, 0, 0, 0⟩, ⟨1, 215, 2, 3207423, 3309790, 133455580171, 133272351173, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (696150, 125591206, 45586112, 26808382900)
  | 1 => (232254, 30249252, 10090784, 4702441986)
  | 2 => (232254, 30249252, 10090784, 4702441986)
  | _ => (696150, 125591206, 45586112, 26808382900)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_312_101_52.symm
  | 1, _ => groupStats_228_67_32.symm
  | 2, _ => groupStats_228_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 11 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139521⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472711⟩
  | _ => ⟨323, 109, 54, 4200000, 139521⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1565444, 2252529, 44885449700, 43233537464, 0⟩, ⟨1, 210, 3, 2252530, 2704573, 0, 0, 0⟩, ⟨2, 210, 3, 2704574, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693498, 124763782, 45407986, 26550226612)
  | 1 => (231066, 29978388, 10037962, 4640684994)
  | 2 => (231066, 29978388, 10037962, 4640684994)
  | _ => (693498, 124763782, 45407986, 26550226612)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_311_101_52.symm
  | 1, _ => groupStats_227_67_32.symm
  | 2, _ => groupStats_227_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 12 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 62204⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472698⟩
  | _ => ⟨323, 109, 54, 4200000, 62204⟩
private def bonds : List AQInterval := [⟨0, 293, 5, 1696515, 2303657, 0, 0, 0⟩, ⟨1, 213, 3, 2303658, 2745221, 17715227755, 17358498923, 0⟩, ⟨2, 211, 3, 2745222, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690846, 123939010, 45229860, 26293722520)
  | 1 => (229878, 29708712, 9985140, 4579468542)
  | 2 => (229878, 29708712, 9985140, 4579468542)
  | _ => (690846, 123939010, 45229860, 26293722520)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_310_101_52.symm
  | 1, _ => groupStats_226_67_32.symm
  | 2, _ => groupStats_226_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 13 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2737⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472693⟩
  | _ => ⟨239, 75, 34, 3200000, 2737⟩
private def bonds : List AQInterval := [⟨0, 206, 3, 1827586, 2465796, 52248993911, 52001894362, 0⟩, ⟨1, 217, 3, 2465797, 2917042, 9464985260, 9219759154, 0⟩, ⟨2, 214, 3, 2917043, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228690, 29440224, 9932318, 4518790254)
  | 1 => (228690, 29440224, 9932318, 4518790254)
  | 2 => (228690, 29440224, 9932318, 4518790254)
  | _ => (228690, 29440224, 9932318, 4518790254)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_225_67_32.symm
  | 1, _ => groupStats_225_67_32.symm
  | 2, _ => groupStats_225_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 14 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 62460⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472659⟩
  | _ => ⟨239, 75, 34, 3200000, 62460⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 1958657, 2609866, 54344706975, 53983433799, 0⟩, ⟨1, 221, 3, 2609867, 3045204, 0, 0, 0⟩, ⟨2, 217, 3, 3045205, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227502, 29172924, 9879496, 4458647754)
  | 1 => (227502, 29172924, 9879496, 4458647754)
  | 2 => (227502, 29172924, 9879496, 4458647754)
  | _ => (227502, 29172924, 9879496, 4458647754)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_224_67_32.symm
  | 1, _ => groupStats_224_67_32.symm
  | 2, _ => groupStats_224_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 15 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472765⟩
  | 2 => ⟨239, 75, 34, 3200000, 472668⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 2089728, 2725360, 18240858570, 17884064527, 0⟩, ⟨1, 209, 3, 2725361, 3178324, 0, 0, 0⟩, ⟨2, 219, 3, 3178325, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226314, 28906812, 9826674, 4399038666)
  | 1 => (226314, 28906812, 9826674, 4399038666)
  | 2 => (226314, 28906812, 9826674, 4399038666)
  | _ => (226314, 28906812, 9826674, 4399038666)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_223_67_32.symm
  | 1, _ => groupStats_223_67_32.symm
  | 2, _ => groupStats_223_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 16 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315280⟩
  | 2 => ⟨239, 75, 34, 3200000, 472671⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 216, 3, 2220799, 2781765, 17033760152, 16677115866, 0⟩, ⟨1, 210, 3, 2781766, 3241390, 0, 0, 0⟩, ⟨2, 220, 3, 3241391, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | 2 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | 2, _ => rank_eq_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225126, 28641888, 9773852, 4339960614)
  | 1 => (225126, 28641888, 9773852, 4339960614)
  | 2 => (225126, 28641888, 9773852, 4339960614)
  | _ => (225126, 28641888, 9773852, 4339960614)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_222_67_32.symm
  | 1, _ => groupStats_222_67_32.symm
  | 2, _ => groupStats_222_67_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210268⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 2351870, 2945434, 6242718191, 5887412668, 0⟩, ⟨1, 214, 3, 2945435, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223938, 28378152, 9721030, 4281411222)
  | 1 => (223938, 28378152, 9721030, 4281411222)
  | _ => (223938, 28378152, 9721030, 4281411222)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_221_67_32.symm
  | 1, _ => groupStats_221_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 18 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41740⟩
  | 1 => ⟨239, 75, 34, 3200000, 27968⟩
  | _ => ⟨239, 75, 34, 3200000, 41740⟩
private def bonds : List AQInterval := [⟨0, 219, 3, 2482941, 3072880, 0, 0, 0⟩, ⟨1, 196, 2, 3072881, 3309790, 93638035440, 93481688106, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_32, tailRank_67_32)
  | 1 => (baseRank_67_32, tailRank_67_32)
  | _ => (baseRank_67_32, tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_67_32.symm
  | 1, _ => rank_eq_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222750, 28115604, 9668208, 4223388114)
  | 1 => (222750, 28115604, 9668208, 4223388114)
  | _ => (222750, 28115604, 9668208, 4223388114)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_220_67_32.symm
  | 1, _ => groupStats_220_67_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 19 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93195⟩
  | 1 => ⟨323, 109, 54, 4200000, 470627⟩
  | _ => ⟨323, 109, 54, 4200000, 93195⟩
private def bonds : List AQInterval := [⟨0, 291, 4, 2614012, 3074080, 123112396638, 122226024663, 0⟩, ⟨1, 287, 4, 3074081, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_101_52, tailRank_101_52)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_101_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672282, 118239862, 43982978, 24544009828)
  | 1 => (672282, 118239862, 43982978, 24544009828)
  | _ => (672282, 118239862, 43982978, 24544009828)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_303_101_52.symm
  | 1, _ => groupStats_303_101_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 27949⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 2745083, 3012866, 83266948712, 82365316454, 0⟩, ⟨1, 286, 4, 3012867, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_101_52, tailRank_101_52)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_101_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669630, 117436306, 43804852, 24300532360)
  | 1 => (669630, 117436306, 43804852, 24300532360)
  | _ => (669630, 117436306, 43804852, 24300532360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_302_101_52.symm
  | 1, _ => groupStats_302_101_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 2876154, 2983922, 19678972615, 18792840428, 0⟩, ⟨1, 304, 4, 2983923, 3309790, 22548996290, 21228729279, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | 1 => (baseRank_101_52, tailRank_101_52)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | 1, _ => rank_eq_101_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666978, 116635402, 43626726, 24058659352)
  | 1 => (666978, 116635402, 43626726, 24058659352)
  | _ => (666978, 116635402, 43626726, 24058659352)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_301_101_52.symm
  | 1, _ => groupStats_301_101_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 22 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 3007225, 3309790, 5834679760, 4515992650, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664326, 115837150, 43448600, 23818385500)
  | _ => (664326, 115837150, 43448600, 23818385500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_300_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 3138296, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (661674, 115041550, 43270474, 23579705500)
  | _ => (661674, 115041550, 43270474, 23579705500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_299_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 312, 4, 3269367, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_52, tailRank_101_52)
  | _ => (baseRank_101_52, tailRank_101_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 2)
  | 0, _ => rank_eq_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (659022, 114248602, 43092348, 23342614048)
  | _ => (659022, 114248602, 43092348, 23342614048)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 2)
  | 0, _ => groupStats_298_101_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 8 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 8 - 2 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 8 876 1480 ≤ 3309790) : HasBook d 8 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | _ + 26 => omega

end R8H2

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R8H3

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 314738⟩
  | 1 => ⟨239, 75, 34, 3200000, 472709⟩
  | 2 => ⟨239, 75, 34, 3200000, 27956⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 314738⟩
private def bonds : List AQInterval := [⟨0, 198, 4, 647947, 1399767, 6974809300, 6501235940, 0⟩, ⟨1, 196, 4, 1399768, 1808134, 0, 0, 0⟩, ⟨2, 207, 4, 1808135, 2358741, 0, 0, 0⟩, ⟨3, 201, 2, 2358742, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_31, tailRank_67_31)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | 3 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_67_31, tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_67_31.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | 3, _ => rank_eq_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238576, 31791584, 10354928, 5067322864)
  | 1 => (238576, 31791584, 10354928, 5067322864)
  | 2 => (238576, 31791584, 10354928, 5067322864)
  | 3 => (238576, 31791584, 10354928, 5067322864)
  | _ => (238576, 31791584, 10354928, 5067322864)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_234_67_31.symm
  | 1, _ => groupStats_234_67_31.symm
  | 2, _ => groupStats_234_67_31.symm
  | 3, _ => groupStats_234_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 5 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41711⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 41711⟩
private def bonds : List AQInterval := [⟨0, 203, 4, 779018, 1475166, 0, 0, 0⟩, ⟨1, 198, 3, 1475167, 1894261, 73682602610, 73436297458, 0⟩, ⟨1, 209, 3, 1894262, 2440362, 49839380955, 49587436815, 0⟩, ⟨1, 202, 2, 2440363, 3309790, 162962794494, 162781590990, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_31, tailRank_67_31)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_67_31, tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_67_31.symm
  | 1, _ => rank_eq_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237392, 31514528, 10302368, 5002491760)
  | 1 => (237392, 31514528, 10302368, 5002491760)
  | _ => (237392, 31514528, 10302368, 5002491760)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_233_67_31.symm
  | 1, _ => groupStats_233_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 6 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315271⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472771⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 259, 5, 910089, 1448724, 0, 0, 0⟩, ⟨1, 188, 3, 1448725, 1955245, 62722646545, 62495143313, 0⟩, ⟨2, 211, 3, 1955246, 2488545, 52636172391, 52380481365, 0⟩, ⟨3, 191, 2, 2488546, 3309790, 140735626620, 140569934700, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_85_40, tailRank_85_40)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | 3 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_85_40, tailRank_85_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_85_40.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | 3, _ => rank_eq_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (474329, 79270466, 26161895, 15822755424)
  | 1 => (236208, 31238656, 10249808, 4938213584)
  | 2 => (236208, 31238656, 10249808, 4938213584)
  | 3 => (236208, 31238656, 10249808, 4938213584)
  | _ => (474329, 79270466, 26161895, 15822755424)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_293_85_40.symm
  | 1, _ => groupStats_232_67_31.symm
  | 2, _ => groupStats_232_67_31.symm
  | 3, _ => groupStats_232_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 7 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472695⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472826⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 266, 5, 1041160, 1605865, 51836682240, 50513100120, 0⟩, ⟨1, 192, 3, 1605866, 2113248, 66927428915, 66692404915, 0⟩, ⟨2, 214, 3, 2113249, 2609985, 37480972391, 37227161557, 0⟩, ⟨3, 191, 2, 2609986, 3309790, 125452432500, 125290971012, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_92_44, tailRank_92_44)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | 3 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_92_44, tailRank_92_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_92_44.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | 3, _ => rank_eq_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (555660, 94889235, 33146610, 19246729845)
  | 1 => (235024, 30963968, 10197248, 4874485968)
  | 2 => (235024, 30963968, 10197248, 4874485968)
  | 3 => (235024, 30963968, 10197248, 4874485968)
  | _ => (555660, 94889235, 33146610, 19246729845)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_297_92_44.symm
  | 1, _ => groupStats_231_67_31.symm
  | 2, _ => groupStats_231_67_31.symm
  | 3, _ => groupStats_231_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 1172231, 1813679, 62189527247, 61402581246, 0⟩, ⟨1, 207, 3, 1813680, 2304073, 47106589579, 46858408205, 0⟩, ⟨1, 214, 3, 2304074, 2818569, 15680473148, 15323996754, 0⟩, ⟨2, 195, 2, 2818570, 3309790, 52891360515, 52648444657, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_80_40, tailRank_80_40)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_80_40, tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_80_40.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396716, 62247430, 20623000, 11663702550)
  | 1 => (233840, 30690464, 10144688, 4811306544)
  | 2 => (233840, 30690464, 10144688, 4811306544)
  | _ => (396716, 62247430, 20623000, 11663702550)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_275_80_40.symm
  | 1, _ => groupStats_230_67_31.symm
  | 2, _ => groupStats_230_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 9 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 62210⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472762⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 62210⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1303302, 1985239, 178546249700, 176881703336, 0⟩, ⟨1, 211, 3, 1985240, 2480833, 33250585260, 33002408253, 0⟩, ⟨2, 205, 3, 2480834, 2999107, 0, 0, 0⟩, ⟨3, 197, 2, 2999108, 3309790, 60389471633, 60145625540, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | 3 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | 3, _ => rank_eq_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698802, 126421282, 45764238, 27068196688)
  | 1 => (232656, 30418144, 10092128, 4748672944)
  | 2 => (232656, 30418144, 10092128, 4748672944)
  | 3 => (232656, 30418144, 10092128, 4748672944)
  | _ => (698802, 126421282, 45764238, 27068196688)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_313_101_51.symm
  | 1, _ => groupStats_229_67_31.symm
  | 2, _ => groupStats_229_67_31.symm
  | 3, _ => groupStats_229_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93152⟩
  | 1 => ⟨239, 75, 34, 3200000, 472444⟩
  | 2 => ⟨239, 75, 34, 3200000, 472730⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 93152⟩
private def bonds : List AQInterval := [⟨0, 278, 5, 1434373, 2130656, 96189808299, 95072410511, 0⟩, ⟨1, 207, 3, 2130657, 2613442, 28213802610, 27973138431, 0⟩, ⟨2, 208, 3, 2613443, 3195655, 0, 0, 0⟩, ⟨3, 215, 2, 3195656, 3309790, 128482780171, 128300168111, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | 3 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | 3, _ => rank_eq_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (696150, 125591206, 45586112, 26808382900)
  | 1 => (231472, 30147008, 10039568, 4686582800)
  | 2 => (231472, 30147008, 10039568, 4686582800)
  | 3 => (231472, 30147008, 10039568, 4686582800)
  | _ => (696150, 125591206, 45586112, 26808382900)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_312_101_51.symm
  | 1, _ => groupStats_228_67_31.symm
  | 2, _ => groupStats_228_67_31.symm
  | 3, _ => groupStats_228_67_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 11 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 8 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139521⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472711⟩
  | _ => ⟨323, 109, 54, 4200000, 139521⟩
private def bonds : List AQInterval := [⟨0, 281, 5, 1565444, 2252529, 44885449700, 43233537464, 0⟩, ⟨1, 212, 3, 2252530, 2705004, 10504312231, 10148478004, 0⟩, ⟨2, 210, 3, 2705005, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693498, 124763782, 45407986, 26550226612)
  | 1 => (230288, 29877056, 9987008, 4625033744)
  | 2 => (230288, 29877056, 9987008, 4625033744)
  | _ => (693498, 124763782, 45407986, 26550226612)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_311_101_51.symm
  | 1, _ => groupStats_227_67_31.symm
  | 2, _ => groupStats_227_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 12 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41609⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472689⟩
  | _ => ⟨323, 109, 54, 4200000, 41609⟩
private def bonds : List AQInterval := [⟨0, 294, 5, 1696515, 2340090, 0, 0, 0⟩, ⟨1, 214, 3, 2340091, 2791037, 0, 0, 0⟩, ⟨2, 212, 3, 2791038, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690846, 123939010, 45229860, 26293722520)
  | 1 => (229104, 29608288, 9934448, 4564023408)
  | 2 => (229104, 29608288, 9934448, 4564023408)
  | _ => (690846, 123939010, 45229860, 26293722520)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_310_101_51.symm
  | 1, _ => groupStats_226_67_31.symm
  | 2, _ => groupStats_226_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 13 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41747⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472671⟩
  | _ => ⟨239, 75, 34, 3200000, 41747⟩
private def bonds : List AQInterval := [⟨0, 206, 3, 1827586, 2491237, 45541793911, 45295526474, 0⟩, ⟨1, 218, 3, 2491238, 2943576, 4082580955, 3836313518, 0⟩, ⟨2, 215, 3, 2943577, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_31, tailRank_67_31)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_67_31, tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_67_31.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227920, 29340704, 9881888, 4503549424)
  | 1 => (227920, 29340704, 9881888, 4503549424)
  | 2 => (227920, 29340704, 9881888, 4503549424)
  | _ => (227920, 29340704, 9881888, 4503549424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_225_67_31.symm
  | 1, _ => groupStats_225_67_31.symm
  | 2, _ => groupStats_225_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 14 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93534⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472689⟩
  | _ => ⟨239, 75, 34, 3200000, 93534⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 1958657, 2622468, 44539906975, 44179850207, 0⟩, ⟨1, 221, 3, 2622469, 3030211, 0, 0, 0⟩, ⟨2, 216, 3, 3030212, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_31, tailRank_67_31)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_67_31, tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_67_31.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226736, 29074304, 9829328, 4443609424)
  | 1 => (226736, 29074304, 9829328, 4443609424)
  | 2 => (226736, 29074304, 9829328, 4443609424)
  | _ => (226736, 29074304, 9829328, 4443609424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_224_67_31.symm
  | 1, _ => groupStats_224_67_31.symm
  | 2, _ => groupStats_224_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 15 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472787⟩
  | 2 => ⟨239, 75, 34, 3200000, 472667⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 2089728, 2697099, 12464037748, 12107960393, 0⟩, ⟨1, 208, 3, 2697100, 3116981, 0, 0, 0⟩, ⟨2, 218, 3, 3116982, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_31, tailRank_67_31)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_67_31, tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_67_31.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225552, 28809088, 9776768, 4384201040)
  | 1 => (225552, 28809088, 9776768, 4384201040)
  | 2 => (225552, 28809088, 9776768, 4384201040)
  | _ => (225552, 28809088, 9776768, 4384201040)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_223_67_31.symm
  | 1, _ => groupStats_223_67_31.symm
  | 2, _ => groupStats_223_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 16 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315264⟩
  | 2 => ⟨239, 75, 34, 3200000, 315211⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 217, 3, 2220799, 2807810, 9474355175, 9118648728, 0⟩, ⟨1, 211, 3, 2807811, 3286171, 0, 0, 0⟩, ⟨2, 221, 3, 3286172, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_31, tailRank_67_31)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | 2 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_67_31, tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_67_31.symm
  | 1, _ => rank_eq_67_31.symm
  | 2, _ => rank_eq_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224368, 28545056, 9724208, 4325321904)
  | 1 => (224368, 28545056, 9724208, 4325321904)
  | 2 => (224368, 28545056, 9724208, 4325321904)
  | _ => (224368, 28545056, 9724208, 4325321904)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_222_67_31.symm
  | 1, _ => groupStats_222_67_31.symm
  | 2, _ => groupStats_222_67_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 8 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 93627⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 2351870, 2954908, 0, 0, 0⟩, ⟨1, 214, 3, 2954909, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_31, tailRank_67_31)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_67_31, tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_67_31.symm
  | 1, _ => rank_eq_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223184, 28282208, 9671648, 4266969648)
  | 1 => (223184, 28282208, 9671648, 4266969648)
  | _ => (223184, 28282208, 9671648, 4266969648)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_221_67_31.symm
  | 1, _ => groupStats_221_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 18 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41652⟩
  | 1 => ⟨239, 75, 34, 3200000, 18749⟩
  | _ => ⟨323, 109, 54, 4200000, 41652⟩
private def bonds : List AQInterval := [⟨0, 290, 4, 2482941, 3059895, 190711360648, 189804310928, 0⟩, ⟨1, 196, 2, 3059896, 3309790, 89394835440, 89239014528, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_67_31, tailRank_67_31)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (674934, 119046070, 44161104, 24789097060)
  | 1 => (222000, 28020544, 9619088, 4209141904)
  | _ => (674934, 119046070, 44161104, 24789097060)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_304_101_51.symm
  | 1, _ => groupStats_220_67_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 19 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41663⟩
  | 1 => ⟨323, 109, 54, 4200000, 313885⟩
  | _ => ⟨323, 109, 54, 4200000, 41663⟩
private def bonds : List AQInterval := [⟨0, 290, 4, 2614012, 3014158, 119118208691, 118236999304, 0⟩, ⟨1, 286, 4, 3014159, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_101_51, tailRank_101_51)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_101_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (672282, 118239862, 43982978, 24544009828)
  | 1 => (672282, 118239862, 43982978, 24544009828)
  | _ => (672282, 118239862, 43982978, 24544009828)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_303_101_51.symm
  | 1, _ => groupStats_303_101_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 4, 2745083, 2959030, 75370972615, 74479576208, 0⟩, ⟨1, 303, 4, 2959031, 3309790, 28907803323, 27586935254, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_101_51, tailRank_101_51)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_101_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669630, 117436306, 43804852, 24300532360)
  | 1 => (669630, 117436306, 43804852, 24300532360)
  | _ => (669630, 117436306, 43804852, 24300532360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_302_101_51.symm
  | 1, _ => groupStats_302_101_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 2876154, 2948274, 19678972615, 18792840428, 0⟩, ⟨1, 303, 4, 2948275, 3309790, 117821206, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | 1 => (baseRank_101_51, tailRank_101_51)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | 1, _ => rank_eq_101_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666978, 116635402, 43626726, 24058659352)
  | 1 => (666978, 116635402, 43626726, 24058659352)
  | _ => (666978, 116635402, 43626726, 24058659352)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_301_101_51.symm
  | 1, _ => groupStats_301_101_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 22 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 8 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 3007225, 3309790, 5834679760, 4515992650, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664326, 115837150, 43448600, 23818385500)
  | _ => (664326, 115837150, 43448600, 23818385500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_300_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 3138296, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (661674, 115041550, 43270474, 23579705500)
  | _ => (661674, 115041550, 43270474, 23579705500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_299_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 312, 4, 3269367, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_51, tailRank_101_51)
  | _ => (baseRank_101_51, tailRank_101_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 8) (b.u - 3)
  | 0, _ => rank_eq_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (659022, 114248602, 43092348, 23342614048)
  | _ => (659022, 114248602, 43092348, 23342614048)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 8) (b.u - 3)
  | 0, _ => groupStats_298_101_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 8 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 8 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 8 - 3 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 8 876 1480 ≤ 3309790) : HasBook d 8 3 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | _ + 26 => omega

end R8H3

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece6
