import ProximityPrize.SubmissionLower.FirstRated7040EarlyBundle000
import ProximityPrize.SubmissionLower.FirstRated7040MidLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040MidLowCore
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R2H1

namespace p1
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 41649⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | _ => ⟨300, 93, 43, 3200000, 41649⟩
private def bonds : List AQInterval := [⟨0, 241, 22, 132549, 267171, 66768235844, 61771980919, 0⟩, ⟨1, 199, 17, 267172, 371472, 6639790839, 5285529750, 0⟩, ⟨1, 201, 15, 371473, 462378, 0, 0, 1⟩, ⟨1, 163, 0, 462379, 3309790, 0, 0, 1⟩]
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
  | 0 => (baseRank_91_42, tailRank_91_42)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_91_42, tailRank_91_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_91_42.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (547175, 93861475, 32237702, 19153011625)
  | 1 => (282285, 38578950, 13306410, 6270302610)
  | _ => (547175, 93861475, 32237702, 19153011625)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 1) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_299_91_42.symm
  | 1, _ => groupStats_238_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 1 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 1 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | 2 => ⟨239, 75, 34, 3200000, 472784⟩
  | 3 => ⟨239, 75, 34, 3200000, 316003⟩
  | 4 => ⟨239, 75, 34, 3200000, 473722⟩
  | 5 => ⟨239, 75, 34, 3200000, 474075⟩
  | _ => ⟨300, 93, 43, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 249, 19, 263620, 370483, 136866164958, 133897472403, 0⟩, ⟨1, 199, 15, 370484, 423773, 0, 0, 1⟩, ⟨2, 196, 14, 423774, 513133, 0, 0, 1⟩, ⟨3, 168, 11, 513134, 615727, 0, 0, 1⟩, ⟨4, 174, 10, 615728, 739006, 84264100600, 83658384599, 0⟩, ⟨5, 135, 1, 739007, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_91_42, tailRank_91_42)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_91_42, tailRank_91_42)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_91_42.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (545025, 93218625, 32107971, 18960799475)
  | 1 => (280891, 38247178, 13239073, 6191340874)
  | 2 => (280891, 38247178, 13239073, 6191340874)
  | 3 => (280891, 38247178, 13239073, 6191340874)
  | 4 => (280891, 38247178, 13239073, 6191340874)
  | 5 => (280891, 38247178, 13239073, 6191340874)
  | _ => (545025, 93218625, 32107971, 18960799475)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_298_91_42.symm
  | 1, _ => groupStats_237_73_33.symm
  | 2, _ => groupStats_237_73_33.symm
  | 3, _ => groupStats_237_73_33.symm
  | 4, _ => groupStats_237_73_33.symm
  | 5, _ => groupStats_237_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 2 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2380⟩
  | 1 => ⟨239, 75, 34, 3200000, 315222⟩
  | 2 => ⟨239, 75, 34, 3200000, 315358⟩
  | 3 => ⟨239, 75, 34, 3200000, 473761⟩
  | 4 => ⟨239, 75, 34, 3200000, 473749⟩
  | 5 => ⟨239, 75, 34, 3200000, 473908⟩
  | _ => ⟨239, 75, 34, 3200000, 2380⟩
private def bonds : List AQInterval := [⟨0, 212, 15, 394691, 507080, 5894570095, 4690966139, 0⟩, ⟨1, 208, 15, 507081, 578256, 0, 0, 1⟩, ⟨2, 196, 11, 578257, 650707, 81338851515, 80555211627, 0⟩, ⟨3, 175, 10, 650708, 737333, 86292885900, 85681082301, 0⟩, ⟨4, 176, 9, 737334, 869058, 67662696845, 67136949745, 0⟩, ⟨5, 135, 0, 869059, 3309790, 421545600000, 421493301999, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (279497, 37916800, 13171736, 6113041288)
  | 1 => (279497, 37916800, 13171736, 6113041288)
  | 2 => (279497, 37916800, 13171736, 6113041288)
  | 3 => (279497, 37916800, 13171736, 6113041288)
  | 4 => (279497, 37916800, 13171736, 6113041288)
  | 5 => (279497, 37916800, 13171736, 6113041288)
  | _ => (279497, 37916800, 13171736, 6113041288)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_236_73_33.symm
  | 1, _ => groupStats_236_73_33.symm
  | 2, _ => groupStats_236_73_33.symm
  | 3, _ => groupStats_236_73_33.symm
  | 4, _ => groupStats_236_73_33.symm
  | 5, _ => groupStats_236_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 3 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1520⟩
  | 1 => ⟨239, 75, 34, 3200000, 2370⟩
  | 2 => ⟨239, 75, 34, 3200000, 2314⟩
  | 3 => ⟨239, 75, 34, 3200000, 472946⟩
  | 4 => ⟨239, 75, 34, 3200000, 473726⟩
  | 5 => ⟨239, 75, 34, 3200000, 473983⟩
  | _ => ⟨300, 93, 43, 3200000, 1520⟩
private def bonds : List AQInterval := [⟨0, 274, 17, 525762, 581007, 0, 0, 1⟩, ⟨1, 214, 13, 581008, 659738, 0, 0, 2⟩, ⟨2, 220, 12, 659739, 767522, 0, 0, 2⟩, ⟨3, 206, 11, 767523, 884918, 26023667685, 25253309829, 0⟩, ⟨4, 184, 9, 884919, 1050795, 85838591005, 85268570465, 0⟩, ⟨5, 139, 1, 1050796, 3309790, 366851058145, 366749229233, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_91_42, tailRank_91_42)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_91_42, tailRank_91_42)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_91_42.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (540725, 91939375, 31848509, 18580221525)
  | 1 => (278103, 37587816, 13104399, 6035401064)
  | 2 => (278103, 37587816, 13104399, 6035401064)
  | 3 => (278103, 37587816, 13104399, 6035401064)
  | 4 => (278103, 37587816, 13104399, 6035401064)
  | 5 => (278103, 37587816, 13104399, 6035401064)
  | _ => (540725, 91939375, 31848509, 18580221525)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_296_91_42.symm
  | 1, _ => groupStats_235_73_33.symm
  | 2, _ => groupStats_235_73_33.symm
  | 3, _ => groupStats_235_73_33.symm
  | 4, _ => groupStats_235_73_33.symm
  | 5, _ => groupStats_235_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 4 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93544⟩
  | 1 => ⟨239, 75, 34, 3200000, 315096⟩
  | 2 => ⟨239, 75, 34, 3200000, 472717⟩
  | 3 => ⟨239, 75, 34, 3200000, 473752⟩
  | 4 => ⟨239, 75, 34, 3200000, 473720⟩
  | 5 => ⟨239, 75, 34, 3200000, 474113⟩
  | _ => ⟨239, 75, 34, 3200000, 93544⟩
private def bonds : List AQInterval := [⟨0, 219, 12, 656833, 772453, 0, 0, 2⟩, ⟨1, 222, 12, 772454, 832031, 0, 0, 0⟩, ⟨2, 211, 10, 832032, 917635, 90058903766, 89294925700, 0⟩, ⟨3, 185, 9, 917636, 1059305, 23054696845, 22534483925, 0⟩, ⟨4, 187, 8, 1059306, 1268478, 85947553440, 85442006097, 0⟩, ⟨5, 137, 1, 1268479, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (276709, 37260226, 13037062, 5958417414)
  | 1 => (276709, 37260226, 13037062, 5958417414)
  | 2 => (276709, 37260226, 13037062, 5958417414)
  | 3 => (276709, 37260226, 13037062, 5958417414)
  | 4 => (276709, 37260226, 13037062, 5958417414)
  | 5 => (276709, 37260226, 13037062, 5958417414)
  | _ => (276709, 37260226, 13037062, 5958417414)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_234_73_33.symm
  | 1, _ => groupStats_234_73_33.symm
  | 2, _ => groupStats_234_73_33.symm
  | 3, _ => groupStats_234_73_33.symm
  | 4, _ => groupStats_234_73_33.symm
  | 5, _ => groupStats_234_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 5 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2405⟩
  | 1 => ⟨239, 75, 34, 3200000, 210273⟩
  | 2 => ⟨239, 75, 34, 3200000, 473677⟩
  | 3 => ⟨239, 75, 34, 3200000, 473656⟩
  | 4 => ⟨239, 75, 34, 3200000, 473979⟩
  | _ => ⟨239, 75, 34, 3200000, 2405⟩
private def bonds : List AQInterval := [⟨0, 229, 12, 787904, 904845, 9847167255, 8880145524, 0⟩, ⟨1, 225, 12, 904846, 1000269, 0, 0, 0⟩, ⟨2, 191, 9, 1000270, 1158204, 36686617465, 36133199465, 0⟩, ⟨3, 193, 8, 1158205, 1388671, 40769976960, 40279371903, 0⟩, ⟨4, 141, 1, 1388672, 3309790, 349007858145, 348908242905, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (275315, 36934030, 12969725, 5882087550)
  | 1 => (275315, 36934030, 12969725, 5882087550)
  | 2 => (275315, 36934030, 12969725, 5882087550)
  | 3 => (275315, 36934030, 12969725, 5882087550)
  | 4 => (275315, 36934030, 12969725, 5882087550)
  | _ => (275315, 36934030, 12969725, 5882087550)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_233_73_33.symm
  | 1, _ => groupStats_233_73_33.symm
  | 2, _ => groupStats_233_73_33.symm
  | 3, _ => groupStats_233_73_33.symm
  | 4, _ => groupStats_233_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 6 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 5859⟩
  | 1 => ⟨239, 75, 34, 3200000, 12606⟩
  | 2 => ⟨239, 75, 34, 3200000, 473653⟩
  | 3 => ⟨239, 75, 34, 3200000, 473649⟩
  | 4 => ⟨239, 75, 34, 3200000, 473416⟩
  | _ => ⟨323, 109, 54, 4200000, 5859⟩
private def bonds : List AQInterval := [⟨0, 310, 15, 918975, 1019778, 63672387775, 60485515136, 0⟩, ⟨1, 222, 11, 1019779, 1156481, 0, 0, 0⟩, ⟨2, 193, 8, 1156482, 1370146, 40769976960, 40279371903, 0⟩, ⟨3, 195, 7, 1370147, 1683570, 59048514405, 58610207349, 0⟩, ⟨4, 166, 2, 1683571, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (782595, 143849475, 54224775, 31162113675)
  | 1 => (273921, 36609228, 12902388, 5806408684)
  | 2 => (273921, 36609228, 12902388, 5806408684)
  | 3 => (273921, 36609228, 12902388, 5806408684)
  | 4 => (273921, 36609228, 12902388, 5806408684)
  | _ => (782595, 143849475, 54224775, 31162113675)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_316_107_53.symm
  | 1, _ => groupStats_232_73_33.symm
  | 2, _ => groupStats_232_73_33.symm
  | 3, _ => groupStats_232_73_33.symm
  | 4, _ => groupStats_232_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 7 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2306⟩
  | 1 => ⟨323, 109, 54, 4200000, 139635⟩
  | 2 => ⟨239, 75, 34, 3200000, 315872⟩
  | 3 => ⟨239, 75, 34, 3200000, 473708⟩
  | 4 => ⟨239, 75, 34, 3200000, 474060⟩
  | _ => ⟨323, 109, 54, 4200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 315, 14, 1050046, 1077562, 254738879724, 251570450514, 0⟩, ⟨1, 312, 14, 1077563, 1222669, 0, 0, 0⟩, ⟨2, 196, 8, 1222670, 1433783, 48315541680, 47809994337, 0⟩, ⟨3, 188, 6, 1433784, 1747743, 65967118000, 65608779845, 0⟩, ⟨4, 141, 1, 1747744, 3309790, 322729461085, 322634273189, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_107_53, tailRank_107_53)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_107_53.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (779625, 142910955, 54013410, 30865541355)
  | 1 => (779625, 142910955, 54013410, 30865541355)
  | 2 => (272527, 36285820, 12835051, 5731378028)
  | 3 => (272527, 36285820, 12835051, 5731378028)
  | 4 => (272527, 36285820, 12835051, 5731378028)
  | _ => (779625, 142910955, 54013410, 30865541355)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_315_107_53.symm
  | 1, _ => groupStats_315_107_53.symm
  | 2, _ => groupStats_231_73_33.symm
  | 3, _ => groupStats_231_73_33.symm
  | 4, _ => groupStats_231_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 8 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41766⟩
  | 1 => ⟨239, 75, 34, 3200000, 41779⟩
  | 2 => ⟨239, 75, 34, 3200000, 473645⟩
  | 3 => ⟨239, 75, 34, 3200000, 473638⟩
  | 4 => ⟨239, 75, 34, 3200000, 473436⟩
  | _ => ⟨239, 75, 34, 3200000, 41766⟩
private def bonds : List AQInterval := [⟨0, 236, 10, 1181117, 1225882, 1498830644, 716810119, 0⟩, ⟨1, 228, 9, 1225883, 1367723, 55393447256, 54690735421, 0⟩, ⟨2, 195, 7, 1367724, 1620210, 59048514405, 58610207349, 0⟩, ⟨3, 196, 6, 1620211, 1995215, 40744700360, 40382488279, 0⟩, ⟨4, 169, 2, 1995216, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (271133, 35963806, 12767714, 5656992794)
  | 1 => (271133, 35963806, 12767714, 5656992794)
  | 2 => (271133, 35963806, 12767714, 5656992794)
  | 3 => (271133, 35963806, 12767714, 5656992794)
  | 4 => (271133, 35963806, 12767714, 5656992794)
  | _ => (271133, 35963806, 12767714, 5656992794)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_230_73_33.symm
  | 1, _ => groupStats_230_73_33.symm
  | 2, _ => groupStats_230_73_33.symm
  | 3, _ => groupStats_230_73_33.symm
  | 4, _ => groupStats_230_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 18736⟩
  | 1 => ⟨239, 75, 34, 3200000, 473586⟩
  | 2 => ⟨239, 75, 34, 3200000, 473783⟩
  | 3 => ⟨239, 75, 34, 3200000, 473541⟩
  | _ => ⟨239, 75, 34, 3200000, 18736⟩
private def bonds : List AQInterval := [⟨0, 236, 9, 1312188, 1534782, 8583860414, 7892179621, 0⟩, ⟨1, 203, 7, 1534783, 1830260, 26120504115, 25682197059, 0⟩, ⟨2, 179, 4, 1830261, 2317342, 136911412000, 136660990355, 0⟩, ⟨3, 170, 2, 2317343, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (269739, 35643186, 12700377, 5583250194)
  | 1 => (269739, 35643186, 12700377, 5583250194)
  | 2 => (269739, 35643186, 12700377, 5583250194)
  | 3 => (269739, 35643186, 12700377, 5583250194)
  | _ => (269739, 35643186, 12700377, 5583250194)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_229_73_33.symm
  | 1, _ => groupStats_229_73_33.symm
  | 2, _ => groupStats_229_73_33.symm
  | 3, _ => groupStats_229_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 8586⟩
  | 1 => ⟨239, 75, 34, 3200000, 473600⟩
  | 2 => ⟨239, 75, 34, 3200000, 473825⟩
  | _ => ⟨323, 109, 54, 4200000, 8586⟩
private def bonds : List AQInterval := [⟨0, 305, 11, 1443259, 1741198, 41549463904, 39427105874, 0⟩, ⟨1, 201, 6, 1741199, 2137599, 55752656260, 55371074549, 0⟩, ⟨2, 149, 1, 2137600, 3309790, 330191852265, 330092237025, 0⟩]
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
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (770715, 140113215, 53379315, 29987045055)
  | 1 => (268345, 35323960, 12633040, 5510147440)
  | 2 => (268345, 35323960, 12633040, 5510147440)
  | _ => (770715, 140113215, 53379315, 29987045055)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_312_107_53.symm
  | 1, _ => groupStats_228_73_33.symm
  | 2, _ => groupStats_228_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315487⟩
  | 2 => ⟨239, 75, 34, 3200000, 473144⟩
  | 3 => ⟨239, 75, 34, 3200000, 473076⟩
  | 4 => ⟨239, 75, 34, 3200000, 473086⟩
  | 5 => ⟨239, 75, 34, 3200000, 473380⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 8, 1574330, 1670643, 44225578059, 43576180545, 0⟩, ⟨1, 221, 7, 1670644, 1821622, 20776390925, 20293810429, 0⟩, ⟨2, 215, 6, 1821623, 1980137, 48539785700, 48131086507, 0⟩, ⟨3, 222, 6, 1980138, 2206119, 20315776880, 19907077687, 0⟩, ⟨4, 217, 5, 2206120, 2488815, 73467936375, 73115962527, 0⟩, ⟨5, 162, 1, 2488816, 3309790, 358742236095, 358632659331, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (266951, 35006128, 12565703, 5437681744)
  | 1 => (266951, 35006128, 12565703, 5437681744)
  | 2 => (266951, 35006128, 12565703, 5437681744)
  | 3 => (266951, 35006128, 12565703, 5437681744)
  | 4 => (266951, 35006128, 12565703, 5437681744)
  | 5 => (266951, 35006128, 12565703, 5437681744)
  | _ => (266951, 35006128, 12565703, 5437681744)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_227_73_33.symm
  | 1, _ => groupStats_227_73_33.symm
  | 2, _ => groupStats_227_73_33.symm
  | 3, _ => groupStats_227_73_33.symm
  | 4, _ => groupStats_227_73_33.symm
  | 5, _ => groupStats_227_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 12 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93553⟩
  | 1 => ⟨239, 75, 34, 3200000, 473089⟩
  | 2 => ⟨239, 75, 34, 3200000, 473053⟩
  | 3 => ⟨239, 75, 34, 3200000, 473087⟩
  | 4 => ⟨239, 75, 34, 3200000, 473200⟩
  | _ => ⟨239, 75, 34, 3200000, 93553⟩
private def bonds : List AQInterval := [⟨0, 250, 8, 1705401, 1870991, 1831989621, 1192441677, 0⟩, ⟨1, 218, 6, 1870992, 2053248, 57544559240, 57124238269, 0⟩, ⟨2, 225, 6, 2053249, 2278575, 29320550420, 28900229449, 0⟩, ⟨3, 219, 5, 2278576, 2584642, 79957521675, 79598906811, 0⟩, ⟨4, 167, 1, 2584643, 3309790, 366691030215, 366578132943, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265557, 34689690, 12498366, 5365850318)
  | 1 => (265557, 34689690, 12498366, 5365850318)
  | 2 => (265557, 34689690, 12498366, 5365850318)
  | 3 => (265557, 34689690, 12498366, 5365850318)
  | 4 => (265557, 34689690, 12498366, 5365850318)
  | _ => (265557, 34689690, 12498366, 5365850318)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_226_73_33.symm
  | 1, _ => groupStats_226_73_33.symm
  | 2, _ => groupStats_226_73_33.symm
  | 3, _ => groupStats_226_73_33.symm
  | 4, _ => groupStats_226_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 13 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 470179⟩
  | 1 => ⟨239, 75, 34, 3200000, 473069⟩
  | 2 => ⟨239, 75, 34, 3200000, 473095⟩
  | 3 => ⟨239, 75, 34, 3200000, 473032⟩
  | 4 => ⟨239, 75, 34, 3200000, 473063⟩
  | _ => ⟨323, 109, 54, 4200000, 470179⟩
private def bonds : List AQInterval := [⟨0, 332, 10, 1836472, 2035150, 51432073469, 49312578603, 0⟩, ⟨1, 224, 6, 2035151, 2249887, 26318959240, 25902512195, 0⟩, ⟨2, 218, 5, 2249888, 2516302, 76712729025, 76357434669, 0⟩, ⟨3, 227, 5, 2516303, 2868954, 19938336375, 19593003543, 0⟩, ⟨4, 188, 2, 2868955, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761805, 137342205, 52745220, 29125255005)
  | 1 => (264163, 34374646, 12431029, 5294650374)
  | 2 => (264163, 34374646, 12431029, 5294650374)
  | 3 => (264163, 34374646, 12431029, 5294650374)
  | 4 => (264163, 34374646, 12431029, 5294650374)
  | _ => (761805, 137342205, 52745220, 29125255005)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_309_107_53.symm
  | 1, _ => groupStats_225_73_33.symm
  | 2, _ => groupStats_225_73_33.symm
  | 3, _ => groupStats_225_73_33.symm
  | 4, _ => groupStats_225_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 14 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 62487⟩
  | 1 => ⟨239, 75, 34, 3200000, 473029⟩
  | 2 => ⟨239, 75, 34, 3200000, 473063⟩
  | 3 => ⟨239, 75, 34, 3200000, 473090⟩
  | 4 => ⟨239, 75, 34, 3200000, 473105⟩
  | _ => ⟨239, 75, 34, 3200000, 62487⟩
private def bonds : List AQInterval := [⟨0, 248, 7, 1967543, 2184145, 37944185839, 37378056296, 0⟩, ⟨1, 230, 6, 2184146, 2400901, 0, 0, 0⟩, ⟨2, 223, 5, 2400902, 2717476, 49947929025, 49595955177, 0⟩, ⟨3, 216, 4, 2717477, 3140806, 84687312040, 84403685315, 0⟩, ⟨4, 190, 2, 3140807, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262769, 34060996, 12363692, 5224079124)
  | 1 => (262769, 34060996, 12363692, 5224079124)
  | 2 => (262769, 34060996, 12363692, 5224079124)
  | 3 => (262769, 34060996, 12363692, 5224079124)
  | 4 => (262769, 34060996, 12363692, 5224079124)
  | _ => (262769, 34060996, 12363692, 5224079124)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_224_73_33.symm
  | 1, _ => groupStats_224_73_33.symm
  | 2, _ => groupStats_224_73_33.symm
  | 3, _ => groupStats_224_73_33.symm
  | 4, _ => groupStats_224_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 15 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 62553⟩
  | 1 => ⟨239, 75, 34, 3200000, 473083⟩
  | 2 => ⟨239, 75, 34, 3200000, 473138⟩
  | 3 => ⟨239, 75, 34, 3200000, 473101⟩
  | _ => ⟨239, 75, 34, 3200000, 62553⟩
private def bonds : List AQInterval := [⟨0, 229, 6, 2098614, 2346830, 41323715140, 40887898862, 0⟩, ⟨1, 221, 5, 2346831, 2636087, 43458343725, 43113010893, 0⟩, ⟨2, 213, 4, 2636088, 2983233, 110479306160, 110190145255, 0⟩, ⟨3, 205, 3, 2983234, 3309790, 165577077415, 165349069199, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261375, 33748740, 12296355, 5154133780)
  | 1 => (261375, 33748740, 12296355, 5154133780)
  | 2 => (261375, 33748740, 12296355, 5154133780)
  | 3 => (261375, 33748740, 12296355, 5154133780)
  | _ => (261375, 33748740, 12296355, 5154133780)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_223_73_33.symm
  | 1, _ => groupStats_223_73_33.symm
  | 2, _ => groupStats_223_73_33.symm
  | 3, _ => groupStats_223_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 16 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 140347⟩
  | 1 => ⟨239, 75, 34, 3200000, 473050⟩
  | 2 => ⟨239, 75, 34, 3200000, 473111⟩
  | 3 => ⟨239, 75, 34, 3200000, 473168⟩
  | _ => ⟨239, 75, 34, 3200000, 140347⟩
private def bonds : List AQInterval := [⟨0, 234, 6, 2229685, 2461291, 7099723960, 6671655137, 0⟩, ⟨1, 225, 5, 2461292, 2785465, 56437514325, 56078899461, 0⟩, ⟨2, 217, 4, 2785466, 3191876, 88175306160, 87888912345, 0⟩, ⟨3, 189, 2, 3191877, 3309790, 244194856020, 244028000493, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259981, 33437878, 12229018, 5084811554)
  | 1 => (259981, 33437878, 12229018, 5084811554)
  | 2 => (259981, 33437878, 12229018, 5084811554)
  | 3 => (259981, 33437878, 12229018, 5084811554)
  | _ => (259981, 33437878, 12229018, 5084811554)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_222_73_33.symm
  | 1, _ => groupStats_222_73_33.symm
  | 2, _ => groupStats_222_73_33.symm
  | 3, _ => groupStats_222_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 17 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 210174⟩
  | 1 => ⟨239, 75, 34, 3200000, 473135⟩
  | 2 => ⟨239, 75, 34, 3200000, 473030⟩
  | _ => ⟨239, 75, 34, 3200000, 210174⟩
private def bonds : List AQInterval := [⟨0, 249, 6, 2360756, 2678396, 2373244646, 1914274534, 0⟩, ⟨1, 214, 4, 2678397, 3009146, 113967300280, 113675372285, 0⟩, ⟨2, 224, 4, 3009147, 3309790, 76335288520, 76043360525, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258587, 33128410, 12161681, 5016109658)
  | 1 => (258587, 33128410, 12161681, 5016109658)
  | 2 => (258587, 33128410, 12161681, 5016109658)
  | _ => (258587, 33128410, 12161681, 5016109658)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_221_73_33.symm
  | 1, _ => groupStats_221_73_33.symm
  | 2, _ => groupStats_221_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 140357⟩
  | 1 => ⟨239, 75, 34, 3200000, 473096⟩
  | 2 => ⟨239, 75, 34, 3200000, 472983⟩
  | _ => ⟨239, 75, 34, 3200000, 140357⟩
private def bonds : List AQInterval := [⟨0, 228, 5, 2491827, 2859034, 66159092275, 65790517475, 0⟩, ⟨1, 219, 4, 2859035, 3270166, 95151294400, 94859366405, 0⟩, ⟨2, 231, 4, 3270167, 3309790, 28239294400, 27955667675, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257193, 32820336, 12094344, 4948025304)
  | 1 => (257193, 32820336, 12094344, 4948025304)
  | 2 => (257193, 32820336, 12094344, 4948025304)
  | _ => (257193, 32820336, 12094344, 4948025304)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_220_73_33.symm
  | 1, _ => groupStats_220_73_33.symm
  | 2, _ => groupStats_220_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 315377⟩
  | 1 => ⟨239, 75, 34, 3200000, 473030⟩
  | _ => ⟨239, 75, 34, 3200000, 315377⟩
private def bonds : List AQInterval := [⟨0, 233, 5, 2622898, 3009260, 39394292275, 39029037983, 0⟩, ⟨1, 224, 4, 3009261, 3309790, 76335288520, 76043360525, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255799, 32513656, 12027007, 4880555704)
  | 1 => (255799, 32513656, 12027007, 4880555704)
  | _ => (255799, 32513656, 12027007, 4880555704)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_219_73_33.symm
  | 1, _ => groupStats_219_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 315341⟩
  | 1 => ⟨239, 75, 34, 3200000, 473014⟩
  | _ => ⟨239, 75, 34, 3200000, 315341⟩
private def bonds : List AQInterval := [⟨0, 238, 5, 2753969, 3126133, 12629492275, 12267558491, 0⟩, ⟨1, 227, 4, 3126134, 3309790, 50543294400, 50256900585, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (254405, 32208370, 11959670, 4813698070)
  | 1 => (254405, 32208370, 11959670, 4813698070)
  | _ => (254405, 32208370, 11959670, 4813698070)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_218_73_33.symm
  | 1, _ => groupStats_218_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93691⟩
  | _ => ⟨239, 75, 34, 3200000, 93691⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 2885040, 3309790, 65871306160, 65587679435, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (253011, 31904478, 11892333, 4747449614)
  | _ => (253011, 31904478, 11892333, 4747449614)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_217_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 210376⟩
  | _ => ⟨239, 75, 34, 3200000, 210376⟩
private def bonds : List AQInterval := [⟨0, 226, 4, 3016111, 3309790, 83298476760, 83001016173, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251617, 31601980, 11824996, 4681807548)
  | _ => (251617, 31601980, 11824996, 4681807548)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_216_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 315379⟩
  | _ => ⟨239, 75, 34, 3200000, 315379⟩
private def bonds : List AQInterval := [⟨0, 230, 4, 3147182, 3309790, 60994476760, 60699783263, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250223, 31300876, 11757659, 4616769084)
  | _ => (250223, 31300876, 11757659, 4616769084)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_215_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 472869⟩
  | _ => ⟨239, 75, 34, 3200000, 472869⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 3278253, 3309790, 38690476760, 38398550353, 0⟩]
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
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248829, 31001166, 11690322, 4552331434)
  | _ => (248829, 31001166, 11690322, 4552331434)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_214_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 2 - 1 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 2 876 1480 ≤ 3309790) : HasBook d 2 1 := by
  match d with
  | 0 => omega
  | 1 => exact p1.offer
  | 2 => exact p2.offer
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

end R2H1

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R3H1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 18720⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | 2 => ⟨239, 75, 34, 3200000, 473711⟩
  | 3 => ⟨239, 75, 34, 3200000, 474117⟩
  | _ => ⟨239, 75, 34, 3200000, 18720⟩
private def bonds : List AQInterval := [⟨0, 198, 12, 262139, 539939, 0, 0, 0⟩, ⟨1, 202, 10, 539940, 718835, 12718089105, 11957885715, 0⟩, ⟨2, 168, 7, 718836, 925206, 83406976145, 82990157905, 0⟩, ⟨3, 135, 1, 925207, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (274720, 37343220, 12788590, 6041688140)
  | 1 => (274720, 37343220, 12788590, 6041688140)
  | 2 => (274720, 37343220, 12788590, 6041688140)
  | 3 => (274720, 37343220, 12788590, 6041688140)
  | _ => (274720, 37343220, 12788590, 6041688140)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_237_72_33.symm
  | 1, _ => groupStats_237_72_33.symm
  | 2, _ => groupStats_237_72_33.symm
  | 3, _ => groupStats_237_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 2 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93537⟩
  | 1 => ⟨239, 75, 34, 3200000, 472767⟩
  | 2 => ⟨239, 75, 34, 3200000, 473687⟩
  | 3 => ⟨239, 75, 34, 3200000, 473834⟩
  | 4 => ⟨239, 75, 34, 3200000, 2251⟩
  | _ => ⟨239, 75, 34, 3200000, 93537⟩
private def bonds : List AQInterval := [⟨0, 200, 11, 393210, 650424, 13873009741, 13001755526, 0⟩, ⟨1, 196, 9, 650425, 806392, 63982313196, 63304713993, 0⟩, ⟨2, 172, 7, 806393, 999984, 90958934985, 90524839305, 0⟩, ⟨3, 148, 2, 999985, 2225910, 312575706000, 312420209040, 0⟩, ⟨4, 164, 2, 2225911, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (273360, 37020900, 12723735, 5965298300)
  | 1 => (273360, 37020900, 12723735, 5965298300)
  | 2 => (273360, 37020900, 12723735, 5965298300)
  | 3 => (273360, 37020900, 12723735, 5965298300)
  | 4 => (273360, 37020900, 12723735, 5965298300)
  | _ => (273360, 37020900, 12723735, 5965298300)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_236_72_33.symm
  | 1, _ => groupStats_236_72_33.symm
  | 2, _ => groupStats_236_72_33.symm
  | 3, _ => groupStats_236_72_33.symm
  | 4, _ => groupStats_236_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 3 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 472784⟩
  | 2 => ⟨239, 75, 34, 3200000, 473734⟩
  | 3 => ⟨239, 75, 34, 3200000, 473710⟩
  | 4 => ⟨239, 75, 34, 3200000, 474158⟩
  | _ => ⟨300, 93, 43, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 268, 13, 524281, 738623, 29502975726, 26551877814, 0⟩, ⟨1, 200, 9, 738624, 886834, 14478379325, 13833174925, 0⟩, ⟨2, 174, 7, 886835, 1046833, 94734914405, 94292180005, 0⟩, ⟨3, 175, 6, 1046834, 1289577, 113343073900, 112961350460, 0⟩, ⟨4, 136, 1, 1289578, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42, tailRank_90_42)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_90_42, tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530964, 90156423, 30960258, 18211881891)
  | 1 => (272000, 36699940, 12658880, 5889551740)
  | 2 => (272000, 36699940, 12658880, 5889551740)
  | 3 => (272000, 36699940, 12658880, 5889551740)
  | 4 => (272000, 36699940, 12658880, 5889551740)
  | _ => (530964, 90156423, 30960258, 18211881891)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_296_90_42.symm
  | 1, _ => groupStats_235_72_33.symm
  | 2, _ => groupStats_235_72_33.symm
  | 3, _ => groupStats_235_72_33.symm
  | 4, _ => groupStats_235_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 4 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2346⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | 2 => ⟨239, 75, 34, 3200000, 473760⟩
  | 3 => ⟨239, 75, 34, 3200000, 473729⟩
  | 4 => ⟨239, 75, 34, 3200000, 474159⟩
  | _ => ⟨239, 75, 34, 3200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 215, 10, 655352, 770624, 925023250, 0, 0⟩, ⟨1, 208, 9, 770625, 903902, 24161473590, 23473091073, 0⟩, ⟨0, 214, 9, 903903, 1024569, 0, 0, 0⟩, ⟨2, 173, 6, 1024570, 1210378, 108863091540, 108488926980, 0⟩, ⟨3, 180, 6, 1210379, 1472963, 80639082720, 80264918160, 0⟩, ⟨4, 137, 1, 1472964, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (270640, 36380340, 12594025, 5814445740)
  | 1 => (270640, 36380340, 12594025, 5814445740)
  | 2 => (270640, 36380340, 12594025, 5814445740)
  | 3 => (270640, 36380340, 12594025, 5814445740)
  | 4 => (270640, 36380340, 12594025, 5814445740)
  | _ => (270640, 36380340, 12594025, 5814445740)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_234_72_33.symm
  | 1, _ => groupStats_234_72_33.symm
  | 2, _ => groupStats_234_72_33.symm
  | 3, _ => groupStats_234_72_33.symm
  | 4, _ => groupStats_234_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 1031⟩
  | 3 => ⟨239, 75, 34, 3200000, 2346⟩
  | 4 => ⟨239, 75, 34, 3200000, 472996⟩
  | 5 => ⟨239, 75, 34, 3200000, 473725⟩
  | 6 => ⟨239, 75, 34, 3200000, 473774⟩
  | 7 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 216, 9, 786423, 854070, 34142168854, 33410967902, 0⟩, ⟨1, 213, 9, 854071, 902563, 30321407920, 29606190188, 0⟩, ⟨2, 221, 9, 902564, 918326, 0, 0, 0⟩, ⟨3, 213, 9, 918327, 979471, 0, 0, 0⟩, ⟨3, 218, 9, 979472, 1083991, 0, 0, 0⟩, ⟨4, 200, 7, 1083992, 1237018, 47758790925, 47272862925, 0⟩, ⟨5, 181, 6, 1237019, 1472697, 82879073900, 82501129900, 0⟩, ⟨6, 163, 3, 1472698, 2199436, 209391556795, 209189626715, 0⟩, ⟨7, 210, 3, 2199437, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | 6 => (baseRank_75_34, tailRank_75_34)
  | 7 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 8 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | 6, _ => rank_eq_75_34.symm
  | 7, _ => rank_eq_75_34.symm
  | k + 8, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | 6 => (297675, 40970615, 14411530, 6693128785)
  | 7 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 8 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | 6, _ => groupStats_239_75_34.symm
  | 7, _ => groupStats_239_75_34.symm
  | k + 8, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | 6 => (baseRank_72_33, tailRank_72_33)
  | 7 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 8) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | 6, _ => rank_eq_72_33.symm
  | 7, _ => rank_eq_72_33.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (269280, 36062100, 12529170, 5739977580)
  | 1 => (269280, 36062100, 12529170, 5739977580)
  | 2 => (269280, 36062100, 12529170, 5739977580)
  | 3 => (269280, 36062100, 12529170, 5739977580)
  | 4 => (269280, 36062100, 12529170, 5739977580)
  | 5 => (269280, 36062100, 12529170, 5739977580)
  | 6 => (269280, 36062100, 12529170, 5739977580)
  | 7 => (269280, 36062100, 12529170, 5739977580)
  | _ => (269280, 36062100, 12529170, 5739977580)
private theorem hpS : ∀ i, decide (i < 8) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_233_72_33.symm
  | 1, _ => groupStats_233_72_33.symm
  | 2, _ => groupStats_233_72_33.symm
  | 3, _ => groupStats_233_72_33.symm
  | 4, _ => groupStats_233_72_33.symm
  | 5, _ => groupStats_233_72_33.symm
  | 6, _ => groupStats_233_72_33.symm
  | 7, _ => groupStats_233_72_33.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 8 book 876 1480 3309790 (323, 109, 54, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 8)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 3 1 :=
  ⟨8, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 5772⟩
  | 2 => ⟨239, 75, 34, 3200000, 315698⟩
  | 3 => ⟨239, 75, 34, 3200000, 473679⟩
  | 4 => ⟨239, 75, 34, 3200000, 473874⟩
  | 5 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 9, 917494, 1077768, 0, 0, 0⟩, ⟨1, 223, 9, 1077769, 1198815, 0, 0, 0⟩, ⟨2, 188, 6, 1198816, 1352265, 98559012160, 98154612080, 0⟩, ⟨3, 186, 6, 1352266, 1624805, 50175082720, 49804697600, 0⟩, ⟨4, 154, 2, 1624806, 2756996, 253055711880, 252909933480, 0⟩, ⟨5, 212, 3, 2756997, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (267920, 35745220, 12464315, 5666144540)
  | 1 => (267920, 35745220, 12464315, 5666144540)
  | 2 => (267920, 35745220, 12464315, 5666144540)
  | 3 => (267920, 35745220, 12464315, 5666144540)
  | 4 => (267920, 35745220, 12464315, 5666144540)
  | 5 => (267920, 35745220, 12464315, 5666144540)
  | _ => (267920, 35745220, 12464315, 5666144540)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_232_72_33.symm
  | 1, _ => groupStats_232_72_33.symm
  | 2, _ => groupStats_232_72_33.symm
  | 3, _ => groupStats_232_72_33.symm
  | 4, _ => groupStats_232_72_33.symm
  | 5, _ => groupStats_232_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 7 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41651⟩
  | 1 => ⟨239, 75, 34, 3200000, 2410⟩
  | 2 => ⟨239, 75, 34, 3200000, 93617⟩
  | 3 => ⟨239, 75, 34, 3200000, 473745⟩
  | 4 => ⟨239, 75, 34, 3200000, 473968⟩
  | _ => ⟨323, 109, 54, 4200000, 41651⟩
private def bonds : List AQInterval := [⟨0, 305, 12, 1048565, 1157055, 38142839280, 34184827092, 0⟩, ⟨1, 227, 8, 1157056, 1320355, 16702378059, 16056395142, 0⟩, ⟨2, 210, 6, 1320356, 1537866, 103963671050, 103502579767, 0⟩, ⟨3, 182, 5, 1537867, 1877795, 82895246625, 82585872465, 0⟩, ⟨4, 144, 1, 1877796, 3309790, 307663858145, 307569372145, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (766908, 140402727, 52652691, 30310518735)
  | 1 => (266560, 35429700, 12399460, 5592943900)
  | 2 => (266560, 35429700, 12399460, 5592943900)
  | 3 => (266560, 35429700, 12399460, 5592943900)
  | 4 => (266560, 35429700, 12399460, 5592943900)
  | _ => (766908, 140402727, 52652691, 30310518735)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_315_106_53.symm
  | 1, _ => groupStats_231_72_33.symm
  | 2, _ => groupStats_231_72_33.symm
  | 3, _ => groupStats_231_72_33.symm
  | 4, _ => groupStats_231_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 8 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 62501⟩
  | 2 => ⟨239, 75, 34, 3200000, 140271⟩
  | 3 => ⟨239, 75, 34, 3200000, 473704⟩
  | 4 => ⟨239, 75, 34, 3200000, 473948⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 8, 1179636, 1286476, 17277618600, 16330059000, 0⟩, ⟨1, 226, 8, 1286477, 1413196, 0, 0, 0⟩, ⟨2, 213, 6, 1413197, 1644870, 110741244646, 110268830129, 0⟩, ⟨3, 186, 5, 1644871, 2013262, 54191253975, 53888358855, 0⟩, ⟨4, 134, 0, 2013263, 3309790, 378624000000, 378577026960, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265200, 35115540, 12334605, 5520372940)
  | 1 => (265200, 35115540, 12334605, 5520372940)
  | 2 => (265200, 35115540, 12334605, 5520372940)
  | 3 => (265200, 35115540, 12334605, 5520372940)
  | 4 => (265200, 35115540, 12334605, 5520372940)
  | _ => (265200, 35115540, 12334605, 5520372940)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_230_72_33.symm
  | 1, _ => groupStats_230_72_33.symm
  | 2, _ => groupStats_230_72_33.symm
  | 3, _ => groupStats_230_72_33.symm
  | 4, _ => groupStats_230_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 9 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 3953⟩
  | 3 => ⟨239, 75, 34, 3200000, 473716⟩
  | 4 => ⟨239, 75, 34, 3200000, 473713⟩
  | 5 => ⟨239, 75, 34, 3200000, 473467⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 307, 10, 1310707, 1405323, 144986921955, 142798432856, 0⟩, ⟨1, 228, 7, 1405324, 1469594, 52465775735, 51893833318, 0⟩, ⟨2, 214, 6, 1469595, 1655419, 68994088681, 68544335321, 0⟩, ⟨3, 186, 5, 1655420, 1977313, 54191253975, 53888358855, 0⟩, ⟨4, 184, 4, 1977314, 2513015, 79743406120, 79497742520, 0⟩, ⟨5, 174, 2, 2513016, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761076, 138568563, 52241517, 29733672699)
  | 1 => (263840, 34802740, 12269750, 5448428940)
  | 2 => (263840, 34802740, 12269750, 5448428940)
  | 3 => (263840, 34802740, 12269750, 5448428940)
  | 4 => (263840, 34802740, 12269750, 5448428940)
  | 5 => (263840, 34802740, 12269750, 5448428940)
  | _ => (761076, 138568563, 52241517, 29733672699)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_313_106_53.symm
  | 1, _ => groupStats_229_72_33.symm
  | 2, _ => groupStats_229_72_33.symm
  | 3, _ => groupStats_229_72_33.symm
  | 4, _ => groupStats_229_72_33.symm
  | 5, _ => groupStats_229_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139615⟩
  | 1 => ⟨239, 75, 34, 3200000, 315427⟩
  | 2 => ⟨239, 75, 34, 3200000, 473754⟩
  | 3 => ⟨239, 75, 34, 3200000, 473999⟩
  | _ => ⟨323, 109, 54, 4200000, 139615⟩
private def bonds : List AQInterval := [⟨0, 310, 10, 1441778, 1639134, 0, 0, 0⟩, ⟨1, 222, 7, 1639135, 1933201, 0, 0, 0⟩, ⟨2, 182, 4, 1933202, 2373166, 107391394360, 107137631960, 0⟩, ⟨3, 146, 1, 2373167, 3309790, 277551859615, 277461692975, 0⟩]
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
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (758160, 137655855, 52035930, 29447995095)
  | 1 => (262480, 34491300, 12204895, 5377109180)
  | 2 => (262480, 34491300, 12204895, 5377109180)
  | 3 => (262480, 34491300, 12204895, 5377109180)
  | _ => (758160, 137655855, 52035930, 29447995095)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_312_106_53.symm
  | 1, _ => groupStats_228_72_33.symm
  | 2, _ => groupStats_228_72_33.symm
  | 3, _ => groupStats_228_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 472857⟩
  | 2 => ⟨239, 75, 34, 3200000, 473684⟩
  | 3 => ⟨239, 75, 34, 3200000, 474188⟩
  | _ => ⟨239, 75, 34, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 237, 7, 1572849, 1788570, 16749916275, 15920599155, 0⟩, ⟨1, 221, 6, 1788571, 2124021, 40766879864, 40317128092, 0⟩, ⟨2, 188, 4, 2124022, 2673155, 91519382600, 91262920600, 0⟩, ⟨3, 143, 1, 2673156, 3309790, 252847865495, 252763098055, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261120, 34181220, 12140040, 5306410940)
  | 1 => (261120, 34181220, 12140040, 5306410940)
  | 2 => (261120, 34181220, 12140040, 5306410940)
  | 3 => (261120, 34181220, 12140040, 5306410940)
  | _ => (261120, 34181220, 12140040, 5306410940)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_227_72_33.symm
  | 1, _ => groupStats_227_72_33.symm
  | 2, _ => groupStats_227_72_33.symm
  | 3, _ => groupStats_227_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 12 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 313598⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473109⟩
  | 3 => ⟨239, 75, 34, 3200000, 472399⟩
  | 4 => ⟨239, 75, 34, 3200000, 473106⟩
  | 5 => ⟨239, 75, 34, 3200000, 473425⟩
  | _ => ⟨323, 109, 54, 4200000, 313598⟩
private def bonds : List AQInterval := [⟨0, 315, 9, 1703920, 1878176, 79173537741, 77235736674, 0⟩, ⟨1, 238, 6, 1878177, 2047685, 34817983515, 34330719213, 0⟩, ⟨2, 212, 5, 2047686, 2255199, 43439136375, 43090887975, 0⟩, ⟨3, 248, 6, 2255200, 2511618, 0, 0, 0⟩, ⟨4, 211, 4, 2511619, 2866420, 58623317920, 58345259120, 0⟩, ⟨5, 163, 1, 2866421, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (752328, 135839187, 51624756, 28882101555)
  | 1 => (259760, 33872500, 12075185, 5236331500)
  | 2 => (259760, 33872500, 12075185, 5236331500)
  | 3 => (259760, 33872500, 12075185, 5236331500)
  | 4 => (259760, 33872500, 12075185, 5236331500)
  | 5 => (259760, 33872500, 12075185, 5236331500)
  | _ => (752328, 135839187, 51624756, 28882101555)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_310_106_53.symm
  | 1, _ => groupStats_226_72_33.symm
  | 2, _ => groupStats_226_72_33.symm
  | 3, _ => groupStats_226_72_33.symm
  | 4, _ => groupStats_226_72_33.symm
  | 5, _ => groupStats_226_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 13 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139668⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473064⟩
  | 3 => ⟨239, 75, 34, 3200000, 473155⟩
  | 4 => ⟨239, 75, 34, 3200000, 473044⟩
  | 5 => ⟨239, 75, 34, 3200000, 473023⟩
  | _ => ⟨323, 109, 54, 4200000, 139668⟩
private def bonds : List AQInterval := [⟨0, 307, 8, 1834991, 1992854, 145714836414, 144048118857, 0⟩, ⟨1, 241, 6, 1992855, 2186689, 0, 0, 0⟩, ⟨2, 217, 5, 2186690, 2431780, 17327136375, 16982127495, 0⟩, ⟨3, 208, 4, 2431781, 2711780, 83327312040, 83043854040, 0⟩, ⟨4, 217, 4, 2711781, 3137878, 42751306160, 42470547760, 0⟩, ⟨5, 192, 2, 3137879, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (749412, 134935227, 51419169, 28601873955)
  | 1 => (258400, 33565140, 12010330, 5166868140)
  | 2 => (258400, 33565140, 12010330, 5166868140)
  | 3 => (258400, 33565140, 12010330, 5166868140)
  | 4 => (258400, 33565140, 12010330, 5166868140)
  | 5 => (258400, 33565140, 12010330, 5166868140)
  | _ => (749412, 134935227, 51419169, 28601873955)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_309_106_53.symm
  | 1, _ => groupStats_225_72_33.symm
  | 2, _ => groupStats_225_72_33.symm
  | 3, _ => groupStats_225_72_33.symm
  | 4, _ => groupStats_225_72_33.symm
  | 5, _ => groupStats_225_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 14 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 27941⟩
  | 1 => ⟨239, 75, 34, 3200000, 473075⟩
  | 2 => ⟨239, 75, 34, 3200000, 315138⟩
  | 3 => ⟨239, 75, 34, 3200000, 473065⟩
  | 4 => ⟨239, 75, 34, 3200000, 473194⟩
  | _ => ⟨239, 75, 34, 3200000, 27941⟩
private def bonds : List AQInterval := [⟨0, 239, 6, 1966062, 2196491, 35521974866, 35031189571, 0⟩, ⟨1, 217, 5, 2196492, 2427457, 17327136375, 16982127495, 0⟩, ⟨2, 250, 6, 2427458, 2690112, 0, 0, 0⟩, ⟨3, 216, 4, 2690113, 3094066, 39807312040, 39529253240, 0⟩, ⟨4, 170, 1, 3094067, 3309790, 322735830215, 322628386135, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257040, 33259140, 11945475, 5098018140)
  | 1 => (257040, 33259140, 11945475, 5098018140)
  | 2 => (257040, 33259140, 11945475, 5098018140)
  | 3 => (257040, 33259140, 11945475, 5098018140)
  | 4 => (257040, 33259140, 11945475, 5098018140)
  | _ => (257040, 33259140, 11945475, 5098018140)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_224_72_33.symm
  | 1, _ => groupStats_224_72_33.symm
  | 2, _ => groupStats_224_72_33.symm
  | 3, _ => groupStats_224_72_33.symm
  | 4, _ => groupStats_224_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 15 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 140255⟩
  | 2 => ⟨239, 75, 34, 3200000, 473128⟩
  | 3 => ⟨239, 75, 34, 3200000, 473039⟩
  | 4 => ⟨239, 75, 34, 3200000, 473274⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 6, 2097133, 2299202, 7022766244, 6466638503, 0⟩, ⟨1, 244, 6, 2299203, 2536452, 0, 0, 0⟩, ⟨2, 211, 4, 2536453, 2840388, 58623317920, 58345259120, 0⟩, ⟨3, 220, 4, 2840389, 3271779, 51583288520, 51294431320, 0⟩, ⟨4, 169, 1, 3271780, 3309790, 306031833155, 305927628595, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255680, 32954500, 11880620, 5029778780)
  | 1 => (255680, 32954500, 11880620, 5029778780)
  | 2 => (255680, 32954500, 11880620, 5029778780)
  | 3 => (255680, 32954500, 11880620, 5029778780)
  | 4 => (255680, 32954500, 11880620, 5029778780)
  | _ => (255680, 32954500, 11880620, 5029778780)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_223_72_33.symm
  | 1, _ => groupStats_223_72_33.symm
  | 2, _ => groupStats_223_72_33.symm
  | 3, _ => groupStats_223_72_33.symm
  | 4, _ => groupStats_223_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 16 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41729⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473070⟩
  | 3 => ⟨239, 75, 34, 3200000, 473121⟩
  | _ => ⟨323, 109, 54, 4200000, 41729⟩
private def bonds : List AQInterval := [⟨0, 300, 7, 2228204, 2485312, 99162782741, 97796757351, 0⟩, ⟨1, 244, 5, 2485313, 2740682, 47374975449, 46962351117, 0⟩, ⟨2, 217, 4, 2740683, 3132477, 42751306160, 42470547760, 0⟩, ⟨3, 207, 3, 3132478, 3309790, 108751481825, 108532274305, 0⟩]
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
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (740664, 132240843, 50802408, 27771997851)
  | 1 => (254320, 32651220, 11815765, 4962147340)
  | 2 => (254320, 32651220, 11815765, 4962147340)
  | 3 => (254320, 32651220, 11815765, 4962147340)
  | _ => (740664, 132240843, 50802408, 27771997851)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_306_106_53.symm
  | 1, _ => groupStats_222_72_33.symm
  | 2, _ => groupStats_222_72_33.symm
  | 3, _ => groupStats_222_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 17 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 470206⟩
  | 1 => ⟨239, 75, 34, 3200000, 473110⟩
  | 2 => ⟨239, 75, 34, 3200000, 473007⟩
  | _ => ⟨323, 109, 54, 4200000, 470206⟩
private def bonds : List AQInterval := [⟨0, 321, 7, 2359275, 2650711, 102547682016, 101061948819, 0⟩, ⟨1, 214, 4, 2650712, 2983282, 67455300280, 67169142680, 0⟩, ⟨2, 224, 4, 2983283, 3309790, 29823288520, 29537130920, 0⟩]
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
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (737748, 131348547, 50596821, 27498955275)
  | 1 => (252960, 32349300, 11750910, 4895121100)
  | 2 => (252960, 32349300, 11750910, 4895121100)
  | _ => (737748, 131348547, 50596821, 27498955275)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_305_106_53.symm
  | 1, _ => groupStats_221_72_33.symm
  | 2, _ => groupStats_221_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 470130⟩
  | 1 => ⟨239, 75, 34, 3200000, 473072⟩
  | 2 => ⟨239, 75, 34, 3200000, 473992⟩
  | _ => ⟨323, 109, 54, 4200000, 470130⟩
private def bonds : List AQInterval := [⟨0, 328, 7, 2490346, 2787381, 147810933655, 146262022672, 0⟩, ⟨1, 218, 4, 2787382, 3168568, 45695300280, 45411842280, 0⟩, ⟨2, 186, 3, 3168569, 3309790, 39535574435, 39361720195, 0⟩]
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
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734832, 130459167, 50391234, 27227694375)
  | 1 => (251600, 32048740, 11686055, 4828697340)
  | 2 => (251600, 32048740, 11686055, 4828697340)
  | _ => (734832, 130459167, 50391234, 27227694375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_304_106_53.symm
  | 1, _ => groupStats_220_72_33.symm
  | 2, _ => groupStats_220_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 140257⟩
  | 1 => ⟨239, 75, 34, 3200000, 472995⟩
  | _ => ⟨239, 75, 34, 3200000, 140257⟩
private def bonds : List AQInterval := [⟨0, 240, 5, 2621417, 2925530, 0, 0, 0⟩, ⟨1, 223, 4, 2925531, 3309790, 26879294400, 26595836400, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250240, 31749540, 11621200, 4762873340)
  | 1 => (250240, 31749540, 11621200, 4762873340)
  | _ => (250240, 31749540, 11621200, 4762873340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_219_72_33.symm
  | 1, _ => groupStats_219_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93598⟩
  | 1 => ⟨239, 75, 34, 3200000, 472990⟩
  | _ => ⟨239, 75, 34, 3200000, 93598⟩
private def bonds : List AQInterval := [⟨0, 245, 5, 2752488, 3143530, 0, 0, 0⟩, ⟨1, 228, 4, 3143531, 3309790, 8063288520, 7779830520, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248880, 31451700, 11556345, 4697646380)
  | 1 => (248880, 31451700, 11556345, 4697646380)
  | _ => (248880, 31451700, 11556345, 4697646380)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_218_72_33.symm
  | 1, _ => groupStats_218_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 12606⟩
  | _ => ⟨239, 75, 34, 3200000, 12606⟩
private def bonds : List AQInterval := [⟨0, 224, 4, 2883559, 3309790, 29823288520, 29537130920, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (247520, 31155220, 11491490, 4633013740)
  | _ => (247520, 31155220, 11491490, 4633013740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_217_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93658⟩
  | _ => ⟨239, 75, 34, 3200000, 93658⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 3014630, 3309790, 41567265000, 41270312970, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (246160, 30860100, 11426635, 4568972700)
  | _ => (246160, 30860100, 11426635, 4568972700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_216_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 210338⟩
  | _ => ⟨239, 75, 34, 3200000, 210338⟩
private def bonds : List AQInterval := [⟨0, 231, 4, 3145701, 3309790, 16882470880, 16590915668, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (244800, 30566340, 11361780, 4505520540)
  | _ => (244800, 30566340, 11361780, 4505520540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_215_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 210337⟩
  | _ => ⟨239, 75, 34, 3200000, 210337⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 3276772, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243440, 30273940, 11296925, 4442654540)
  | _ => (243440, 30273940, 11296925, 4442654540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_214_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 3 - 1 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 3 876 1480 ≤ 3309790) : HasBook d 3 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact p2.offer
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

end R3H1

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R4H1

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 472545⟩
  | 2 => ⟨239, 75, 34, 3200000, 472516⟩
  | 3 => ⟨239, 75, 34, 3200000, 472742⟩
  | 4 => ⟨239, 75, 34, 3200000, 472676⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 10, 391729, 653534, 119970387595, 118362578486, 0⟩, ⟨1, 198, 8, 653535, 794106, 17380836150, 16757831196, 0⟩, ⟨2, 205, 8, 794107, 941689, 0, 0, 0⟩, ⟨3, 206, 8, 941690, 1106814, 0, 0, 0⟩, ⟨4, 215, 8, 1106815, 1310637, 0, 0, 0⟩, ⟨5, 190, 2, 1310638, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_42, tailRank_89_42)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | 5 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_89_42, tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_89_42.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | 5, _ => rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (523224, 88983512, 30199846, 18025394288)
  | 1 => (267189, 36123113, 12279423, 5817447311)
  | 2 => (267189, 36123113, 12279423, 5817447311)
  | 3 => (267189, 36123113, 12279423, 5817447311)
  | 4 => (267189, 36123113, 12279423, 5817447311)
  | 5 => (267189, 36123113, 12279423, 5817447311)
  | _ => (523224, 88983512, 30199846, 18025394288)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_297_89_42.symm
  | 1, _ => groupStats_236_71_33.symm
  | 2, _ => groupStats_236_71_33.symm
  | 3, _ => groupStats_236_71_33.symm
  | 4, _ => groupStats_236_71_33.symm
  | 5, _ => groupStats_236_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 3 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315086⟩
  | 2 => ⟨239, 75, 34, 3200000, 472521⟩
  | 3 => ⟨239, 75, 34, 3200000, 472699⟩
  | 4 => ⟨239, 75, 34, 3200000, 472749⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 8, 522800, 769916, 18254916595, 17307235749, 0⟩, ⟨1, 205, 8, 769917, 931341, 0, 0, 0⟩, ⟨2, 211, 8, 931342, 1074454, 0, 0, 0⟩, ⟨3, 213, 8, 1074455, 1260090, 0, 0, 0⟩, ⟨4, 213, 7, 1260091, 1464725, 0, 0, 0⟩, ⟨5, 192, 2, 1464726, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | 5 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | 5, _ => rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265863, 35810177, 12217016, 5743594415)
  | 1 => (265863, 35810177, 12217016, 5743594415)
  | 2 => (265863, 35810177, 12217016, 5743594415)
  | 3 => (265863, 35810177, 12217016, 5743594415)
  | 4 => (265863, 35810177, 12217016, 5743594415)
  | 5 => (265863, 35810177, 12217016, 5743594415)
  | _ => (265863, 35810177, 12217016, 5743594415)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_235_71_33.symm
  | 1, _ => groupStats_235_71_33.symm
  | 2, _ => groupStats_235_71_33.symm
  | 3, _ => groupStats_235_71_33.symm
  | 4, _ => groupStats_235_71_33.symm
  | 5, _ => groupStats_235_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 4 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41746⟩
  | 1 => ⟨239, 75, 34, 3200000, 62498⟩
  | 2 => ⟨239, 75, 34, 3200000, 27962⟩
  | 3 => ⟨239, 75, 34, 3200000, 12610⟩
  | 4 => ⟨239, 75, 34, 3200000, 472729⟩
  | 5 => ⟨239, 75, 34, 3200000, 472889⟩
  | _ => ⟨239, 75, 34, 3200000, 41746⟩
private def bonds : List AQInterval := [⟨0, 205, 8, 653871, 895662, 0, 0, 0⟩, ⟨1, 209, 8, 895663, 1027161, 0, 0, 0⟩, ⟨2, 210, 8, 1027162, 1181279, 0, 0, 0⟩, ⟨3, 208, 8, 1181280, 1349509, 0, 0, 0⟩, ⟨4, 217, 7, 1349510, 1563063, 0, 0, 0⟩, ⟨5, 169, 1, 1563064, 3309790, 411964618455, 411841435707, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | 5 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | 5, _ => rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264537, 35498567, 12154609, 5670366065)
  | 1 => (264537, 35498567, 12154609, 5670366065)
  | 2 => (264537, 35498567, 12154609, 5670366065)
  | 3 => (264537, 35498567, 12154609, 5670366065)
  | 4 => (264537, 35498567, 12154609, 5670366065)
  | 5 => (264537, 35498567, 12154609, 5670366065)
  | _ => (264537, 35498567, 12154609, 5670366065)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_234_71_33.symm
  | 1, _ => groupStats_234_71_33.symm
  | 2, _ => groupStats_234_71_33.symm
  | 3, _ => groupStats_234_71_33.symm
  | 4, _ => groupStats_234_71_33.symm
  | 5, _ => groupStats_234_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 5 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2346⟩
  | 2 => ⟨239, 75, 34, 3200000, 472981⟩
  | 3 => ⟨239, 75, 34, 3200000, 473746⟩
  | 4 => ⟨239, 75, 34, 3200000, 2251⟩
  | _ => ⟨300, 93, 43, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 264, 9, 784942, 1098039, 74255727772, 72205981629, 0⟩, ⟨1, 214, 7, 1098040, 1325106, 0, 0, 0⟩, ⟨2, 195, 5, 1325107, 1610079, 93647114325, 93283883145, 0⟩, ⟨3, 166, 3, 1610080, 2249415, 185769143565, 185564891829, 0⟩, ⟨4, 173, 2, 2249416, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_42, tailRank_89_42)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_89_42, tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_89_42.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (517032, 87150680, 29834002, 17482871888)
  | 1 => (263211, 35188283, 12092202, 5597759609)
  | 2 => (263211, 35188283, 12092202, 5597759609)
  | 3 => (263211, 35188283, 12092202, 5597759609)
  | 4 => (263211, 35188283, 12092202, 5597759609)
  | _ => (517032, 87150680, 29834002, 17482871888)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_294_89_42.symm
  | 1, _ => groupStats_233_71_33.symm
  | 2, _ => groupStats_233_71_33.symm
  | 3, _ => groupStats_233_71_33.symm
  | 4, _ => groupStats_233_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 6 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 472965⟩
  | 3 => ⟨239, 75, 34, 3200000, 473708⟩
  | 4 => ⟨239, 75, 34, 3200000, 473315⟩
  | _ => ⟨239, 75, 34, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 213, 7, 916013, 1208961, 22001785839, 21437634150, 0⟩, ⟨1, 221, 7, 1208962, 1418785, 0, 0, 0⟩, ⟨2, 198, 5, 1418786, 1703162, 99464692275, 99091985499, 0⟩, ⟨3, 178, 4, 1703163, 2174234, 88079394360, 87828027855, 0⟩, ⟨4, 174, 2, 2174235, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261885, 34879325, 12029795, 5525772395)
  | 1 => (261885, 34879325, 12029795, 5525772395)
  | 2 => (261885, 34879325, 12029795, 5525772395)
  | 3 => (261885, 34879325, 12029795, 5525772395)
  | 4 => (261885, 34879325, 12029795, 5525772395)
  | _ => (261885, 34879325, 12029795, 5525772395)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_232_71_33.symm
  | 1, _ => groupStats_232_71_33.symm
  | 2, _ => groupStats_232_71_33.symm
  | 3, _ => groupStats_232_71_33.symm
  | 4, _ => groupStats_232_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 7 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 27939⟩
  | 1 => ⟨239, 75, 34, 3200000, 93605⟩
  | 2 => ⟨239, 75, 34, 3200000, 473700⟩
  | 3 => ⟨239, 75, 34, 3200000, 473689⟩
  | 4 => ⟨239, 75, 34, 3200000, 474246⟩
  | _ => ⟨239, 75, 34, 3200000, 27939⟩
private def bonds : List AQInterval := [⟨0, 215, 7, 1047084, 1297430, 2388316275, 1560780891, 0⟩, ⟨1, 218, 7, 1297431, 1497842, 0, 0, 0⟩, ⟨2, 182, 5, 1497843, 1771120, 33282446625, 32979227553, 0⟩, ⟨3, 180, 4, 1771121, 2216456, 92879382600, 92622751875, 0⟩, ⟨4, 139, 1, 2216457, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260559, 34571693, 11967388, 5454401771)
  | 1 => (260559, 34571693, 11967388, 5454401771)
  | 2 => (260559, 34571693, 11967388, 5454401771)
  | 3 => (260559, 34571693, 11967388, 5454401771)
  | 4 => (260559, 34571693, 11967388, 5454401771)
  | _ => (260559, 34571693, 11967388, 5454401771)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_231_71_33.symm
  | 1, _ => groupStats_231_71_33.symm
  | 2, _ => groupStats_231_71_33.symm
  | 3, _ => groupStats_231_71_33.symm
  | 4, _ => groupStats_231_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 8 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2843⟩
  | 1 => ⟨239, 75, 34, 3200000, 140294⟩
  | 2 => ⟨239, 75, 34, 3200000, 315220⟩
  | 3 => ⟨239, 75, 34, 3200000, 473745⟩
  | 4 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨323, 109, 54, 4200000, 2843⟩
private def bonds : List AQInterval := [⟨0, 293, 9, 1178155, 1350655, 143370402051, 141372663909, 0⟩, ⟨1, 209, 6, 1350656, 1518345, 24405279864, 23957557953, 0⟩, ⟨2, 208, 5, 1518346, 1744263, 83733455535, 83348114631, 0⟩, ⟨3, 178, 4, 1744264, 2124558, 88079394360, 87828027855, 0⟩, ⟨4, 185, 2, 2124559, 3309790, 252382129459, 252114464277, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (751275, 136988676, 51099102, 29471159754)
  | 1 => (259233, 34265387, 11904981, 5383645085)
  | 2 => (259233, 34265387, 11904981, 5383645085)
  | 3 => (259233, 34265387, 11904981, 5383645085)
  | 4 => (259233, 34265387, 11904981, 5383645085)
  | _ => (751275, 136988676, 51099102, 29471159754)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_314_105_53.symm
  | 1, _ => groupStats_230_71_33.symm
  | 2, _ => groupStats_230_71_33.symm
  | 3, _ => groupStats_230_71_33.symm
  | 4, _ => groupStats_230_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 9 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 472980⟩
  | 3 => ⟨239, 75, 34, 3200000, 473718⟩
  | 4 => ⟨239, 75, 34, 3200000, 473908⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 310, 9, 1309226, 1496437, 53712788535, 51638759300, 0⟩, ⟨1, 227, 6, 1496438, 1647085, 13358774866, 12870739193, 0⟩, ⟨2, 204, 5, 1647086, 1892847, 40789521675, 40435766091, 0⟩, ⟨3, 182, 4, 1892848, 2338352, 66863394360, 66614659965, 0⟩, ⟨4, 135, 0, 2338353, 3309790, 367036800000, 366991264497, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (748413, 136090008, 50899239, 29188978002)
  | 1 => (257907, 33960407, 11842574, 5313499685)
  | 2 => (257907, 33960407, 11842574, 5313499685)
  | 3 => (257907, 33960407, 11842574, 5313499685)
  | 4 => (257907, 33960407, 11842574, 5313499685)
  | _ => (748413, 136090008, 50899239, 29188978002)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_313_105_53.symm
  | 1, _ => groupStats_229_71_33.symm
  | 2, _ => groupStats_229_71_33.symm
  | 3, _ => groupStats_229_71_33.symm
  | 4, _ => groupStats_229_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 10 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210260⟩
  | 2 => ⟨239, 75, 34, 3200000, 472974⟩
  | 3 => ⟨239, 75, 34, 3200000, 473677⟩
  | 4 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 6, 1440297, 1455206, 9809992189, 9329274020, 0⟩, ⟨0, 226, 6, 1455207, 1609198, 11333183515, 10848832796, 0⟩, ⟨1, 219, 6, 1609199, 1748728, 690044646, 231283356, 0⟩, ⟨2, 207, 5, 1748729, 1981449, 46607099625, 46243868445, 0⟩, ⟨3, 185, 4, 1981450, 2439389, 43247400240, 43003930065, 0⟩, ⟨4, 189, 2, 2439390, 3309790, 268809232500, 268629985809, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256581, 33656753, 11780167, 5243962919)
  | 1 => (256581, 33656753, 11780167, 5243962919)
  | 2 => (256581, 33656753, 11780167, 5243962919)
  | 3 => (256581, 33656753, 11780167, 5243962919)
  | 4 => (256581, 33656753, 11780167, 5243962919)
  | _ => (256581, 33656753, 11780167, 5243962919)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_228_71_33.symm
  | 1, _ => groupStats_228_71_33.symm
  | 2, _ => groupStats_228_71_33.symm
  | 3, _ => groupStats_228_71_33.symm
  | 4, _ => groupStats_228_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 41766⟩
  | 2 => ⟨239, 75, 34, 3200000, 315421⟩
  | 3 => ⟨239, 75, 34, 3200000, 473688⟩
  | 4 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 6, 1571368, 1700777, 2350213950, 1640860305, 0⟩, ⟨1, 227, 6, 1700778, 1821147, 0, 0, 0⟩, ⟨2, 209, 5, 1821148, 2083369, 15330321675, 14979724623, 0⟩, ⟨3, 187, 4, 2083370, 2560739, 48047388480, 47798654085, 0⟩, ⟨4, 189, 2, 2560740, 3309790, 249436438380, 249261929487, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255255, 33354425, 11717760, 5175032135)
  | 1 => (255255, 33354425, 11717760, 5175032135)
  | 2 => (255255, 33354425, 11717760, 5175032135)
  | 3 => (255255, 33354425, 11717760, 5175032135)
  | 4 => (255255, 33354425, 11717760, 5175032135)
  | _ => (255255, 33354425, 11717760, 5175032135)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_227_71_33.symm
  | 1, _ => groupStats_227_71_33.symm
  | 2, _ => groupStats_227_71_33.symm
  | 3, _ => groupStats_227_71_33.symm
  | 4, _ => groupStats_227_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 18740⟩
  | 2 => ⟨239, 75, 34, 3200000, 472905⟩
  | 3 => ⟨239, 75, 34, 3200000, 472890⟩
  | 4 => ⟨239, 75, 34, 3200000, 473264⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 8, 1702439, 1811265, 46061097555, 44269272594, 0⟩, ⟨1, 218, 5, 1811266, 1973955, 32802255535, 32423233283, 0⟩, ⟨2, 215, 5, 1973956, 2316943, 0, 0, 0⟩, ⟨3, 212, 4, 2316944, 2867650, 77231265000, 76929888405, 0⟩, ⟨4, 167, 1, 2867651, 3309790, 306249433155, 306145201599, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (253929, 33053423, 11655353, 5106704681)
  | 2 => (253929, 33053423, 11655353, 5106704681)
  | 3 => (253929, 33053423, 11655353, 5106704681)
  | 4 => (253929, 33053423, 11655353, 5106704681)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_310_105_53.symm
  | 1, _ => groupStats_226_71_33.symm
  | 2, _ => groupStats_226_71_33.symm
  | 3, _ => groupStats_226_71_33.symm
  | 4, _ => groupStats_226_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 13 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472430⟩
  | 3 => ⟨239, 75, 34, 3200000, 473072⟩
  | 4 => ⟨239, 75, 34, 3200000, 472558⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 308, 7, 1833510, 2054025, 194082312638, 192520684157, 0⟩, ⟨1, 233, 5, 2054026, 2268171, 27010182646, 26602942031, 0⟩, ⟨2, 235, 5, 2268172, 2518667, 0, 0, 0⟩, ⟨3, 212, 4, 2518668, 2847758, 15599312040, 15324256545, 0⟩, ⟨4, 248, 5, 2847759, 3274268, 0, 0, 0⟩, ⟨1, 202, 2, 3274269, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (736965, 132523956, 50099787, 28078138494)
  | 1 => (252603, 32753747, 11592946, 5038977905)
  | 2 => (252603, 32753747, 11592946, 5038977905)
  | 3 => (252603, 32753747, 11592946, 5038977905)
  | 4 => (252603, 32753747, 11592946, 5038977905)
  | _ => (736965, 132523956, 50099787, 28078138494)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_309_105_53.symm
  | 1, _ => groupStats_225_71_33.symm
  | 2, _ => groupStats_225_71_33.symm
  | 3, _ => groupStats_225_71_33.symm
  | 4, _ => groupStats_225_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 14 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139606⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 140165⟩
  | 3 => ⟨239, 75, 34, 3200000, 474001⟩
  | 4 => ⟨239, 75, 34, 3200000, 473079⟩
  | _ => ⟨323, 109, 54, 4200000, 139606⟩
private def bonds : List AQInterval := [⟨0, 307, 7, 1964581, 2238250, 186190533655, 184637994886, 0⟩, ⟨1, 234, 5, 2238251, 2453234, 0, 0, 0⟩, ⟨2, 243, 5, 2453235, 2762876, 0, 0, 0⟩, ⟨3, 179, 3, 2762877, 3130424, 44073178845, 43900512429, 0⟩, ⟨4, 208, 3, 3130425, 3309790, 75925877415, 75708991551, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734103, 131639598, 49899924, 27804871872)
  | 1 => (251277, 32455397, 11530539, 4971849155)
  | 2 => (251277, 32455397, 11530539, 4971849155)
  | 3 => (251277, 32455397, 11530539, 4971849155)
  | 4 => (251277, 32455397, 11530539, 4971849155)
  | _ => (734103, 131639598, 49899924, 27804871872)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_308_105_53.symm
  | 1, _ => groupStats_224_71_33.symm
  | 2, _ => groupStats_224_71_33.symm
  | 3, _ => groupStats_224_71_33.symm
  | 4, _ => groupStats_224_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 15 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210137⟩
  | 2 => ⟨239, 75, 34, 3200000, 315117⟩
  | 3 => ⟨239, 75, 34, 3200000, 210211⟩
  | 4 => ⟨239, 75, 34, 3200000, 473057⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 5, 2095652, 2292357, 27790975449, 27380780757, 0⟩, ⟨1, 236, 5, 2292358, 2527491, 0, 0, 0⟩, ⟨2, 240, 5, 2527492, 2834176, 0, 0, 0⟩, ⟨3, 247, 5, 2834177, 3216290, 0, 0, 0⟩, ⟨4, 210, 3, 3216291, 3309790, 81647468595, 81426371355, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249951, 32158373, 11468132, 4905315779)
  | 1 => (249951, 32158373, 11468132, 4905315779)
  | 2 => (249951, 32158373, 11468132, 4905315779)
  | 3 => (249951, 32158373, 11468132, 4905315779)
  | 4 => (249951, 32158373, 11468132, 4905315779)
  | _ => (249951, 32158373, 11468132, 4905315779)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_223_71_33.symm
  | 1, _ => groupStats_223_71_33.symm
  | 2, _ => groupStats_223_71_33.symm
  | 3, _ => groupStats_223_71_33.symm
  | 4, _ => groupStats_223_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 16 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 41751⟩
  | 2 => ⟨239, 75, 34, 3200000, 93602⟩
  | 3 => ⟨239, 75, 34, 3200000, 140331⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 5, 2226723, 2387608, 5864561126, 5451400447, 0⟩, ⟨1, 241, 5, 2387609, 2662062, 0, 0, 0⟩, ⟨2, 242, 5, 2662063, 2949763, 0, 0, 0⟩, ⟨3, 243, 5, 2949764, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248625, 31862675, 11405725, 4839375125)
  | 1 => (248625, 31862675, 11405725, 4839375125)
  | 2 => (248625, 31862675, 11405725, 4839375125)
  | 3 => (248625, 31862675, 11405725, 4839375125)
  | _ => (248625, 31862675, 11405725, 4839375125)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_222_71_33.symm
  | 1, _ => groupStats_222_71_33.symm
  | 2, _ => groupStats_222_71_33.symm
  | 3, _ => groupStats_222_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 17 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139632⟩
  | 1 => ⟨239, 75, 34, 3200000, 473046⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 139632⟩
private def bonds : List AQInterval := [⟨0, 307, 6, 2357794, 2668518, 153830222286, 152554128909, 0⟩, ⟨1, 216, 4, 2668519, 2954837, 25199288520, 24913704585, 0⟩, ⟨2, 243, 4, 2954838, 3309790, 28975177480, 28645042205, 0⟩]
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
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725517, 129003696, 49300335, 26995644234)
  | 1 => (247299, 31568303, 11343318, 4774024541)
  | 2 => (247299, 31568303, 11343318, 4774024541)
  | _ => (725517, 129003696, 49300335, 26995644234)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_305_105_53.symm
  | 1, _ => groupStats_221_71_33.symm
  | 2, _ => groupStats_221_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 313591⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473096⟩
  | _ => ⟨323, 109, 54, 4200000, 313591⟩
private def bonds : List AQInterval := [⟨0, 313, 6, 2488865, 2847266, 189227713069, 187904914627, 0⟩, ⟨1, 238, 4, 2847267, 3155008, 46952783229, 46622699961, 0⟩, ⟨2, 208, 3, 3155009, 3309790, 75925877415, 75708991551, 0⟩]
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
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722655, 128130786, 49100472, 26729406684)
  | 1 => (245973, 31275257, 11280911, 4709261375)
  | 2 => (245973, 31275257, 11280911, 4709261375)
  | _ => (722655, 128130786, 49100472, 26729406684)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_304_105_53.symm
  | 1, _ => groupStats_220_71_33.symm
  | 2, _ => groupStats_220_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 470107⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 470107⟩
private def bonds : List AQInterval := [⟨0, 319, 6, 2619936, 2975275, 105084913069, 103770068125, 0⟩, ⟨1, 243, 4, 2975276, 3309790, 28066377480, 27736354953, 0⟩]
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
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719793, 127260738, 48900609, 26464912092)
  | 1 => (244647, 30983537, 11218504, 4645082975)
  | _ => (719793, 127260738, 48900609, 26464912092)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_303_105_53.symm
  | 1, _ => groupStats_219_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41775⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 41775⟩
private def bonds : List AQInterval := [⟨0, 229, 4, 2751007, 3021680, 25442435621, 25135820611, 0⟩, ⟨1, 239, 4, 3021681, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243321, 30693143, 11156097, 4581486689)
  | 1 => (243321, 30693143, 11156097, 4581486689)
  | _ => (243321, 30693143, 11156097, 4581486689)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_218_71_33.symm
  | 1, _ => groupStats_218_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 240, 4, 2882078, 3183102, 20267994780, 19945807842, 0⟩, ⟨0, 245, 4, 3183103, 3309790, 1759188996, 1437002058, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241995, 30404075, 11093690, 4518469865)
  | _ => (241995, 30404075, 11093690, 4518469865)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_217_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3013149, 3309790, 15844636626, 15369962853, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240669, 30116333, 11031283, 4456029851)
  | _ => (240669, 30116333, 11031283, 4456029851)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_216_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 4, 3144220, 3309790, 2824783229, 2500174591, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239343, 29829917, 10968876, 4394163995)
  | _ => (239343, 29829917, 10968876, 4394163995)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_215_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨239, 75, 34, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 3275291, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238017, 29544827, 10906469, 4332869645)
  | _ => (238017, 29544827, 10906469, 4332869645)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_214_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 4 - 1 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 4 876 1480 ≤ 3309790) : HasBook d 4 1 := by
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

end R4H1

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R4H2

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 18718⟩
  | 1 => ⟨239, 75, 34, 3200000, 472454⟩
  | 2 => ⟨239, 75, 34, 3200000, 472549⟩
  | 3 => ⟨239, 75, 34, 3200000, 472503⟩
  | 4 => ⟨239, 75, 34, 3200000, 472810⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 18718⟩
private def bonds : List AQInterval := [⟨0, 193, 8, 260658, 536010, 77757618600, 76802555700, 0⟩, ⟨1, 195, 8, 536011, 677822, 35950378059, 35302007187, 0⟩, ⟨2, 199, 8, 677823, 831704, 0, 0, 0⟩, ⟨3, 207, 8, 831705, 994054, 0, 0, 0⟩, ⟨4, 190, 5, 994055, 1333991, 140207077575, 139823480295, 0⟩, ⟨5, 216, 2, 1333992, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (267300, 36271840, 12258620, 5865220900)
  | 1 => (267300, 36271840, 12258620, 5865220900)
  | 2 => (267300, 36271840, 12258620, 5865220900)
  | 3 => (267300, 36271840, 12258620, 5865220900)
  | 4 => (267300, 36271840, 12258620, 5865220900)
  | 5 => (267300, 36271840, 12258620, 5865220900)
  | _ => (267300, 36271840, 12258620, 5865220900)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_237_71_32.symm
  | 1, _ => groupStats_237_71_32.symm
  | 2, _ => groupStats_237_71_32.symm
  | 3, _ => groupStats_237_71_32.symm
  | 4, _ => groupStats_237_71_32.symm
  | 5, _ => groupStats_237_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 2 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472553⟩
  | 2 => ⟨239, 75, 34, 3200000, 472521⟩
  | 3 => ⟨239, 75, 34, 3200000, 472715⟩
  | 4 => ⟨239, 75, 34, 3200000, 472740⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 8, 391729, 658124, 21730962724, 20782850631, 0⟩, ⟨1, 198, 8, 658125, 796625, 0, 0, 0⟩, ⟨2, 205, 8, 796626, 949020, 0, 0, 0⟩, ⟨3, 207, 8, 949021, 1126400, 0, 0, 0⟩, ⟨4, 208, 7, 1126401, 1339042, 0, 0, 0⟩, ⟨5, 190, 2, 1339043, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265980, 35959000, 12196624, 5791077820)
  | 1 => (265980, 35959000, 12196624, 5791077820)
  | 2 => (265980, 35959000, 12196624, 5791077820)
  | 3 => (265980, 35959000, 12196624, 5791077820)
  | 4 => (265980, 35959000, 12196624, 5791077820)
  | 5 => (265980, 35959000, 12196624, 5791077820)
  | _ => (265980, 35959000, 12196624, 5791077820)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_236_71_32.symm
  | 1, _ => groupStats_236_71_32.symm
  | 2, _ => groupStats_236_71_32.symm
  | 3, _ => groupStats_236_71_32.symm
  | 4, _ => groupStats_236_71_32.symm
  | 5, _ => groupStats_236_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 3 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210170⟩
  | 2 => ⟨239, 75, 34, 3200000, 210281⟩
  | 3 => ⟨239, 75, 34, 3200000, 210475⟩
  | 4 => ⟨239, 75, 34, 3200000, 472736⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 8, 522800, 803075, 0, 0, 0⟩, ⟨1, 206, 8, 803076, 942099, 0, 0, 0⟩, ⟨2, 206, 8, 942100, 1094852, 0, 0, 0⟩, ⟨3, 202, 8, 1094853, 1277191, 0, 0, 0⟩, ⟨4, 214, 7, 1277192, 1491291, 0, 0, 0⟩, ⟨5, 192, 2, 1491292, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264660, 35647480, 12134628, 5717559100)
  | 1 => (264660, 35647480, 12134628, 5717559100)
  | 2 => (264660, 35647480, 12134628, 5717559100)
  | 3 => (264660, 35647480, 12134628, 5717559100)
  | 4 => (264660, 35647480, 12134628, 5717559100)
  | 5 => (264660, 35647480, 12134628, 5717559100)
  | _ => (264660, 35647480, 12134628, 5717559100)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_235_71_32.symm
  | 1, _ => groupStats_235_71_32.symm
  | 2, _ => groupStats_235_71_32.symm
  | 3, _ => groupStats_235_71_32.symm
  | 4, _ => groupStats_235_71_32.symm
  | 5, _ => groupStats_235_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 4 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472475⟩
  | 3 => ⟨239, 75, 34, 3200000, 472471⟩
  | 4 => ⟨239, 75, 34, 3200000, 472737⟩
  | 5 => ⟨239, 75, 34, 3200000, 472931⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 9, 653871, 894960, 16363609944, 14617508664, 0⟩, ⟨1, 210, 7, 894961, 1034711, 40046545614, 39464185917, 0⟩, ⟨2, 211, 7, 1034712, 1185808, 0, 0, 0⟩, ⟨3, 217, 7, 1185809, 1354703, 0, 0, 0⟩, ⟨4, 217, 7, 1354704, 1570192, 0, 0, 0⟩, ⟨5, 168, 1, 1570193, 3309790, 403727819925, 403606242645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_41, tailRank_84_41)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_84_41, tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_84_41.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439824, 70307006, 23982350, 13382421514)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | 2 => (263340, 35337280, 12072632, 5644662100)
  | 3 => (263340, 35337280, 12072632, 5644662100)
  | 4 => (263340, 35337280, 12072632, 5644662100)
  | 5 => (263340, 35337280, 12072632, 5644662100)
  | _ => (439824, 70307006, 23982350, 13382421514)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_279_84_41.symm
  | 1, _ => groupStats_234_71_32.symm
  | 2, _ => groupStats_234_71_32.symm
  | 3, _ => groupStats_234_71_32.symm
  | 4, _ => groupStats_234_71_32.symm
  | 5, _ => groupStats_234_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 5 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 473780⟩
  | 3 => ⟨239, 75, 34, 3200000, 473805⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 207, 7, 784942, 1096166, 27832004957, 27001312965, 0⟩, ⟨1, 218, 7, 1096167, 1335474, 0, 0, 0⟩, ⟨2, 168, 4, 1335475, 1650490, 116543406120, 116293177020, 0⟩, ⟨3, 156, 2, 1650491, 2888269, 231359706000, 231214284900, 0⟩, ⟨4, 173, 2, 2888270, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262020, 35028400, 12010636, 5572384180)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | 2 => (262020, 35028400, 12010636, 5572384180)
  | 3 => (262020, 35028400, 12010636, 5572384180)
  | 4 => (262020, 35028400, 12010636, 5572384180)
  | _ => (262020, 35028400, 12010636, 5572384180)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_233_71_32.symm
  | 1, _ => groupStats_233_71_32.symm
  | 2, _ => groupStats_233_71_32.symm
  | 3, _ => groupStats_233_71_32.symm
  | 4, _ => groupStats_233_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 6 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2308⟩
  | 2 => ⟨239, 75, 34, 3200000, 472930⟩
  | 3 => ⟨239, 75, 34, 3200000, 473785⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨239, 75, 34, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 213, 7, 916013, 1208961, 1419385839, 857787654, 0⟩, ⟨1, 216, 6, 1208962, 1422949, 56664366244, 56167535036, 0⟩, ⟨2, 199, 5, 1422950, 1727665, 87695084925, 87320920365, 0⟩, ⟨3, 167, 3, 1727666, 2317492, 155855552385, 155658513345, 0⟩, ⟨4, 174, 2, 2317493, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260700, 34720840, 11948640, 5500722700)
  | 1 => (260700, 34720840, 11948640, 5500722700)
  | 2 => (260700, 34720840, 11948640, 5500722700)
  | 3 => (260700, 34720840, 11948640, 5500722700)
  | 4 => (260700, 34720840, 11948640, 5500722700)
  | _ => (260700, 34720840, 11948640, 5500722700)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_232_71_32.symm
  | 1, _ => groupStats_232_71_32.symm
  | 2, _ => groupStats_232_71_32.symm
  | 3, _ => groupStats_232_71_32.symm
  | 4, _ => groupStats_232_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 7 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2346⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 472939⟩
  | 3 => ⟨239, 75, 34, 3200000, 473711⟩
  | 4 => ⟨239, 75, 34, 3200000, 474298⟩
  | _ => ⟨300, 93, 43, 3200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 270, 8, 1047084, 1297430, 108581031216, 106753752567, 0⟩, ⟨1, 220, 6, 1297431, 1502709, 23998783515, 23512861470, 0⟩, ⟨2, 201, 5, 1502710, 1795320, 56879106975, 56517519375, 0⟩, ⟨3, 180, 4, 1795321, 2270063, 53183406120, 52941037620, 0⟩, ⟨4, 138, 1, 2270064, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_41, tailRank_89_41)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_89_41, tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_89_41.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (511413, 85688260, 29461152, 17077396504)
  | 1 => (259380, 34414600, 11886644, 5429675020)
  | 2 => (259380, 34414600, 11886644, 5429675020)
  | 3 => (259380, 34414600, 11886644, 5429675020)
  | 4 => (259380, 34414600, 11886644, 5429675020)
  | _ => (511413, 85688260, 29461152, 17077396504)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_292_89_41.symm
  | 1, _ => groupStats_231_71_32.symm
  | 2, _ => groupStats_231_71_32.symm
  | 3, _ => groupStats_231_71_32.symm
  | 4, _ => groupStats_231_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 8 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 27911⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 472948⟩
  | 3 => ⟨239, 75, 34, 3200000, 473681⟩
  | 4 => ⟨239, 75, 34, 3200000, 474011⟩
  | _ => ⟨323, 109, 54, 4200000, 27911⟩
private def bonds : List AQInterval := [⟨0, 294, 9, 1178155, 1368568, 147238575099, 145229771376, 0⟩, ⟨1, 223, 6, 1368569, 1546541, 28065957651, 27569263011, 0⟩, ⟨2, 202, 5, 1546542, 1807506, 58703099625, 58338367785, 0⟩, ⟨3, 181, 4, 1807507, 2245026, 55487400240, 55242411540, 0⟩, ⟨4, 145, 1, 2245027, 3309790, 268847859615, 268758772815, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (751275, 136988676, 51099102, 29471159754)
  | 1 => (258060, 34109680, 11824648, 5359238500)
  | 2 => (258060, 34109680, 11824648, 5359238500)
  | 3 => (258060, 34109680, 11824648, 5359238500)
  | 4 => (258060, 34109680, 11824648, 5359238500)
  | _ => (751275, 136988676, 51099102, 29471159754)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_314_105_52.symm
  | 1, _ => groupStats_230_71_32.symm
  | 2, _ => groupStats_230_71_32.symm
  | 3, _ => groupStats_230_71_32.symm
  | 4, _ => groupStats_230_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 9 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 18753⟩
  | 2 => ⟨239, 75, 34, 3200000, 93764⟩
  | 3 => ⟨239, 75, 34, 3200000, 473662⟩
  | 4 => ⟨239, 75, 34, 3200000, 474101⟩
  | _ => ⟨239, 75, 34, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 223, 6, 1309226, 1505895, 27374757651, 26878148763, 0⟩, ⟨1, 210, 6, 1505896, 1685051, 0, 0, 0⟩, ⟨2, 185, 4, 1685052, 1964788, 95039353200, 94770782700, 0⟩, ⟨3, 185, 4, 1964789, 2466532, 64703376720, 64447907220, 0⟩, ⟨4, 144, 1, 2466533, 3309790, 252911862555, 252825919995, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256740, 33806080, 11762652, 5289410500)
  | 1 => (256740, 33806080, 11762652, 5289410500)
  | 2 => (256740, 33806080, 11762652, 5289410500)
  | 3 => (256740, 33806080, 11762652, 5289410500)
  | 4 => (256740, 33806080, 11762652, 5289410500)
  | _ => (256740, 33806080, 11762652, 5289410500)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_229_71_32.symm
  | 1, _ => groupStats_229_71_32.symm
  | 2, _ => groupStats_229_71_32.symm
  | 3, _ => groupStats_229_71_32.symm
  | 4, _ => groupStats_229_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 93597⟩
  | 2 => ⟨239, 75, 34, 3200000, 473747⟩
  | 3 => ⟨239, 75, 34, 3200000, 473743⟩
  | 4 => ⟨239, 75, 34, 3200000, 473464⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 6, 1440297, 1663416, 0, 0, 0⟩, ⟨1, 224, 6, 1663417, 1880413, 0, 0, 0⟩, ⟨2, 181, 4, 1880414, 2261907, 55487400240, 55242411540, 0⟩, ⟨3, 177, 3, 2261908, 2952427, 107951547975, 107758701255, 0⟩, ⟨4, 179, 2, 2952428, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255420, 33503800, 11700656, 5220188380)
  | 1 => (255420, 33503800, 11700656, 5220188380)
  | 2 => (255420, 33503800, 11700656, 5220188380)
  | 3 => (255420, 33503800, 11700656, 5220188380)
  | 4 => (255420, 33503800, 11700656, 5220188380)
  | _ => (255420, 33503800, 11700656, 5220188380)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_228_71_32.symm
  | 1, _ => groupStats_228_71_32.symm
  | 2, _ => groupStats_228_71_32.symm
  | 3, _ => groupStats_228_71_32.symm
  | 4, _ => groupStats_228_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210350⟩
  | 2 => ⟨239, 75, 34, 3200000, 473662⟩
  | 3 => ⟨239, 75, 34, 3200000, 473673⟩
  | 4 => ⟨239, 75, 34, 3200000, 473518⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 305, 8, 1571368, 1648935, 154244697555, 152442646668, 0⟩, ⟨0, 311, 8, 1648936, 1787280, 40122345350, 38350056362, 0⟩, ⟨1, 210, 5, 1787281, 2009882, 38831077575, 38460057255, 0⟩, ⟨2, 186, 4, 2009883, 2456458, 36671394360, 36426405660, 0⟩, ⟨3, 182, 3, 2456459, 3251275, 96623539155, 96428596275, 0⟩, ⟨4, 181, 2, 3251276, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (742689, 134301258, 50499513, 28629992196)
  | 1 => (254100, 33202840, 11638660, 5151569500)
  | 2 => (254100, 33202840, 11638660, 5151569500)
  | 3 => (254100, 33202840, 11638660, 5151569500)
  | 4 => (254100, 33202840, 11638660, 5151569500)
  | _ => (742689, 134301258, 50499513, 28629992196)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_311_105_52.symm
  | 1, _ => groupStats_227_71_32.symm
  | 2, _ => groupStats_227_71_32.symm
  | 3, _ => groupStats_227_71_32.symm
  | 4, _ => groupStats_227_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 62552⟩
  | 2 => ⟨239, 75, 34, 3200000, 473645⟩
  | 3 => ⟨239, 75, 34, 3200000, 473832⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 8, 1702439, 1863038, 59177626359, 57356296755, 0⟩, ⟨1, 211, 5, 1863039, 2125015, 6191106975, 5835807855, 0⟩, ⟨2, 189, 4, 2125016, 2607039, 43583376720, 43330527420, 0⟩, ⟨3, 166, 2, 2607040, 3309790, 167999706000, 167862145500, 0⟩]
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
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (252780, 32903200, 11576664, 5083551220)
  | 2 => (252780, 32903200, 11576664, 5083551220)
  | 3 => (252780, 32903200, 11576664, 5083551220)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_310_105_52.symm
  | 1, _ => groupStats_226_71_32.symm
  | 2, _ => groupStats_226_71_32.symm
  | 3, _ => groupStats_226_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 12650⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 315042⟩
  | 3 => ⟨239, 75, 34, 3200000, 473060⟩
  | 4 => ⟨239, 75, 34, 3200000, 472566⟩
  | 5 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 12650⟩
private def bonds : List AQInterval := [⟨0, 301, 7, 1833510, 2088836, 155849860705, 154350628714, 0⟩, ⟨1, 233, 5, 2088837, 2248354, 12149382646, 11743985699, 0⟩, ⟨2, 235, 5, 2248355, 2505328, 0, 0, 0⟩, ⟨3, 212, 4, 2505329, 2818946, 35903288520, 35616376620, 0⟩, ⟨4, 247, 5, 2818947, 3240510, 0, 0, 0⟩, ⟨5, 204, 2, 3240511, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (736965, 132523956, 50099787, 28078138494)
  | 1 => (251460, 32604880, 11514668, 5016130900)
  | 2 => (251460, 32604880, 11514668, 5016130900)
  | 3 => (251460, 32604880, 11514668, 5016130900)
  | 4 => (251460, 32604880, 11514668, 5016130900)
  | 5 => (251460, 32604880, 11514668, 5016130900)
  | _ => (736965, 132523956, 50099787, 28078138494)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_309_105_52.symm
  | 1, _ => groupStats_225_71_32.symm
  | 2, _ => groupStats_225_71_32.symm
  | 3, _ => groupStats_225_71_32.symm
  | 4, _ => groupStats_225_71_32.symm
  | 5, _ => groupStats_225_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 14 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210134⟩
  | 2 => ⟨239, 75, 34, 3200000, 18729⟩
  | 3 => ⟨239, 75, 34, 3200000, 315177⟩
  | 4 => ⟨239, 75, 34, 3200000, 473033⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 5, 1964581, 2216556, 27582337830, 26988030836, 0⟩, ⟨1, 234, 5, 2216557, 2447772, 0, 0, 0⟩, ⟨2, 243, 5, 2447773, 2749782, 0, 0, 0⟩, ⟨3, 244, 5, 2749783, 3120729, 0, 0, 0⟩, ⟨4, 209, 3, 3120730, 3309790, 70799473005, 70581472365, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250140, 32307880, 11452672, 4949305900)
  | 1 => (250140, 32307880, 11452672, 4949305900)
  | 2 => (250140, 32307880, 11452672, 4949305900)
  | 3 => (250140, 32307880, 11452672, 4949305900)
  | 4 => (250140, 32307880, 11452672, 4949305900)
  | _ => (250140, 32307880, 11452672, 4949305900)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_224_71_32.symm
  | 1, _ => groupStats_224_71_32.symm
  | 2, _ => groupStats_224_71_32.symm
  | 3, _ => groupStats_224_71_32.symm
  | 4, _ => groupStats_224_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 15 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 93576⟩
  | 2 => ⟨239, 75, 34, 3200000, 140236⟩
  | 3 => ⟨239, 75, 34, 3200000, 140259⟩
  | 4 => ⟨239, 75, 34, 3200000, 473133⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 233, 5, 2095652, 2186379, 11134982646, 10729711548, 0⟩, ⟨1, 232, 5, 2186380, 2378725, 0, 0, 0⟩, ⟨2, 235, 5, 2378726, 2663074, 0, 0, 0⟩, ⟨3, 241, 5, 2663075, 2970986, 0, 0, 0⟩, ⟨4, 204, 3, 2970987, 3309790, 82127481825, 81911577345, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248820, 32012200, 11390676, 4883073580)
  | 1 => (248820, 32012200, 11390676, 4883073580)
  | 2 => (248820, 32012200, 11390676, 4883073580)
  | 3 => (248820, 32012200, 11390676, 4883073580)
  | 4 => (248820, 32012200, 11390676, 4883073580)
  | _ => (248820, 32012200, 11390676, 4883073580)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_223_71_32.symm
  | 1, _ => groupStats_223_71_32.symm
  | 2, _ => groupStats_223_71_32.symm
  | 3, _ => groupStats_223_71_32.symm
  | 4, _ => groupStats_223_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 16 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 27924⟩
  | 1 => ⟨323, 109, 54, 4200000, 470281⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 473111⟩
  | _ => ⟨323, 109, 54, 4200000, 27924⟩
private def bonds : List AQInterval := [⟨0, 304, 6, 2226723, 2450219, 256835167529, 255527599198, 0⟩, ⟨1, 309, 6, 2450220, 2739742, 167622985751, 166331084231, 0⟩, ⟨2, 236, 4, 2739743, 3058053, 30943194780, 30619683450, 0⟩, ⟨3, 206, 3, 3058054, 3309790, 62447486235, 62235774075, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_105_52, tailRank_105_52)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_105_52.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (728379, 129879468, 49500198, 27263630466)
  | 1 => (728379, 129879468, 49500198, 27263630466)
  | 2 => (247500, 31717840, 11328680, 4817431300)
  | 3 => (247500, 31717840, 11328680, 4817431300)
  | _ => (728379, 129879468, 49500198, 27263630466)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_306_105_52.symm
  | 1, _ => groupStats_306_105_52.symm
  | 2, _ => groupStats_222_71_32.symm
  | 3, _ => groupStats_222_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 17 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 209215⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 209215⟩
private def bonds : List AQInterval := [⟨0, 308, 6, 2357794, 2687594, 160142804004, 158858855982, 0⟩, ⟨1, 233, 4, 2687595, 2947138, 23733612218, 23417918215, 0⟩, ⟨1, 243, 4, 2947139, 3309790, 16927177480, 16598536910, 0⟩]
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
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725517, 129003696, 49300335, 26995644234)
  | 1 => (246180, 31424800, 11266684, 4752376420)
  | _ => (725517, 129003696, 49300335, 26995644234)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_305_105_52.symm
  | 1, _ => groupStats_221_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 18 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 313565⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473057⟩
  | _ => ⟨323, 109, 54, 4200000, 313565⟩
private def bonds : List AQInterval := [⟨0, 314, 6, 2488865, 2863900, 195162294991, 193831758622, 0⟩, ⟨1, 240, 4, 2863901, 3216039, 39359171750, 39025473400, 0⟩, ⟨2, 210, 3, 3216040, 3309790, 73583468595, 73363371795, 0⟩]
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
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722655, 128130786, 49100472, 26729406684)
  | 1 => (244860, 31133080, 11204688, 4687906300)
  | 2 => (244860, 31133080, 11204688, 4687906300)
  | _ => (722655, 128130786, 49100472, 26729406684)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_304_105_52.symm
  | 1, _ => groupStats_220_71_32.symm
  | 2, _ => groupStats_220_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 470107⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473039⟩
  | _ => ⟨323, 109, 54, 4200000, 470107⟩
private def bonds : List AQInterval := [⟨0, 319, 6, 2619936, 2941440, 105084913069, 103770068125, 0⟩, ⟨1, 242, 4, 2941441, 3308661, 13784783229, 13458814866, 0⟩, ⟨2, 212, 3, 3308662, 3309790, 53903473005, 53687568525, 0⟩]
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
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719793, 127260738, 48900609, 26464912092)
  | 1 => (243540, 30842680, 11142692, 4624018300)
  | 2 => (243540, 30842680, 11142692, 4624018300)
  | _ => (719793, 127260738, 48900609, 26464912092)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_303_105_52.symm
  | 1, _ => groupStats_219_71_32.symm
  | 2, _ => groupStats_219_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 20 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315066⟩
  | 2 => ⟨239, 75, 34, 3200000, 473072⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 2751007, 2939527, 25320806392, 25002602555, 0⟩, ⟨1, 237, 4, 2939528, 3298609, 2264812218, 1951781688, 0⟩, ⟨2, 211, 3, 3298610, 3309790, 51119477415, 50905669095, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242220, 30553600, 11080696, 4560709780)
  | 1 => (242220, 30553600, 11080696, 4560709780)
  | 2 => (242220, 30553600, 11080696, 4560709780)
  | _ => (242220, 30553600, 11080696, 4560709780)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_218_71_32.symm
  | 1, _ => groupStats_218_71_32.symm
  | 2, _ => groupStats_218_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 21 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 473099⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 2882078, 3219330, 10629588996, 10306301574, 0⟩, ⟨1, 209, 3, 3219331, 3309790, 70799473005, 70581472365, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240900, 30265840, 11018700, 4497978100)
  | 1 => (240900, 30265840, 11018700, 4497978100)
  | _ => (240900, 30265840, 11018700, 4497978100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_217_71_32.symm
  | 1, _ => groupStats_217_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 22 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 242, 4, 3013149, 3309790, 9873968243, 9400035206, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239580, 29979400, 10956704, 4435820620)
  | _ => (239580, 29979400, 10956704, 4435820620)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_216_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 62489⟩
  | _ => ⟨239, 75, 34, 3200000, 62489⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3144220, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238260, 29694280, 10894708, 4374234700)
  | _ => (238260, 29694280, 10894708, 4374234700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_215_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 212, 3, 3275291, 3309790, 38732322916, 38538115280, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_29, tailRank_67_29)
  | _ => (baseRank_67_29, tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_67_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (178425, 19375005, 7643060, 2467596105)
  | _ => (178425, 19375005, 7643060, 2467596105)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_185_67_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 4 - 2 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 4 876 1480 ≤ 3309790) : HasBook d 4 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact p2.offer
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

end R4H2

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R5H1

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472465⟩
  | 2 => ⟨239, 75, 34, 3200000, 472454⟩
  | 3 => ⟨239, 75, 34, 3200000, 472676⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 8, 521319, 871632, 105701031216, 103874109867, 0⟩, ⟨1, 200, 6, 871633, 1102655, 40690000886, 40208904376, 0⟩, ⟨2, 208, 6, 1102656, 1326544, 0, 0, 0⟩, ⟨3, 210, 6, 1326545, 1609052, 0, 0, 0⟩, ⟨4, 196, 2, 1609053, 3309790, 352303583015, 352094332255, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_42, tailRank_88_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_88_42, tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_88_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (511313, 86581661, 29201515, 17474574479)
  | 1 => (259692, 34918561, 11778875, 5597532829)
  | 2 => (259692, 34918561, 11778875, 5597532829)
  | 3 => (259692, 34918561, 11778875, 5597532829)
  | 4 => (259692, 34918561, 11778875, 5597532829)
  | _ => (511313, 86581661, 29201515, 17474574479)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_296_88_42.symm
  | 1, _ => groupStats_235_70_33.symm
  | 2, _ => groupStats_235_70_33.symm
  | 3, _ => groupStats_235_70_33.symm
  | 4, _ => groupStats_235_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 4 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 12585⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 472389⟩
  | 3 => ⟨239, 75, 34, 3200000, 472659⟩
  | _ => ⟨239, 75, 34, 3200000, 12585⟩
private def bonds : List AQInterval := [⟨0, 201, 6, 652390, 1027217, 72798213950, 72080120350, 0⟩, ⟨1, 207, 6, 1027218, 1233385, 0, 0, 0⟩, ⟨2, 214, 6, 1233386, 1462945, 0, 0, 0⟩, ⟨3, 215, 6, 1462946, 1755418, 0, 0, 0⟩, ⟨1, 185, 1, 1755419, 3309790, 436214196525, 436079299101, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258400, 34614941, 11718882, 5526182129)
  | 1 => (258400, 34614941, 11718882, 5526182129)
  | 2 => (258400, 34614941, 11718882, 5526182129)
  | 3 => (258400, 34614941, 11718882, 5526182129)
  | _ => (258400, 34614941, 11718882, 5526182129)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_234_70_33.symm
  | 1, _ => groupStats_234_70_33.symm
  | 2, _ => groupStats_234_70_33.symm
  | 3, _ => groupStats_234_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 5 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 140126⟩
  | 1 => ⟨239, 75, 34, 3200000, 472448⟩
  | 2 => ⟨239, 75, 34, 3200000, 472725⟩
  | 3 => ⟨239, 75, 34, 3200000, 472731⟩
  | 4 => ⟨239, 75, 34, 3200000, 472854⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 140126⟩
private def bonds : List AQInterval := [⟨0, 204, 6, 783461, 1127729, 43857413950, 43142910818, 0⟩, ⟨1, 209, 6, 1127730, 1332458, 0, 0, 0⟩, ⟨2, 209, 6, 1332459, 1575671, 0, 0, 0⟩, ⟨3, 217, 6, 1575672, 1841828, 0, 0, 0⟩, ⟨4, 192, 3, 1841829, 2521103, 167260255365, 167023284477, 0⟩, ⟨5, 226, 3, 2521104, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | 5 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | 5, _ => rank_eq_70_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257108, 34312613, 11658889, 5455437377)
  | 1 => (257108, 34312613, 11658889, 5455437377)
  | 2 => (257108, 34312613, 11658889, 5455437377)
  | 3 => (257108, 34312613, 11658889, 5455437377)
  | 4 => (257108, 34312613, 11658889, 5455437377)
  | 5 => (257108, 34312613, 11658889, 5455437377)
  | _ => (257108, 34312613, 11658889, 5455437377)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_233_70_33.symm
  | 1, _ => groupStats_233_70_33.symm
  | 2, _ => groupStats_233_70_33.symm
  | 3, _ => groupStats_233_70_33.symm
  | 4, _ => groupStats_233_70_33.symm
  | 5, _ => groupStats_233_70_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 6 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 140184⟩
  | 2 => ⟨239, 75, 34, 3200000, 315226⟩
  | 3 => ⟨239, 75, 34, 3200000, 473033⟩
  | 4 => ⟨239, 75, 34, 3200000, 472815⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 210, 6, 914532, 1256273, 3271780268, 2562312291, 0⟩, ⟨1, 215, 6, 1256274, 1481027, 0, 0, 0⟩, ⟨2, 215, 6, 1481028, 1739890, 0, 0, 0⟩, ⟨3, 215, 6, 1739891, 2022239, 0, 0, 0⟩, ⟨4, 196, 3, 2022240, 2780390, 153148250955, 152911280067, 0⟩, ⟨0, 228, 3, 2780391, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255816, 34011577, 11598896, 5385295989)
  | 1 => (255816, 34011577, 11598896, 5385295989)
  | 2 => (255816, 34011577, 11598896, 5385295989)
  | 3 => (255816, 34011577, 11598896, 5385295989)
  | 4 => (255816, 34011577, 11598896, 5385295989)
  | _ => (255816, 34011577, 11598896, 5385295989)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_232_70_33.symm
  | 1, _ => groupStats_232_70_33.symm
  | 2, _ => groupStats_232_70_33.symm
  | 3, _ => groupStats_232_70_33.symm
  | 4, _ => groupStats_232_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 7 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 12637⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472689⟩
  | _ => ⟨323, 109, 54, 4200000, 12637⟩
private def bonds : List AQInterval := [⟨0, 288, 8, 1045603, 1348165, 141550159520, 138900508472, 0⟩, ⟨1, 210, 5, 1348166, 1560331, 50978204361, 50576611071, 0⟩, ⟨1, 218, 5, 1560332, 1792650, 30818182646, 30410469601, 0⟩, ⟨2, 225, 5, 1792651, 2068662, 0, 0, 0⟩, ⟨3, 223, 5, 2068663, 2445117, 0, 0, 0⟩, ⟨1, 202, 2, 2445118, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (741576, 135421890, 49980060, 29209841558)
  | 1 => (254524, 33711833, 11538903, 5315755381)
  | 2 => (254524, 33711833, 11538903, 5315755381)
  | 3 => (254524, 33711833, 11538903, 5315755381)
  | _ => (741576, 135421890, 49980060, 29209841558)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_315_104_53.symm
  | 1, _ => groupStats_231_70_33.symm
  | 2, _ => groupStats_231_70_33.symm
  | 3, _ => groupStats_231_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472718⟩
  | 4 => ⟨239, 75, 34, 3200000, 472725⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 8, 1176674, 1506464, 35369959520, 32730345029, 0⟩, ⟨1, 216, 5, 1506465, 1738703, 27634197104, 27232618900, 0⟩, ⟨2, 223, 5, 1738704, 1987221, 6011782646, 5607147145, 0⟩, ⟨3, 220, 5, 1987222, 2312278, 0, 0, 0⟩, ⟨4, 216, 4, 2312279, 2795183, 32735241490, 32430051710, 0⟩, ⟨1, 203, 2, 2795184, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (738767, 134537055, 49785762, 28931118533)
  | 1 => (253232, 33413381, 11478910, 5246812969)
  | 2 => (253232, 33413381, 11478910, 5246812969)
  | 3 => (253232, 33413381, 11478910, 5246812969)
  | 4 => (253232, 33413381, 11478910, 5246812969)
  | _ => (738767, 134537055, 49785762, 28931118533)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_314_104_53.symm
  | 1, _ => groupStats_230_70_33.symm
  | 2, _ => groupStats_230_70_33.symm
  | 3, _ => groupStats_230_70_33.symm
  | 4, _ => groupStats_230_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 9 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472716⟩
  | 4 => ⟨239, 75, 34, 3200000, 472660⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 6, 1307745, 1568069, 42313955556, 41493911562, 0⟩, ⟨1, 218, 5, 1568070, 1785864, 30341382646, 29933728754, 0⟩, ⟨2, 224, 5, 1785865, 2021435, 7310975449, 6903321557, 0⟩, ⟨3, 221, 5, 2021436, 2329395, 0, 0, 0⟩, ⟨4, 231, 5, 2329396, 2694110, 0, 0, 0⟩, ⟨1, 205, 2, 2694111, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421701, 66251605, 22720383, 12387746203)
  | 1 => (251940, 33116221, 11418917, 5178466169)
  | 2 => (251940, 33116221, 11418917, 5178466169)
  | 3 => (251940, 33116221, 11418917, 5178466169)
  | 4 => (251940, 33116221, 11418917, 5178466169)
  | _ => (421701, 66251605, 22720383, 12387746203)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_274_83_42.symm
  | 1, _ => groupStats_229_70_33.symm
  | 2, _ => groupStats_229_70_33.symm
  | 3, _ => groupStats_229_70_33.symm
  | 4, _ => groupStats_229_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 10 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472446⟩
  | 3 => ⟨239, 75, 34, 3200000, 472700⟩
  | 4 => ⟨239, 75, 34, 3200000, 472744⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 218, 5, 1438816, 1747115, 30014982646, 29607369248, 0⟩, ⟨1, 223, 5, 1747116, 1960194, 5534982646, 5130406298, 0⟩, ⟨2, 226, 5, 1960195, 2222062, 0, 0, 0⟩, ⟨3, 227, 5, 2222063, 2557452, 0, 0, 0⟩, ⟨4, 221, 4, 2557453, 2981235, 0, 0, 0⟩, ⟨0, 206, 2, 2981236, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250648, 32820353, 11358924, 5110712397)
  | 1 => (250648, 32820353, 11358924, 5110712397)
  | 2 => (250648, 32820353, 11358924, 5110712397)
  | 3 => (250648, 32820353, 11358924, 5110712397)
  | 4 => (250648, 32820353, 11358924, 5110712397)
  | _ => (250648, 32820353, 11358924, 5110712397)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_228_70_33.symm
  | 1, _ => groupStats_228_70_33.symm
  | 2, _ => groupStats_228_70_33.symm
  | 3, _ => groupStats_228_70_33.symm
  | 4, _ => groupStats_228_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 11 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 93561⟩
  | 3 => ⟨239, 75, 34, 3200000, 315225⟩
  | 4 => ⟨239, 75, 34, 3200000, 210329⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 222, 5, 1569887, 1824556, 24833711625, 24239745633, 0⟩, ⟨1, 226, 5, 1824557, 2049931, 0, 0, 0⟩, ⟨2, 230, 5, 2049932, 2313024, 0, 0, 0⟩, ⟨3, 230, 5, 2313025, 2642351, 0, 0, 0⟩, ⟨4, 235, 5, 2642352, 3072410, 0, 0, 0⟩, ⟨1, 202, 2, 3072411, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249356, 32525777, 11298931, 5043549069)
  | 1 => (249356, 32525777, 11298931, 5043549069)
  | 2 => (249356, 32525777, 11298931, 5043549069)
  | 3 => (249356, 32525777, 11298931, 5043549069)
  | 4 => (249356, 32525777, 11298931, 5043549069)
  | _ => (249356, 32525777, 11298931, 5043549069)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_227_70_33.symm
  | 1, _ => groupStats_227_70_33.symm
  | 2, _ => groupStats_227_70_33.symm
  | 3, _ => groupStats_227_70_33.symm
  | 4, _ => groupStats_227_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 12 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 62490⟩
  | 2 => ⟨239, 75, 34, 3200000, 62523⟩
  | 3 => ⟨239, 75, 34, 3200000, 62581⟩
  | 4 => ⟨239, 75, 34, 3200000, 41848⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 5, 1700958, 1947442, 27311625, 0, 0⟩, ⟨1, 225, 5, 1947443, 2171807, 0, 0, 0⟩, ⟨2, 225, 5, 2171808, 2453585, 0, 0, 0⟩, ⟨3, 222, 5, 2453586, 2795068, 0, 0, 0⟩, ⟨4, 225, 5, 2795069, 3238711, 0, 0, 0⟩, ⟨0, 204, 2, 3238712, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248064, 32232493, 11238938, 4976973601)
  | 1 => (248064, 32232493, 11238938, 4976973601)
  | 2 => (248064, 32232493, 11238938, 4976973601)
  | 3 => (248064, 32232493, 11238938, 4976973601)
  | 4 => (248064, 32232493, 11238938, 4976973601)
  | _ => (248064, 32232493, 11238938, 4976973601)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_226_70_33.symm
  | 1, _ => groupStats_226_70_33.symm
  | 2, _ => groupStats_226_70_33.symm
  | 3, _ => groupStats_226_70_33.symm
  | 4, _ => groupStats_226_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 13 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 8567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472645⟩
  | 3 => ⟨239, 75, 34, 3200000, 473064⟩
  | _ => ⟨323, 109, 54, 4200000, 8567⟩
private def bonds : List AQInterval := [⟨0, 314, 7, 1832029, 2118141, 0, 0, 0⟩, ⟨1, 220, 4, 2118142, 2357760, 68639194780, 68311006790, 0⟩, ⟨2, 219, 4, 2357761, 2648804, 10188047364, 9887986824, 0⟩, ⟨1, 235, 4, 2648805, 3047661, 13279177480, 12950989490, 0⟩, ⟨3, 207, 3, 3047662, 3309790, 36943481825, 36733182985, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (724722, 130155015, 48814272, 27563893963)
  | 1 => (246772, 31940501, 11178945, 4910983409)
  | 2 => (246772, 31940501, 11178945, 4910983409)
  | 3 => (246772, 31940501, 11178945, 4910983409)
  | _ => (724722, 130155015, 48814272, 27563893963)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_309_104_53.symm
  | 1, _ => groupStats_225_70_33.symm
  | 2, _ => groupStats_225_70_33.symm
  | 3, _ => groupStats_225_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 14 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472692⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 473104⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 304, 6, 1963100, 2275508, 189166514195, 187171430064, 0⟩, ⟨1, 216, 4, 2275509, 2530615, 32732041490, 32426852107, 0⟩, ⟨2, 231, 4, 2530616, 2868497, 4972000579, 4654013504, 0⟩, ⟨3, 203, 3, 2868498, 3289898, 51055486235, 50845187395, 0⟩, ⟨2, 233, 3, 3289899, 3309790, 77788180955, 77532769417, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (721913, 129287034, 48619974, 27295687834)
  | 1 => (245480, 31649801, 11118952, 4845575909)
  | 2 => (245480, 31649801, 11118952, 4845575909)
  | 3 => (245480, 31649801, 11118952, 4845575909)
  | _ => (721913, 129287034, 48619974, 27295687834)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_308_104_53.symm
  | 1, _ => groupStats_224_70_33.symm
  | 2, _ => groupStats_224_70_33.symm
  | 3, _ => groupStats_224_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 15 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93209⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473091⟩
  | _ => ⟨323, 109, 54, 4200000, 93209⟩
private def bonds : List AQInterval := [⟨0, 301, 6, 2094171, 2422330, 140201113069, 138882948808, 0⟩, ⟨1, 226, 4, 2422331, 2660146, 23458406392, 23140433609, 0⟩, ⟨1, 235, 4, 2660147, 3028475, 12738377480, 12410256583, 0⟩, ⟨2, 206, 3, 3028476, 3309790, 58332273005, 58115819077, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719104, 128421862, 48425676, 27029214858)
  | 1 => (244188, 31360393, 11058959, 4780748517)
  | 2 => (244188, 31360393, 11058959, 4780748517)
  | _ => (719104, 128421862, 48425676, 27029214858)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_307_104_53.symm
  | 1, _ => groupStats_223_70_33.symm
  | 2, _ => groupStats_223_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 16 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41684⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473073⟩
  | _ => ⟨323, 109, 54, 4200000, 41684⟩
private def bonds : List AQInterval := [⟨0, 300, 6, 2225242, 2485117, 23617640595, 22361124082, 0⟩, ⟨1, 228, 4, 2485118, 2745758, 19792716973, 19317553391, 0⟩, ⟨1, 238, 4, 2745759, 3121270, 0, 0, 0⟩, ⟨2, 208, 3, 3121271, 3309790, 39369077415, 39156726879, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (716295, 127559499, 48231378, 26764469417)
  | 1 => (242896, 31072277, 10998966, 4716498649)
  | 2 => (242896, 31072277, 10998966, 4716498649)
  | _ => (716295, 127559499, 48231378, 26764469417)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_306_104_53.symm
  | 1, _ => groupStats_222_70_33.symm
  | 2, _ => groupStats_222_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473094⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 2356313, 2633461, 26754394780, 26431403123, 0⟩, ⟨1, 234, 4, 2633462, 2972372, 10107983229, 9782471019, 0⟩, ⟨2, 205, 3, 2972373, 3309790, 55906677415, 55692275183, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241604, 30785453, 10938973, 4652823721)
  | 1 => (241604, 30785453, 10938973, 4652823721)
  | 2 => (241604, 30785453, 10938973, 4652823721)
  | _ => (241604, 30785453, 10938973, 4652823721)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_221_70_33.symm
  | 1, _ => groupStats_221_70_33.symm
  | 2, _ => groupStats_221_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 473088⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 2487384, 2666101, 26399194780, 26076247190, 0⟩, ⟨0, 236, 4, 2666102, 3023534, 13247171750, 12916712920, 0⟩, ⟨1, 206, 3, 3023535, 3309790, 58332273005, 58115819077, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240312, 30499921, 10878980, 4589721149)
  | 1 => (240312, 30499921, 10878980, 4589721149)
  | _ => (240312, 30499921, 10878980, 4589721149)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_220_70_33.symm
  | 1, _ => groupStats_220_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 19 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 41754⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 4, 2618455, 2980053, 9899006111, 9425069967, 0⟩, ⟨1, 240, 4, 2980054, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239020, 30215681, 10818987, 4527188349)
  | 1 => (239020, 30215681, 10818987, 4527188349)
  | _ => (239020, 30215681, 10818987, 4527188349)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_219_70_33.symm
  | 1, _ => groupStats_219_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 209193⟩
  | 1 => ⟨239, 75, 34, 3200000, 473074⟩
  | _ => ⟨323, 109, 54, 4200000, 209193⟩
private def bonds : List AQInterval := [⟨0, 307, 5, 2749526, 3181861, 149660098679, 148573527544, 0⟩, ⟨1, 209, 3, 3181862, 3309790, 41794673005, 41580270773, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (705059, 124138137, 47454186, 25722650643)
  | 1 => (237728, 29932733, 10758994, 4465222737)
  | _ => (705059, 124138137, 47454186, 25722650643)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_302_104_53.symm
  | 1, _ => groupStats_218_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 313539⟩
  | _ => ⟨323, 109, 54, 4200000, 313539⟩
private def bonds : List AQInterval := [⟨0, 312, 5, 2880597, 3309790, 78873298679, 77793418582, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (702250, 123289819, 47259888, 25466458607)
  | _ => (702250, 123289819, 47259888, 25466458607)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_301_104_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 470039⟩
  | _ => ⟨323, 109, 54, 4200000, 470039⟩
private def bonds : List AQInterval := [⟨0, 317, 5, 3011668, 3309790, 105400423276, 104288100736, 0⟩]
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
  | 0 => (baseRank_104_53, tailRank_104_53)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (699441, 122444310, 47065590, 25211960398)
  | _ => (699441, 122444310, 47065590, 25211960398)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_300_104_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 3142739, 3309790, 30783522916, 30590301428, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_30, tailRank_66_30)
  | _ => (baseRank_66_30, tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176638, 19230602, 7492266, 2459782792)
  | _ => (176638, 19230602, 7492266, 2459782792)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_186_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 3273810, 3309790, 17855519170, 17662414400, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_30, tailRank_66_30)
  | _ => (baseRank_66_30, tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175491, 19017260, 7442170, 2420101180)
  | _ => (175491, 19017260, 7442170, 2420101180)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_185_66_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 5 - 1 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 5 876 1480 ≤ 3309790) : HasBook d 5 1 := by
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

end R5H1

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R5H2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93506⟩
  | 1 => ⟨239, 75, 34, 3200000, 472506⟩
  | 2 => ⟨239, 75, 34, 3200000, 472478⟩
  | 3 => ⟨239, 75, 34, 3200000, 472706⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 93506⟩
private def bonds : List AQInterval := [⟨0, 195, 7, 390248, 782904, 0, 0, 0⟩, ⟨1, 196, 6, 782905, 1000634, 22504435864, 22039481771, 0⟩, ⟨2, 204, 6, 1000635, 1228936, 0, 0, 0⟩, ⟨3, 206, 6, 1228937, 1512674, 0, 0, 0⟩, ⟨4, 194, 2, 1512675, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259974, 35086623, 11770198, 5647514301)
  | 1 => (259974, 35086623, 11770198, 5647514301)
  | 2 => (259974, 35086623, 11770198, 5647514301)
  | 3 => (259974, 35086623, 11770198, 5647514301)
  | 4 => (259974, 35086623, 11770198, 5647514301)
  | _ => (259974, 35086623, 11770198, 5647514301)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_236_70_32.symm
  | 1, _ => groupStats_236_70_32.symm
  | 2, _ => groupStats_236_70_32.symm
  | 3, _ => groupStats_236_70_32.symm
  | 4, _ => groupStats_236_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 3 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472433⟩
  | 2 => ⟨239, 75, 34, 3200000, 472434⟩
  | 3 => ⟨239, 75, 34, 3200000, 472701⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 8, 521319, 908057, 69269031216, 67446629712, 0⟩, ⟨1, 202, 6, 908058, 1147488, 0, 0, 0⟩, ⟨2, 210, 6, 1147489, 1374775, 0, 0, 0⟩, ⟨3, 211, 6, 1374776, 1662514, 0, 0, 0⟩, ⟨4, 196, 2, 1662515, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_41, tailRank_88_41)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_88_41, tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_88_41.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510048, 86366616, 29092735, 17431268904)
  | 1 => (258687, 34782891, 11710545, 5575833549)
  | 2 => (258687, 34782891, 11710545, 5575833549)
  | 3 => (258687, 34782891, 11710545, 5575833549)
  | 4 => (258687, 34782891, 11710545, 5575833549)
  | _ => (510048, 86366616, 29092735, 17431268904)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_296_88_41.symm
  | 1, _ => groupStats_235_70_32.symm
  | 2, _ => groupStats_235_70_32.symm
  | 3, _ => groupStats_235_70_32.symm
  | 4, _ => groupStats_235_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 4 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93526⟩
  | 1 => ⟨239, 75, 34, 3200000, 472455⟩
  | 2 => ⟨239, 75, 34, 3200000, 472745⟩
  | 3 => ⟨239, 75, 34, 3200000, 472658⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 93526⟩
private def bonds : List AQInterval := [⟨0, 199, 6, 652390, 1043230, 50398213950, 49682899350, 0⟩, ⟨1, 206, 6, 1043231, 1258363, 0, 0, 0⟩, ⟨2, 206, 6, 1258364, 1492300, 0, 0, 0⟩, ⟨3, 216, 6, 1492301, 1784080, 0, 0, 0⟩, ⟨4, 197, 2, 1784081, 3309790, 330268385870, 330063002287, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257400, 34480446, 11650892, 5504758974)
  | 1 => (257400, 34480446, 11650892, 5504758974)
  | 2 => (257400, 34480446, 11650892, 5504758974)
  | 3 => (257400, 34480446, 11650892, 5504758974)
  | 4 => (257400, 34480446, 11650892, 5504758974)
  | _ => (257400, 34480446, 11650892, 5504758974)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_234_70_32.symm
  | 1, _ => groupStats_234_70_32.symm
  | 2, _ => groupStats_234_70_32.symm
  | 3, _ => groupStats_234_70_32.symm
  | 4, _ => groupStats_234_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 5 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 210033⟩
  | 1 => ⟨239, 75, 34, 3200000, 315043⟩
  | 2 => ⟨239, 75, 34, 3200000, 472708⟩
  | 3 => ⟨239, 75, 34, 3200000, 210273⟩
  | 4 => ⟨239, 75, 34, 3200000, 472857⟩
  | _ => ⟨239, 75, 34, 3200000, 210033⟩
private def bonds : List AQInterval := [⟨0, 204, 6, 783461, 1127729, 21569413950, 20857675923, 0⟩, ⟨1, 210, 6, 1127730, 1350109, 0, 0, 0⟩, ⟨2, 210, 6, 1350110, 1600188, 0, 0, 0⟩, ⟨3, 218, 6, 1600189, 1874161, 0, 0, 0⟩, ⟨4, 182, 2, 1874162, 3309790, 266610835440, 266433028668, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256113, 34179288, 11591239, 5434288002)
  | 1 => (256113, 34179288, 11591239, 5434288002)
  | 2 => (256113, 34179288, 11591239, 5434288002)
  | 3 => (256113, 34179288, 11591239, 5434288002)
  | 4 => (256113, 34179288, 11591239, 5434288002)
  | _ => (256113, 34179288, 11591239, 5434288002)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_233_70_32.symm
  | 1, _ => groupStats_233_70_32.symm
  | 2, _ => groupStats_233_70_32.symm
  | 3, _ => groupStats_233_70_32.symm
  | 4, _ => groupStats_233_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 6 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93509⟩
  | 1 => ⟨239, 75, 34, 3200000, 27953⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | 4 => ⟨239, 75, 34, 3200000, 472728⟩
  | _ => ⟨239, 75, 34, 3200000, 93509⟩
private def bonds : List AQInterval := [⟨0, 210, 6, 914532, 1256273, 0, 0, 0⟩, ⟨1, 210, 6, 1256274, 1462338, 0, 0, 0⟩, ⟨2, 214, 5, 1462339, 1716632, 12485411635, 12091481636, 0⟩, ⟨3, 223, 5, 1716633, 2001933, 0, 0, 0⟩, ⟨4, 209, 4, 2001934, 2502273, 38447259120, 38148359805, 0⟩, ⟨2, 200, 2, 2502274, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (254826, 33879417, 11531586, 5364418059)
  | 1 => (254826, 33879417, 11531586, 5364418059)
  | 2 => (254826, 33879417, 11531586, 5364418059)
  | 3 => (254826, 33879417, 11531586, 5364418059)
  | 4 => (254826, 33879417, 11531586, 5364418059)
  | _ => (254826, 33879417, 11531586, 5364418059)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_232_70_32.symm
  | 1, _ => groupStats_232_70_32.symm
  | 2, _ => groupStats_232_70_32.symm
  | 3, _ => groupStats_232_70_32.symm
  | 4, _ => groupStats_232_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 7 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 12635⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472725⟩
  | 4 => ⟨239, 75, 34, 3200000, 472773⟩
  | _ => ⟨323, 109, 54, 4200000, 12635⟩
private def bonds : List AQInterval := [⟨0, 290, 8, 1045603, 1384168, 141550159520, 138900508472, 0⟩, ⟨1, 211, 5, 1384169, 1604101, 30646464570, 30051777434, 0⟩, ⟨2, 218, 5, 1604102, 1849597, 0, 0, 0⟩, ⟨3, 216, 5, 1849598, 2142267, 0, 0, 0⟩, ⟨4, 211, 4, 2142268, 2597678, 42012047364, 41708038659, 0⟩, ⟨1, 202, 2, 2597679, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (741576, 135421890, 49980060, 29209841558)
  | 1 => (253539, 33580833, 11471933, 5295146571)
  | 2 => (253539, 33580833, 11471933, 5295146571)
  | 3 => (253539, 33580833, 11471933, 5295146571)
  | 4 => (253539, 33580833, 11471933, 5295146571)
  | _ => (741576, 135421890, 49980060, 29209841558)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_315_104_52.symm
  | 1, _ => groupStats_231_70_32.symm
  | 2, _ => groupStats_231_70_32.symm
  | 3, _ => groupStats_231_70_32.symm
  | 4, _ => groupStats_231_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 8 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93109⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472737⟩
  | 4 => ⟨239, 75, 34, 3200000, 472778⟩
  | _ => ⟨323, 109, 54, 4200000, 93109⟩
private def bonds : List AQInterval := [⟨0, 296, 8, 1176674, 1497771, 35369959520, 32730345029, 0⟩, ⟨1, 215, 5, 1497772, 1721643, 13739804361, 13342830960, 0⟩, ⟨2, 223, 5, 1721644, 1967680, 0, 0, 0⟩, ⟨3, 219, 5, 1967681, 2281822, 0, 0, 0⟩, ⟨4, 214, 4, 2281823, 2714145, 19634453241, 19335553926, 0⟩, ⟨1, 203, 2, 2714146, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (738767, 134537055, 49785762, 28931118533)
  | 1 => (252252, 33283536, 11412280, 5226470964)
  | 2 => (252252, 33283536, 11412280, 5226470964)
  | 3 => (252252, 33283536, 11412280, 5226470964)
  | 4 => (252252, 33283536, 11412280, 5226470964)
  | _ => (738767, 134537055, 49785762, 28931118533)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_314_104_52.symm
  | 1, _ => groupStats_230_70_32.symm
  | 2, _ => groupStats_230_70_32.symm
  | 3, _ => groupStats_230_70_32.symm
  | 4, _ => groupStats_230_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 9 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472739⟩
  | 3 => ⟨239, 75, 34, 3200000, 472570⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 212, 5, 1307745, 1568069, 40722189865, 40316114048, 0⟩, ⟨0, 218, 5, 1568070, 1785864, 17621382646, 17215306829, 0⟩, ⟨1, 225, 5, 1785865, 2041597, 0, 0, 0⟩, ⟨2, 221, 5, 2041598, 2356537, 0, 0, 0⟩, ⟨3, 234, 5, 2356538, 2742019, 0, 0, 0⟩, ⟨1, 198, 2, 2742020, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250965, 32987526, 11352627, 5158388664)
  | 1 => (250965, 32987526, 11352627, 5158388664)
  | 2 => (250965, 32987526, 11352627, 5158388664)
  | 3 => (250965, 32987526, 11352627, 5158388664)
  | _ => (250965, 32987526, 11352627, 5158388664)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_229_70_32.symm
  | 1, _ => groupStats_229_70_32.symm
  | 2, _ => groupStats_229_70_32.symm
  | 3, _ => groupStats_229_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 210139⟩
  | 3 => ⟨239, 75, 34, 3200000, 472688⟩
  | 4 => ⟨239, 75, 34, 3200000, 472733⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 218, 5, 1438816, 1747115, 17294982646, 16888947323, 0⟩, ⟨1, 223, 5, 1747116, 1974410, 0, 0, 0⟩, ⟨2, 227, 5, 1974411, 2246763, 0, 0, 0⟩, ⟨3, 228, 5, 2246764, 2590057, 0, 0, 0⟩, ⟨4, 222, 4, 2590058, 3049485, 0, 0, 0⟩, ⟨0, 206, 2, 3049486, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249678, 32692803, 11292974, 5090897097)
  | 1 => (249678, 32692803, 11292974, 5090897097)
  | 2 => (249678, 32692803, 11292974, 5090897097)
  | 3 => (249678, 32692803, 11292974, 5090897097)
  | 4 => (249678, 32692803, 11292974, 5090897097)
  | _ => (249678, 32692803, 11292974, 5090897097)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_228_70_32.symm
  | 1, _ => groupStats_228_70_32.symm
  | 2, _ => groupStats_228_70_32.symm
  | 3, _ => groupStats_228_70_32.symm
  | 4, _ => groupStats_228_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 11 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 41748⟩
  | 2 => ⟨239, 75, 34, 3200000, 140256⟩
  | 3 => ⟨239, 75, 34, 3200000, 210468⟩
  | 4 => ⟨239, 75, 34, 3200000, 93699⟩
  | 5 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 222, 5, 1569887, 1824556, 6305711625, 5714044263, 0⟩, ⟨1, 226, 5, 1824557, 2045698, 0, 0, 0⟩, ⟨2, 224, 5, 2045699, 2309613, 0, 0, 0⟩, ⟨3, 218, 5, 2309614, 2631595, 0, 0, 0⟩, ⟨4, 229, 5, 2631596, 3063279, 0, 0, 0⟩, ⟨5, 202, 2, 3063280, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | 5 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | 5, _ => rank_eq_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248391, 32399367, 11233321, 5023993689)
  | 1 => (248391, 32399367, 11233321, 5023993689)
  | 2 => (248391, 32399367, 11233321, 5023993689)
  | 3 => (248391, 32399367, 11233321, 5023993689)
  | 4 => (248391, 32399367, 11233321, 5023993689)
  | 5 => (248391, 32399367, 11233321, 5023993689)
  | _ => (248391, 32399367, 11233321, 5023993689)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_227_70_32.symm
  | 1, _ => groupStats_227_70_32.symm
  | 2, _ => groupStats_227_70_32.symm
  | 3, _ => groupStats_227_70_32.symm
  | 4, _ => groupStats_227_70_32.symm
  | 5, _ => groupStats_227_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 876 1480 3309790 (323, 109, 54, 4200000) 12 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 472586⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 309, 7, 1700958, 1989402, 30790323417, 28480675709, 0⟩, ⟨1, 216, 4, 1989403, 2249771, 51116018055, 50799244212, 0⟩, ⟨2, 227, 4, 2249772, 2534220, 43979977480, 43647980672, 0⟩, ⟨1, 231, 4, 2534221, 2919156, 0, 0, 0⟩, ⟨3, 233, 4, 2919157, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (727531, 131025805, 49008570, 27833838863)
  | 1 => (247104, 32107218, 11173668, 4957675866)
  | 2 => (247104, 32107218, 11173668, 4957675866)
  | 3 => (247104, 32107218, 11173668, 4957675866)
  | _ => (727531, 131025805, 49008570, 27833838863)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_310_104_52.symm
  | 1, _ => groupStats_226_70_32.symm
  | 2, _ => groupStats_226_70_32.symm
  | 3, _ => groupStats_226_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 8567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473040⟩
  | _ => ⟨323, 109, 54, 4200000, 8567⟩
private def bonds : List AQInterval := [⟨0, 314, 7, 1832029, 2116608, 0, 0, 0⟩, ⟨1, 220, 4, 2116609, 2343074, 58399194780, 58072277190, 0⟩, ⟨1, 229, 4, 2343075, 2619847, 19493588996, 19169201884, 0⟩, ⟨1, 234, 4, 2619848, 3012780, 1039183229, 714796117, 0⟩, ⟨2, 207, 3, 3012781, 3309790, 53941868595, 53724208581, 0⟩]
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
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (724722, 130155015, 48814272, 27563893963)
  | 1 => (245817, 31816356, 11114015, 4891941054)
  | 2 => (245817, 31816356, 11114015, 4891941054)
  | _ => (724722, 130155015, 48814272, 27563893963)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_309_104_52.symm
  | 1, _ => groupStats_225_70_32.symm
  | 2, _ => groupStats_225_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 14 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472708⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 473075⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 305, 6, 1963100, 2294136, 207919624713, 205922767967, 0⟩, ⟨1, 216, 4, 2294137, 2539956, 23212041490, 22908033182, 0⟩, ⟨2, 231, 4, 2539957, 2885585, 0, 0, 0⟩, ⟨3, 204, 3, 2885586, 3309790, 46857081825, 46645553079, 0⟩]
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
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (721913, 129287034, 48619974, 27295687834)
  | 1 => (244530, 31526781, 11054362, 4826786679)
  | 2 => (244530, 31526781, 11054362, 4826786679)
  | 3 => (244530, 31526781, 11054362, 4826786679)
  | _ => (721913, 129287034, 48619974, 27295687834)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_308_104_52.symm
  | 1, _ => groupStats_224_70_32.symm
  | 2, _ => groupStats_224_70_32.symm
  | 3, _ => groupStats_224_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 15 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139587⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473047⟩
  | _ => ⟨323, 109, 54, 4200000, 139587⟩
private def bonds : List AQInterval := [⟨0, 302, 6, 2094171, 2396670, 144980694991, 143654901978, 0⟩, ⟨1, 226, 4, 2396671, 2649814, 13538406392, 13221664309, 0⟩, ⟨1, 235, 4, 2649815, 3022959, 2498377480, 2171526983, 0⟩, ⟨2, 207, 3, 3022960, 3309790, 53941868595, 53724208581, 0⟩]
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
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719104, 128421862, 48425676, 27029214858)
  | 1 => (243243, 31238493, 10994709, 4762210167)
  | 2 => (243243, 31238493, 10994709, 4762210167)
  | _ => (719104, 128421862, 48425676, 27029214858)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_307_104_52.symm
  | 1, _ => groupStats_223_70_32.symm
  | 2, _ => groupStats_223_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 16 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473018⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 224, 4, 2225242, 2485117, 37266394780, 36942098978, 0⟩, ⟨1, 229, 4, 2485118, 2780975, 11935438144, 11461249356, 0⟩, ⟨1, 239, 4, 2780976, 3159433, 0, 0, 0⟩, ⟨2, 210, 3, 3159434, 3309790, 37468268595, 37252652337, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241956, 30951492, 10935056, 4698208944)
  | 1 => (241956, 30951492, 10935056, 4698208944)
  | 2 => (241956, 30951492, 10935056, 4698208944)
  | _ => (241956, 30951492, 10935056, 4698208944)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_222_70_32.symm
  | 1, _ => groupStats_222_70_32.symm
  | 2, _ => groupStats_222_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 473094⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 2356313, 2633461, 16674394780, 16352653673, 0⟩, ⟨1, 234, 4, 2633462, 2972574, 0, 0, 0⟩, ⟨2, 205, 3, 2972575, 3309790, 49218677415, 49005104913, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240669, 30665778, 10875403, 4634780436)
  | 1 => (240669, 30665778, 10875403, 4634780436)
  | 2 => (240669, 30665778, 10875403, 4634780436)
  | _ => (240669, 30665778, 10875403, 4634780436)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_221_70_32.symm
  | 1, _ => groupStats_221_70_32.symm
  | 2, _ => groupStats_221_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210146⟩
  | 2 => ⟨239, 75, 34, 3200000, 473075⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 4, 2487384, 2755461, 10689015806, 10214981652, 0⟩, ⟨1, 233, 4, 2755462, 3123531, 0, 0, 0⟩, ⟨2, 208, 3, 3123532, 3309790, 32745077415, 32533548669, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239382, 30381351, 10815750, 4571922069)
  | 1 => (239382, 30381351, 10815750, 4571922069)
  | 2 => (239382, 30381351, 10815750, 4571922069)
  | _ => (239382, 30381351, 10815750, 4571922069)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_220_70_32.symm
  | 1, _ => groupStats_220_70_32.symm
  | 2, _ => groupStats_220_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 18723⟩
  | 1 => ⟨239, 75, 34, 3200000, 473114⟩
  | _ => ⟨239, 75, 34, 3200000, 18723⟩
private def bonds : List AQInterval := [⟨0, 237, 4, 2618455, 3002876, 0, 0, 0⟩, ⟨1, 205, 3, 3002877, 3309790, 49218677415, 49005104913, 0⟩]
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
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238095, 30098211, 10756097, 4509631269)
  | 1 => (238095, 30098211, 10756097, 4509631269)
  | _ => (238095, 30098211, 10756097, 4509631269)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_219_70_32.symm
  | 1, _ => groupStats_219_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 20 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 209175⟩
  | 1 => ⟨239, 75, 34, 3200000, 473040⟩
  | _ => ⟨323, 109, 54, 4200000, 209175⟩
private def bonds : List AQInterval := [⟨0, 308, 5, 2749526, 3191297, 155472883535, 154379750784, 0⟩, ⟨1, 210, 3, 3191298, 3309790, 37468268595, 37252652337, 0⟩]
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
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (705059, 124138137, 47454186, 25722650643)
  | 1 => (236808, 29816358, 10696444, 4447905462)
  | _ => (705059, 124138137, 47454186, 25722650643)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_302_104_52.symm
  | 1, _ => groupStats_218_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 313512⟩
  | _ => ⟨323, 109, 54, 4200000, 313512⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2880597, 3309790, 84686083535, 83599641822, 0⟩]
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
  | 0 => (baseRank_104_52, tailRank_104_52)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (702250, 123289819, 47259888, 25466458607)
  | _ => (702250, 123289819, 47259888, 25466458607)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_301_104_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 22 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 206, 3, 3011668, 3309790, 35833122916, 35639274962, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_29, tailRank_66_29)
  | _ => (baseRank_66_29, tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176700, 19325755, 7474035, 2484592475)
  | _ => (176700, 19325755, 7474035, 2484592475)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_187_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 210, 3, 3142739, 3309790, 22905119170, 22711387934, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_29, tailRank_66_29)
  | _ => (baseRank_66_29, tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175560, 19112575, 7424380, 2444727815)
  | _ => (175560, 19112575, 7424380, 2444727815)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_186_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 3273810, 3309790, 9948315444, 9754712439, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_29, tailRank_66_29)
  | _ => (baseRank_66_29, tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (174420, 18900535, 7374725, 2405288375)
  | _ => (174420, 18900535, 7374725, 2405288375)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_185_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 5 - 2 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 5 876 1480 ≤ 3309790) : HasBook d 5 2 := by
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

end R5H2

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R6H1

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 27927⟩
  | 1 => ⟨239, 75, 34, 3200000, 472402⟩
  | 2 => ⟨239, 75, 34, 3200000, 472689⟩
  | 3 => ⟨239, 75, 34, 3200000, 472720⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 27927⟩
private def bonds : List AQInterval := [⟨0, 197, 5, 650909, 1133805, 79995311625, 79394502147, 0⟩, ⟨1, 204, 5, 1133806, 1424288, 1339811635, 947264387, 0⟩, ⟨2, 205, 5, 1424289, 1770162, 0, 0, 0⟩, ⟨3, 204, 4, 1770163, 2263308, 38447241490, 38141343065, 0⟩, ⟨4, 202, 2, 2263309, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | 4 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | 4, _ => rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (252229, 33729496, 11286912, 5381897604)
  | 1 => (252229, 33729496, 11286912, 5381897604)
  | 2 => (252229, 33729496, 11286912, 5381897604)
  | 3 => (252229, 33729496, 11286912, 5381897604)
  | 4 => (252229, 33729496, 11286912, 5381897604)
  | _ => (252229, 33729496, 11286912, 5381897604)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_234_69_33.symm
  | 1, _ => groupStats_234_69_33.symm
  | 2, _ => groupStats_234_69_33.symm
  | 3, _ => groupStats_234_69_33.symm
  | 4, _ => groupStats_234_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 5 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 472364⟩
  | 2 => ⟨239, 75, 34, 3200000, 472689⟩
  | 3 => ⟨239, 75, 34, 3200000, 472736⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 781980, 1278855, 28263384327, 27668992841, 0⟩, ⟨1, 209, 5, 1278856, 1567699, 0, 0, 0⟩, ⟨2, 209, 5, 1567700, 1921312, 0, 0, 0⟩, ⟨3, 207, 4, 1921313, 2395058, 16988047364, 16687143199, 0⟩, ⟨0, 203, 2, 2395059, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250971, 33435124, 11229299, 5313014556)
  | 1 => (250971, 33435124, 11229299, 5313014556)
  | 2 => (250971, 33435124, 11229299, 5313014556)
  | 3 => (250971, 33435124, 11229299, 5313014556)
  | _ => (250971, 33435124, 11229299, 5313014556)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_233_69_33.symm
  | 1, _ => groupStats_233_69_33.symm
  | 2, _ => groupStats_233_69_33.symm
  | 3, _ => groupStats_233_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 6 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 314983⟩
  | 2 => ⟨239, 75, 34, 3200000, 472682⟩
  | 3 => ⟨239, 75, 34, 3200000, 472746⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 207, 5, 913051, 1345111, 28196714689, 27602331475, 0⟩, ⟨1, 212, 5, 1345112, 1633179, 0, 0, 0⟩, ⟨2, 211, 5, 1633180, 1978084, 0, 0, 0⟩, ⟨3, 208, 4, 1978085, 2379734, 0, 0, 0⟩, ⟨0, 205, 2, 2379735, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249713, 33142010, 11171686, 5244718994)
  | 1 => (249713, 33142010, 11171686, 5244718994)
  | 2 => (249713, 33142010, 11171686, 5244718994)
  | 3 => (249713, 33142010, 11171686, 5244718994)
  | _ => (249713, 33142010, 11171686, 5244718994)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_232_69_33.symm
  | 1, _ => groupStats_232_69_33.symm
  | 2, _ => groupStats_232_69_33.symm
  | 3, _ => groupStats_232_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 7 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 209996⟩
  | 1 => ⟨239, 75, 34, 3200000, 315223⟩
  | 2 => ⟨239, 75, 34, 3200000, 210263⟩
  | 3 => ⟨239, 75, 34, 3200000, 472757⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 209996⟩
private def bonds : List AQInterval := [⟨0, 209, 5, 1044122, 1486241, 7534511625, 6942691815, 0⟩, ⟨1, 207, 5, 1486242, 1792527, 0, 0, 0⟩, ⟨2, 215, 5, 1792528, 2124323, 0, 0, 0⟩, ⟨3, 211, 4, 2124324, 2533631, 0, 0, 0⟩, ⟨4, 206, 2, 2533632, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | 4 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | 4, _ => rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248455, 32850154, 11114073, 5177008402)
  | 1 => (248455, 32850154, 11114073, 5177008402)
  | 2 => (248455, 32850154, 11114073, 5177008402)
  | 3 => (248455, 32850154, 11114073, 5177008402)
  | 4 => (248455, 32850154, 11114073, 5177008402)
  | _ => (248455, 32850154, 11114073, 5177008402)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_231_69_33.symm
  | 1, _ => groupStats_231_69_33.symm
  | 2, _ => groupStats_231_69_33.symm
  | 3, _ => groupStats_231_69_33.symm
  | 4, _ => groupStats_231_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 8 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93096⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472721⟩
  | _ => ⟨323, 109, 54, 4200000, 93096⟩
private def bonds : List AQInterval := [⟨0, 291, 7, 1175193, 1634598, 0, 0, 0⟩, ⟨1, 211, 4, 1634599, 1952350, 48360800579, 48037430581, 0⟩, ⟨2, 220, 4, 1952351, 2307831, 36210371750, 35877064048, 0⟩, ⟨3, 216, 4, 2307832, 2768747, 0, 0, 0⟩, ⟨1, 208, 2, 2768748, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726206, 132081300, 48479418, 28390742458)
  | 1 => (247197, 32559556, 11056460, 5109880264)
  | 2 => (247197, 32559556, 11056460, 5109880264)
  | 3 => (247197, 32559556, 11056460, 5109880264)
  | _ => (726206, 132081300, 48479418, 28390742458)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_314_103_53.symm
  | 1, _ => groupStats_230_69_33.symm
  | 2, _ => groupStats_230_69_33.symm
  | 3, _ => groupStats_230_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 9 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472707⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 6, 1306264, 1713101, 946973412, 0, 0⟩, ⟨1, 214, 4, 1713102, 2031196, 52815183229, 52484372657, 0⟩, ⟨2, 222, 4, 2031197, 2382430, 12827983229, 12502133569, 0⟩, ⟨3, 218, 4, 2382431, 2847274, 0, 0, 0⟩, ⟨1, 209, 2, 2847275, 3309790, 226620385870, 226427861117, 0⟩]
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
  | 0 => (baseRank_87_42, tailRank_87_42)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_87_42, tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_87_42.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (489555, 81306679, 27645173, 16083247559)
  | 1 => (245939, 32270216, 10998847, 5043332064)
  | 2 => (245939, 32270216, 10998847, 5043332064)
  | 3 => (245939, 32270216, 10998847, 5043332064)
  | _ => (489555, 81306679, 27645173, 16083247559)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_290_87_42.symm
  | 1, _ => groupStats_229_69_33.symm
  | 2, _ => groupStats_229_69_33.symm
  | 3, _ => groupStats_229_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472722⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1437335, 1822621, 41588291355, 40901703675, 0⟩, ⟨1, 217, 4, 1822622, 2114073, 31167188996, 30841353628, 0⟩, ⟨2, 225, 4, 2114074, 2443175, 17503166041, 17169912728, 0⟩, ⟨3, 219, 4, 2443176, 2892425, 0, 0, 0⟩, ⟨2, 210, 2, 2892426, 3309790, 211653988735, 211464458156, 0⟩]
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
  | 0 => (baseRank_82_42, tailRank_82_42)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_82_42, tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_82_42.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (411012, 64269723, 21883463, 11969461035)
  | 1 => (244681, 31982134, 10941234, 4977361286)
  | 2 => (244681, 31982134, 10941234, 4977361286)
  | 3 => (244681, 31982134, 10941234, 4977361286)
  | _ => (411012, 64269723, 21883463, 11969461035)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_273_82_42.symm
  | 1, _ => groupStats_228_69_33.symm
  | 2, _ => groupStats_228_69_33.symm
  | 3, _ => groupStats_228_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 11 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 62232⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472652⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 62232⟩
private def bonds : List AQInterval := [⟨0, 293, 6, 1568406, 1999136, 189860219640, 187865069938, 0⟩, ⟨1, 221, 4, 1999137, 2311201, 11039188996, 10715850758, 0⟩, ⟨1, 226, 4, 2311202, 2679538, 0, 0, 0⟩, ⟨2, 226, 4, 2679539, 3173217, 0, 0, 0⟩, ⟨3, 212, 2, 3173218, 3309790, 199577188735, 199389156434, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (717938, 129493416, 47913060, 27580729254)
  | 1 => (243423, 31695310, 10883621, 4911965414)
  | 2 => (243423, 31695310, 10883621, 4911965414)
  | 3 => (243423, 31695310, 10883621, 4911965414)
  | _ => (717938, 129493416, 47913060, 27580729254)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_311_103_53.symm
  | 1, _ => groupStats_227_69_33.symm
  | 2, _ => groupStats_227_69_33.symm
  | 3, _ => groupStats_227_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 12 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 3950⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472727⟩
  | 3 => ⟨239, 75, 34, 3200000, 472567⟩
  | _ => ⟨239, 75, 34, 3200000, 3950⟩
private def bonds : List AQInterval := [⟨0, 214, 4, 1699477, 2131387, 52079183229, 51748463967, 0⟩, ⟨1, 225, 4, 2131388, 2449449, 16850366041, 16517193716, 0⟩, ⟨2, 219, 4, 2449450, 2853681, 0, 0, 0⟩, ⟨3, 232, 4, 2853682, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242165, 31409744, 10826008, 4847141932)
  | 1 => (242165, 31409744, 10826008, 4847141932)
  | 2 => (242165, 31409744, 10826008, 4847141932)
  | 3 => (242165, 31409744, 10826008, 4847141932)
  | _ => (242165, 31409744, 10826008, 4847141932)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_226_69_33.symm
  | 1, _ => groupStats_226_69_33.symm
  | 2, _ => groupStats_226_69_33.symm
  | 3, _ => groupStats_226_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 472743⟩
  | 2 => ⟨239, 75, 34, 3200000, 472719⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 4, 1830548, 2160725, 33327177480, 32996502285, 0⟩, ⟨0, 226, 4, 2160726, 2466469, 0, 0, 0⟩, ⟨1, 219, 4, 2466470, 2842862, 0, 0, 0⟩, ⟨2, 228, 4, 2842863, 3294264, 0, 0, 0⟩, ⟨0, 234, 3, 3294265, 3309790, 34108176665, 33856481047, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240907, 31125436, 10768395, 4782888324)
  | 1 => (240907, 31125436, 10768395, 4782888324)
  | 2 => (240907, 31125436, 10768395, 4782888324)
  | _ => (240907, 31125436, 10768395, 4782888324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_225_69_33.symm
  | 1, _ => groupStats_225_69_33.symm
  | 2, _ => groupStats_225_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 14 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 93542⟩
  | 2 => ⟨239, 75, 34, 3200000, 472675⟩
  | 3 => ⟨239, 75, 34, 3200000, 472855⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 4, 1961619, 2365286, 24142809300, 23667106035, 0⟩, ⟨1, 228, 4, 2365287, 2704640, 0, 0, 0⟩, ⟨2, 226, 4, 2704641, 3128142, 0, 0, 0⟩, ⟨3, 231, 4, 3128143, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239649, 30842386, 10710782, 4719202074)
  | 1 => (239649, 30842386, 10710782, 4719202074)
  | 2 => (239649, 30842386, 10710782, 4719202074)
  | 3 => (239649, 30842386, 10710782, 4719202074)
  | _ => (239649, 30842386, 10710782, 4719202074)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_224_69_33.symm
  | 1, _ => groupStats_224_69_33.symm
  | 2, _ => groupStats_224_69_33.symm
  | 3, _ => groupStats_224_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 15 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93549⟩
  | 1 => ⟨239, 75, 34, 3200000, 93639⟩
  | 2 => ⟨239, 75, 34, 3200000, 93623⟩
  | 3 => ⟨239, 75, 34, 3200000, 140388⟩
  | _ => ⟨239, 75, 34, 3200000, 93549⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 2092690, 2504359, 4014809300, 3541603165, 0⟩, ⟨1, 219, 4, 2504360, 2818457, 0, 0, 0⟩, ⟨2, 228, 4, 2818458, 3228899, 0, 0, 0⟩, ⟨3, 228, 4, 3228900, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238391, 30560594, 10653169, 4656080666)
  | 1 => (238391, 30560594, 10653169, 4656080666)
  | 2 => (238391, 30560594, 10653169, 4656080666)
  | 3 => (238391, 30560594, 10653169, 4656080666)
  | _ => (238391, 30560594, 10653169, 4656080666)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_223_69_33.symm
  | 1, _ => groupStats_223_69_33.symm
  | 2, _ => groupStats_223_69_33.symm
  | 3, _ => groupStats_223_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 16 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210224⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 2223761, 2620855, 224907148790, 223753959070, 0⟩, ⟨1, 211, 3, 2620856, 2964977, 74629824515, 74392098136, 0⟩, ⟨2, 226, 3, 2964978, 3309790, 61292185260, 61040529342, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (704158, 125235396, 46969130, 26264973514)
  | 1 => (237133, 30280060, 10595556, 4593521584)
  | 2 => (237133, 30280060, 10595556, 4593521584)
  | _ => (704158, 125235396, 46969130, 26264973514)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_306_103_53.symm
  | 1, _ => groupStats_222_69_33.symm
  | 2, _ => groupStats_222_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93198⟩
  | 1 => ⟨239, 75, 34, 3200000, 315149⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 93198⟩
private def bonds : List AQInterval := [⟨0, 298, 5, 2354832, 2789959, 113321683535, 112232535076, 0⟩, ⟨1, 215, 3, 2789960, 3163013, 60556220120, 60318494932, 0⟩, ⟨2, 226, 3, 3163014, 3309790, 38786598255, 38542893453, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (235875, 30000784, 10537943, 4531522312)
  | 2 => (235875, 30000784, 10537943, 4531522312)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_305_103_53.symm
  | 1, _ => groupStats_221_69_33.symm
  | 2, _ => groupStats_221_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 209151⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 209151⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 2485903, 2853472, 130373623276, 129258940174, 0⟩, ⟨1, 217, 3, 2853473, 3225951, 18080722878, 17723948702, 0⟩, ⟨2, 227, 3, 3225952, 3309790, 18473006975, 18235284169, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (234617, 29722766, 10480330, 4470080334)
  | 2 => (234617, 29722766, 10480330, 4470080334)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_304_103_53.symm
  | 1, _ => groupStats_220_69_33.symm
  | 2, _ => groupStats_220_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2616974, 2922740, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2922741, 3275195, 32664442806, 32305859338, 0⟩, ⟨2, 228, 3, 3275196, 3309790, 20517802610, 20278093216, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (233359, 29446006, 10422717, 4409193134)
  | 2 => (233359, 29446006, 10422717, 4409193134)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_303_103_53.symm
  | 1, _ => groupStats_219_69_33.symm
  | 2, _ => groupStats_219_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 20 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2748045, 3127782, 18057134021, 16558671394, 0⟩, ⟨1, 224, 3, 3127783, 3309790, 34409006975, 34169307109, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (232101, 29170504, 10365104, 4348858196)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_302_103_53.symm
  | 1, _ => groupStats_218_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2879116, 3264558, 0, 0, 0⟩, ⟨1, 228, 3, 3264559, 3309790, 20335402610, 20095715845, 0⟩]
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
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (230843, 28896260, 10307491, 4289073004)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_301_103_53.symm
  | 1, _ => groupStats_217_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 22 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 4, 3010187, 3309790, 86305621225, 85668140063, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_42, tailRank_87_42)
  | _ => (baseRank_87_42, tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463841, 74003903, 26158792, 14008899179)
  | _ => (463841, 74003903, 26158792, 14008899179)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_277_87_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3141258, 3309790, 39714593911, 39469049411, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228327, 28351546, 10192265, 4171141794)
  | _ => (228327, 28351546, 10192265, 4171141794)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_215_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3272329, 3309790, 27352985260, 27105539924, 0⟩]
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
  | 0 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227069, 28081076, 10134652, 4112990744)
  | _ => (227069, 28081076, 10134652, 4112990744)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_214_69_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 6 - 1 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 6 876 1480 ≤ 3309790) : HasBook d 6 1 := by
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

end R6H1

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

open Koala7000.Anchor25QCert.UpperLow7040
namespace R6H2

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 41623⟩
  | 1 => ⟨239, 75, 34, 3200000, 472433⟩
  | 2 => ⟨239, 75, 34, 3200000, 472685⟩
  | 3 => ⟨239, 75, 34, 3200000, 472798⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 41623⟩
private def bonds : List AQInterval := [⟨0, 266, 8, 519838, 1017843, 81448159520, 78804189542, 0⟩, ⟨1, 200, 5, 1017844, 1313367, 16136604361, 15739333607, 0⟩, ⟨2, 202, 5, 1313368, 1639243, 0, 0, 0⟩, ⟨3, 190, 3, 1639244, 2379900, 137097050955, 136862071419, 0⟩, ⟨4, 227, 2, 2379901, 3309790, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | 4 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | 4, _ => rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (739986, 136449560, 49423348, 29775508438)
  | 1 => (252681, 33916520, 11290125, 5434008778)
  | 2 => (252681, 33916520, 11290125, 5434008778)
  | 3 => (252681, 33916520, 11290125, 5434008778)
  | 4 => (252681, 33916520, 11290125, 5434008778)
  | _ => (739986, 136449560, 49423348, 29775508438)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_319_103_52.symm
  | 1, _ => groupStats_235_69_32.symm
  | 2, _ => groupStats_235_69_32.symm
  | 3, _ => groupStats_235_69_32.symm
  | 4, _ => groupStats_235_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 4 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93513⟩
  | 1 => ⟨239, 75, 34, 3200000, 472362⟩
  | 2 => ⟨239, 75, 34, 3200000, 472705⟩
  | 3 => ⟨239, 75, 34, 3200000, 472691⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 93513⟩
private def bonds : List AQInterval := [⟨0, 197, 5, 650909, 1133805, 64596911625, 63998012511, 0⟩, ⟨1, 205, 5, 1133806, 1438104, 0, 0, 0⟩, ⟨2, 205, 5, 1438105, 1782365, 0, 0, 0⟩, ⟨3, 205, 4, 1782366, 2291254, 31890435621, 31583020656, 0⟩, ⟨4, 202, 2, 2291255, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | 4 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | 4, _ => rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251427, 33621830, 11232782, 5364756628)
  | 1 => (251427, 33621830, 11232782, 5364756628)
  | 2 => (251427, 33621830, 11232782, 5364756628)
  | 3 => (251427, 33621830, 11232782, 5364756628)
  | 4 => (251427, 33621830, 11232782, 5364756628)
  | _ => (251427, 33621830, 11232782, 5364756628)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_234_69_32.symm
  | 1, _ => groupStats_234_69_32.symm
  | 2, _ => groupStats_234_69_32.symm
  | 3, _ => groupStats_234_69_32.symm
  | 4, _ => groupStats_234_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 5 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 314987⟩
  | 2 => ⟨239, 75, 34, 3200000, 472666⟩
  | 3 => ⟨239, 75, 34, 3200000, 472719⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 781980, 1278855, 13029473762, 12436972234, 0⟩, ⟨1, 210, 5, 1278856, 1582925, 0, 0, 0⟩, ⟨2, 210, 5, 1582926, 1947964, 0, 0, 0⟩, ⟨3, 208, 4, 1947965, 2449641, 10543241490, 10240804905, 0⟩, ⟨0, 203, 2, 2449642, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250173, 33328394, 11175439, 5296092604)
  | 1 => (250173, 33328394, 11175439, 5296092604)
  | 2 => (250173, 33328394, 11175439, 5296092604)
  | 3 => (250173, 33328394, 11175439, 5296092604)
  | _ => (250173, 33328394, 11175439, 5296092604)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_233_69_32.symm
  | 1, _ => groupStats_233_69_32.symm
  | 2, _ => groupStats_233_69_32.symm
  | 3, _ => groupStats_233_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 6 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 210093⟩
  | 2 => ⟨239, 75, 34, 3200000, 472666⟩
  | 3 => ⟨239, 75, 34, 3200000, 472981⟩
  | 4 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 207, 5, 913051, 1345111, 12963016110, 12370522827, 0⟩, ⟨1, 212, 5, 1345112, 1618499, 0, 0, 0⟩, ⟨2, 211, 5, 1618500, 1970014, 0, 0, 0⟩, ⟨3, 213, 5, 1970015, 2364728, 0, 0, 0⟩, ⟨4, 195, 2, 2364729, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | 4 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | 4, _ => rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248919, 33036212, 11118096, 5228014198)
  | 1 => (248919, 33036212, 11118096, 5228014198)
  | 2 => (248919, 33036212, 11118096, 5228014198)
  | 3 => (248919, 33036212, 11118096, 5228014198)
  | 4 => (248919, 33036212, 11118096, 5228014198)
  | _ => (248919, 33036212, 11118096, 5228014198)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_232_69_32.symm
  | 1, _ => groupStats_232_69_32.symm
  | 2, _ => groupStats_232_69_32.symm
  | 3, _ => groupStats_232_69_32.symm
  | 4, _ => groupStats_232_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 7 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 93497⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472709⟩
  | _ => ⟨239, 75, 34, 3200000, 93497⟩
private def bonds : List AQInterval := [⟨0, 210, 5, 1044122, 1507873, 0, 0, 0⟩, ⟨1, 207, 4, 1507874, 1816032, 60136800579, 59811969621, 0⟩, ⟨2, 216, 4, 1816033, 2160891, 21551194780, 21228848645, 0⟩, ⟨3, 213, 4, 2160892, 2606676, 0, 0, 0⟩, ⟨1, 206, 2, 2606677, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (247665, 32745284, 11060753, 5160518902)
  | 1 => (247665, 32745284, 11060753, 5160518902)
  | 2 => (247665, 32745284, 11060753, 5160518902)
  | 3 => (247665, 32745284, 11060753, 5160518902)
  | _ => (247665, 32745284, 11060753, 5160518902)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_231_69_32.symm
  | 1, _ => groupStats_231_69_32.symm
  | 2, _ => groupStats_231_69_32.symm
  | 3, _ => groupStats_231_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 8 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93088⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472701⟩
  | _ => ⟨323, 109, 54, 4200000, 93088⟩
private def bonds : List AQInterval := [⟨0, 292, 7, 1175193, 1642451, 0, 0, 0⟩, ⟨1, 212, 4, 1642452, 1970124, 41522394780, 41197570968, 0⟩, ⟨2, 221, 4, 1970125, 2330491, 3007188996, 2684847228, 0⟩, ⟨3, 217, 4, 2330492, 2806313, 0, 0, 0⟩, ⟨1, 208, 2, 2806314, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726206, 132081300, 48479418, 28390742458)
  | 1 => (246411, 32455610, 11003410, 5093604208)
  | 2 => (246411, 32455610, 11003410, 5093604208)
  | 3 => (246411, 32455610, 11003410, 5093604208)
  | _ => (726206, 132081300, 48479418, 28390742458)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_314_103_52.symm
  | 1, _ => groupStats_230_69_32.symm
  | 2, _ => groupStats_230_69_32.symm
  | 3, _ => groupStats_230_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 9 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 472713⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 6, 1306264, 1641829, 0, 0, 0⟩, ⟨1, 212, 4, 1641830, 1960956, 41439194780, 41114381290, 0⟩, ⟨2, 220, 4, 1960957, 2299695, 27471171750, 27138948255, 0⟩, ⟨3, 216, 4, 2299696, 2727413, 0, 0, 0⟩, ⟨2, 208, 2, 2727414, 3309790, 218834788735, 218644367288, 0⟩]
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
  | 0 => (baseRank_87_41, tailRank_87_41)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_87_41, tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_87_41.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (488565, 81141599, 27560533, 16050666709)
  | 1 => (245157, 32167190, 10946067, 5027267608)
  | 2 => (245157, 32167190, 10946067, 5027267608)
  | 3 => (245157, 32167190, 10946067, 5027267608)
  | _ => (488565, 81141599, 27560533, 16050666709)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_290_87_41.symm
  | 1, _ => groupStats_229_69_32.symm
  | 2, _ => groupStats_229_69_32.symm
  | 3, _ => groupStats_229_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 10 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472700⟩
  | 3 => ⟨239, 75, 34, 3200000, 472914⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1437335, 1822621, 41588291355, 40901703675, 0⟩, ⟨1, 216, 4, 1822622, 2120264, 21375194780, 21052870480, 0⟩, ⟨1, 220, 4, 2120265, 2464103, 0, 0, 0⟩, ⟨2, 220, 4, 2464104, 2927452, 0, 0, 0⟩, ⟨3, 176, 1, 2927453, 3309790, 298550219925, 298441691241, 0⟩]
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
  | 0 => (baseRank_82_41, tailRank_82_41)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_82_41, tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_82_41.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (411012, 64269723, 21883463, 11969461035)
  | 1 => (243903, 31880024, 10888724, 4961506594)
  | 2 => (243903, 31880024, 10888724, 4961506594)
  | 3 => (243903, 31880024, 10888724, 4961506594)
  | _ => (411012, 64269723, 21883463, 11969461035)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_273_82_41.symm
  | 1, _ => groupStats_228_69_32.symm
  | 2, _ => groupStats_228_69_32.symm
  | 3, _ => groupStats_228_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 11 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 62232⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 472321⟩
  | 3 => ⟨239, 75, 34, 3200000, 472649⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 62232⟩
private def bonds : List AQInterval := [⟨0, 293, 6, 1568406, 1999136, 189860219640, 187865069938, 0⟩, ⟨1, 221, 4, 1999137, 2312016, 2751188996, 2428878988, 0⟩, ⟨2, 226, 4, 2312017, 2676255, 0, 0, 0⟩, ⟨3, 226, 4, 2676256, 3167880, 0, 0, 0⟩, ⟨4, 212, 2, 3167881, 3309790, 194757988735, 194570554316, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | 4 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | 4, _ => rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (717938, 129493416, 47913060, 27580729254)
  | 1 => (242649, 31594112, 10831381, 4896318658)
  | 2 => (242649, 31594112, 10831381, 4896318658)
  | 3 => (242649, 31594112, 10831381, 4896318658)
  | 4 => (242649, 31594112, 10831381, 4896318658)
  | _ => (717938, 129493416, 47913060, 27580729254)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_311_103_52.symm
  | 1, _ => groupStats_227_69_32.symm
  | 2, _ => groupStats_227_69_32.symm
  | 3, _ => groupStats_227_69_32.symm
  | 4, _ => groupStats_227_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 876 1480 3309790 (323, 109, 54, 4200000) 12 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 41745⟩
  | 1 => ⟨239, 75, 34, 3200000, 315038⟩
  | 2 => ⟨239, 75, 34, 3200000, 472721⟩
  | 3 => ⟨239, 75, 34, 3200000, 472563⟩
  | _ => ⟨239, 75, 34, 3200000, 41745⟩
private def bonds : List AQInterval := [⟨0, 214, 4, 1699477, 2131387, 43599183229, 43269516017, 0⟩, ⟨1, 220, 4, 2131388, 2442682, 1195994780, 876173962, 0⟩, ⟨2, 219, 4, 2442683, 2848970, 0, 0, 0⟩, ⟨3, 232, 4, 2848971, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241395, 31309454, 10774038, 4831701292)
  | 1 => (241395, 31309454, 10774038, 4831701292)
  | 2 => (241395, 31309454, 10774038, 4831701292)
  | 3 => (241395, 31309454, 10774038, 4831701292)
  | _ => (241395, 31309454, 10774038, 4831701292)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_226_69_32.symm
  | 1, _ => groupStats_226_69_32.symm
  | 2, _ => groupStats_226_69_32.symm
  | 3, _ => groupStats_226_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 13 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 210104⟩
  | 2 => ⟨239, 75, 34, 3200000, 472713⟩
  | 3 => ⟨239, 75, 34, 3200000, 93593⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 1830548, 2201641, 27461566041, 27127077264, 0⟩, ⟨1, 223, 4, 2201642, 2522971, 0, 0, 0⟩, ⟨2, 221, 4, 2522972, 2921672, 0, 0, 0⟩, ⟨3, 234, 4, 2921673, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240141, 31026050, 10716695, 4767651988)
  | 1 => (240141, 31026050, 10716695, 4767651988)
  | 2 => (240141, 31026050, 10716695, 4767651988)
  | 3 => (240141, 31026050, 10716695, 4767651988)
  | _ => (240141, 31026050, 10716695, 4767651988)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_225_69_32.symm
  | 1, _ => groupStats_225_69_32.symm
  | 2, _ => groupStats_225_69_32.symm
  | 3, _ => groupStats_225_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 14 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 18729⟩
  | 2 => ⟨239, 75, 34, 3200000, 210252⟩
  | 3 => ⟨239, 75, 34, 3200000, 140325⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 226, 4, 1961619, 2374296, 11950809300, 11476618605, 0⟩, ⟨1, 228, 4, 2374297, 2705649, 0, 0, 0⟩, ⟨2, 226, 4, 2705650, 3129511, 0, 0, 0⟩, ⟨3, 231, 4, 3129512, 3309790, 0, 0, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238887, 30743900, 10659352, 4704168238)
  | 1 => (238887, 30743900, 10659352, 4704168238)
  | 2 => (238887, 30743900, 10659352, 4704168238)
  | 3 => (238887, 30743900, 10659352, 4704168238)
  | _ => (238887, 30743900, 10659352, 4704168238)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_224_69_32.symm
  | 1, _ => groupStats_224_69_32.symm
  | 2, _ => groupStats_224_69_32.symm
  | 3, _ => groupStats_224_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 15 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2737⟩
  | 1 => ⟨239, 75, 34, 3200000, 210257⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 2737⟩
private def bonds : List AQInterval := [⟨0, 223, 4, 2092690, 2492842, 0, 0, 0⟩, ⟨1, 207, 3, 2492843, 2810932, 82620228915, 82383258027, 0⟩, ⟨2, 216, 3, 2810933, 3228899, 0, 0, 0⟩, ⟨3, 228, 3, 3228900, 3309790, 14492202610, 14253240767, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237633, 30463004, 10602009, 4641247534)
  | 1 => (237633, 30463004, 10602009, 4641247534)
  | 2 => (237633, 30463004, 10602009, 4641247534)
  | 3 => (237633, 30463004, 10602009, 4641247534)
  | _ => (237633, 30463004, 10602009, 4641247534)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_223_69_32.symm
  | 1, _ => groupStats_223_69_32.symm
  | 2, _ => groupStats_223_69_32.symm
  | 3, _ => groupStats_223_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 876 1480 3309790 (323, 109, 54, 4200000) 16 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 315187⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 2223761, 2636715, 224907148790, 223753959070, 0⟩, ⟨1, 211, 3, 2636716, 2995210, 68537024515, 68300054024, 0⟩, ⟨2, 227, 3, 2995211, 3309790, 56943380955, 56690555475, 0⟩]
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
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (704158, 125235396, 46969130, 26264973514)
  | 1 => (236379, 30183362, 10544666, 4578887368)
  | 2 => (236379, 30183362, 10544666, 4578887368)
  | _ => (704158, 125235396, 46969130, 26264973514)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_306_103_52.symm
  | 1, _ => groupStats_222_69_32.symm
  | 2, _ => groupStats_222_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 17 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 93198⟩
  | 1 => ⟨239, 75, 34, 3200000, 472567⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 93198⟩
private def bonds : List AQInterval := [⟨0, 298, 5, 2354832, 2790069, 113321683535, 112232535076, 0⟩, ⟨1, 215, 3, 2790070, 3163013, 54463420120, 54226450820, 0⟩, ⟨2, 226, 3, 3163014, 3309790, 32540198255, 32297268397, 0⟩]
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
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (235125, 29904974, 10487323, 4517085232)
  | 2 => (235125, 29904974, 10487323, 4517085232)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_305_103_52.symm
  | 1, _ => groupStats_221_69_32.symm
  | 2, _ => groupStats_221_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 18 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 139601⟩
  | 1 => ⟨239, 75, 34, 3200000, 210203⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 139601⟩
private def bonds : List AQInterval := [⟨0, 300, 5, 2485903, 2788356, 121284853339, 120182964356, 0⟩, ⟨1, 215, 3, 2788357, 3147746, 54444220120, 54207253202, 0⟩, ⟨2, 225, 3, 3147747, 3309790, 30425002610, 30184064104, 0⟩]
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
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (233871, 29627840, 10429980, 4455838618)
  | 2 => (233871, 29627840, 10429980, 4455838618)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_304_103_52.symm
  | 1, _ => groupStats_220_69_32.symm
  | 2, _ => groupStats_220_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 19 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2616974, 2922740, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2922741, 3275195, 23474155570, 23116712272, 0⟩, ⟨2, 228, 3, 3275196, 3309790, 14373802610, 14134855456, 0⟩]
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
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (232617, 29351960, 10372637, 4395145018)
  | 2 => (232617, 29351960, 10372637, 4395145018)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_303_103_52.symm
  | 1, _ => groupStats_219_69_32.symm
  | 2, _ => groupStats_219_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 876 1480 3309790 (323, 109, 54, 4200000) 20 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2748045, 3127782, 18057134021, 16558671394, 0⟩, ⟨1, 224, 3, 3127783, 3309790, 28265006975, 28026069349, 0⟩]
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
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (231363, 29077334, 10315294, 4335001924)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_302_103_52.symm
  | 1, _ => groupStats_218_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 21 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2879116, 3264558, 0, 0, 0⟩, ⟨1, 228, 3, 3264559, 3309790, 14191402610, 13952478085, 0⟩]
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
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (230109, 28803962, 10257951, 4275406828)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_301_103_52.symm
  | 1, _ => groupStats_217_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 876 1480 3309790 (323, 109, 54, 4200000) 22 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 4, 3010187, 3309790, 139786972583, 139044145486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_45, tailRank_94_45)
  | _ => (baseRank_94_45, tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_94_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (542800, 88848425, 33013510, 17166451925)
  | _ => (542800, 88848425, 33013510, 17166451925)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_282_94_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 23 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3141258, 3309790, 33416993911, 33172230707, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227601, 28260980, 10143265, 4157850598)
  | _ => (227601, 28260980, 10143265, 4157850598)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_215_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 24 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3272329, 3309790, 21004185260, 20757527572, 0⟩]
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
  | 0 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226347, 27991370, 10085922, 4099884448)
  | _ => (226347, 27991370, 10085922, 4099884448)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_214_69_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 876 1480 3309790 (323, 109, 54, 4200000) 25 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

theorem choose (d : Nat) (hd : 6 - 2 ≤ d) (hdHi : d ≤ 25)
    (hLive : lamStartExact d 6 876 1480 ≤ 3309790) : HasBook d 6 2 := by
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

end R6H2

end Koala7000.Anchor25QCert.MidLow7040

end BundlePiece7
