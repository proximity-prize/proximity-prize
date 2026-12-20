import ProximityPrize.SubmissionLower.FirstRated7040EarlyCache
import ProximityPrize.SubmissionLower.FirstRated7040EarlyCore

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.Early7040

namespace R2H1

namespace p1
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 105491⟩
  | 1 => ⟨239, 75, 34, 3200000, 799342⟩
  | 2 => ⟨239, 75, 34, 3200000, 799598⟩
  | 3 => ⟨239, 75, 34, 3200000, 800067⟩
  | _ => ⟨239, 75, 34, 3200000, 105491⟩
private def bonds : List AQInterval := [⟨0, 191, 17, 131944, 267171, 66090939525, 64073730915, 0⟩, ⟨1, 199, 17, 267172, 371472, 6639790839, 5285529750, 0⟩, ⟨2, 201, 15, 371473, 462378, 0, 0, 1⟩, ⟨3, 163, 0, 462379, 1892681, 0, 0, 1⟩]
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
  | 0 => (282285, 38578950, 13306410, 6270302610)
  | 1 => (282285, 38578950, 13306410, 6270302610)
  | 2 => (282285, 38578950, 13306410, 6270302610)
  | 3 => (282285, 38578950, 13306410, 6270302610)
  | _ => (282285, 38578950, 13306410, 6270302610)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 1) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_238_73_33.symm
  | 1, _ => groupStats_238_73_33.symm
  | 2, _ => groupStats_238_73_33.symm
  | 3, _ => groupStats_238_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 1 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 1 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 237024⟩
  | 1 => ⟨239, 75, 34, 3200000, 533257⟩
  | 2 => ⟨239, 75, 34, 3200000, 800077⟩
  | 3 => ⟨239, 75, 34, 3200000, 237573⟩
  | 4 => ⟨239, 75, 34, 3200000, 801663⟩
  | 5 => ⟨239, 75, 34, 3200000, 802259⟩
  | _ => ⟨239, 75, 34, 3200000, 237024⟩
private def bonds : List AQInterval := [⟨0, 199, 16, 263015, 370483, 39505637200, 37609903841, 0⟩, ⟨1, 199, 15, 370484, 423773, 0, 0, 1⟩, ⟨2, 196, 14, 423774, 513133, 0, 0, 1⟩, ⟨3, 177, 10, 513134, 615727, 0, 0, 1⟩, ⟨4, 174, 10, 615728, 739006, 84264100600, 83658384599, 0⟩, ⟨5, 135, 1, 739007, 1892681, 0, 0, 0⟩]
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
  | 0 => (280891, 38247178, 13239073, 6191340874)
  | 1 => (280891, 38247178, 13239073, 6191340874)
  | 2 => (280891, 38247178, 13239073, 6191340874)
  | 3 => (280891, 38247178, 13239073, 6191340874)
  | 4 => (280891, 38247178, 13239073, 6191340874)
  | 5 => (280891, 38247178, 13239073, 6191340874)
  | _ => (280891, 38247178, 13239073, 6191340874)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_237_73_33.symm
  | 1, _ => groupStats_237_73_33.symm
  | 2, _ => groupStats_237_73_33.symm
  | 3, _ => groupStats_237_73_33.symm
  | 4, _ => groupStats_237_73_33.symm
  | 5, _ => groupStats_237_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 2 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2380⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | 2 => ⟨239, 75, 34, 3200000, 800240⟩
  | 3 => ⟨239, 75, 34, 3200000, 801728⟩
  | 4 => ⟨239, 75, 34, 3200000, 801709⟩
  | 5 => ⟨239, 75, 34, 3200000, 801977⟩
  | _ => ⟨239, 75, 34, 3200000, 2380⟩
private def bonds : List AQInterval := [⟨0, 217, 15, 394086, 507080, 10995262720, 9748398071, 0⟩, ⟨1, 220, 15, 507081, 578256, 0, 0, 1⟩, ⟨2, 196, 11, 578257, 650707, 81338851515, 80555211627, 0⟩, ⟨3, 175, 10, 650708, 737333, 86292885900, 85681082301, 0⟩, ⟨4, 176, 9, 737334, 869058, 67662696845, 67136949745, 0⟩, ⟨5, 135, 0, 869059, 1892681, 421545600000, 421493301999, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 3 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1520⟩
  | 1 => ⟨239, 75, 34, 3200000, 31503⟩
  | 2 => ⟨239, 75, 34, 3200000, 2314⟩
  | 3 => ⟨239, 75, 34, 3200000, 800351⟩
  | 4 => ⟨239, 75, 34, 3200000, 801669⟩
  | 5 => ⟨239, 75, 34, 3200000, 802105⟩
  | _ => ⟨239, 75, 34, 3200000, 1520⟩
private def bonds : List AQInterval := [⟨0, 219, 14, 525157, 581007, 0, 0, 1⟩, ⟨1, 214, 14, 581008, 659738, 0, 0, 2⟩, ⟨2, 220, 12, 659739, 767522, 0, 0, 2⟩, ⟨3, 206, 11, 767523, 884918, 26023667685, 25253309829, 0⟩, ⟨4, 184, 9, 884919, 1050795, 85838591005, 85268570465, 0⟩, ⟨5, 139, 1, 1050796, 1892681, 366851058145, 366749229233, 0⟩]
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
  | 0 => (278103, 37587816, 13104399, 6035401064)
  | 1 => (278103, 37587816, 13104399, 6035401064)
  | 2 => (278103, 37587816, 13104399, 6035401064)
  | 3 => (278103, 37587816, 13104399, 6035401064)
  | 4 => (278103, 37587816, 13104399, 6035401064)
  | 5 => (278103, 37587816, 13104399, 6035401064)
  | _ => (278103, 37587816, 13104399, 6035401064)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_235_73_33.symm
  | 1, _ => groupStats_235_73_33.symm
  | 2, _ => groupStats_235_73_33.symm
  | 3, _ => groupStats_235_73_33.symm
  | 4, _ => groupStats_235_73_33.symm
  | 5, _ => groupStats_235_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 4 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 105501⟩
  | 1 => ⟨239, 75, 34, 3200000, 105550⟩
  | 2 => ⟨239, 75, 34, 3200000, 799963⟩
  | 3 => ⟨239, 75, 34, 3200000, 801713⟩
  | 4 => ⟨239, 75, 34, 3200000, 801659⟩
  | 5 => ⟨239, 75, 34, 3200000, 802324⟩
  | _ => ⟨239, 75, 34, 3200000, 105501⟩
private def bonds : List AQInterval := [⟨0, 225, 13, 656228, 772453, 0, 0, 2⟩, ⟨1, 228, 13, 772454, 832031, 0, 0, 0⟩, ⟨2, 211, 10, 832032, 917635, 90058903766, 89294925700, 0⟩, ⟨3, 185, 9, 917636, 1059305, 23054696845, 22534483925, 0⟩, ⟨4, 187, 8, 1059306, 1268478, 85947553440, 85442006097, 0⟩, ⟨5, 137, 1, 1268479, 1892681, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 5 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2405⟩
  | 1 => ⟨239, 75, 34, 3200000, 533421⟩
  | 2 => ⟨239, 75, 34, 3200000, 801587⟩
  | 3 => ⟨239, 75, 34, 3200000, 801551⟩
  | 4 => ⟨239, 75, 34, 3200000, 802097⟩
  | _ => ⟨239, 75, 34, 3200000, 2405⟩
private def bonds : List AQInterval := [⟨0, 235, 12, 787299, 904845, 18835864465, 17826919931, 0⟩, ⟨1, 225, 12, 904846, 1000269, 0, 0, 0⟩, ⟨2, 191, 9, 1000270, 1158204, 36686617465, 36133199465, 0⟩, ⟨3, 193, 8, 1158205, 1388671, 40769976960, 40279371903, 0⟩, ⟨4, 141, 1, 1388672, 1892681, 349007858145, 348908242905, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 5 book 349 875 1892681 (323, 109, 54, 4200000) 6 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 105508⟩
  | 1 => ⟨239, 75, 34, 3200000, 70438⟩
  | 2 => ⟨239, 75, 34, 3200000, 801546⟩
  | 3 => ⟨239, 75, 34, 3200000, 801538⟩
  | 4 => ⟨239, 75, 34, 3200000, 801145⟩
  | _ => ⟨239, 75, 34, 3200000, 105508⟩
private def bonds : List AQInterval := [⟨0, 233, 11, 918370, 1019778, 1053809741, 184145908, 0⟩, ⟨1, 240, 11, 1019779, 1156481, 13332099058, 12416970785, 0⟩, ⟨2, 193, 8, 1156482, 1370146, 40769976960, 40279371903, 0⟩, ⟨3, 195, 7, 1370147, 1683570, 59048514405, 58610207349, 0⟩, ⟨4, 166, 2, 1683571, 1892681, 0, 0, 0⟩]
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
  | 0 => (273921, 36609228, 12902388, 5806408684)
  | 1 => (273921, 36609228, 12902388, 5806408684)
  | 2 => (273921, 36609228, 12902388, 5806408684)
  | 3 => (273921, 36609228, 12902388, 5806408684)
  | 4 => (273921, 36609228, 12902388, 5806408684)
  | _ => (273921, 36609228, 12902388, 5806408684)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_232_73_33.symm
  | 1, _ => groupStats_232_73_33.symm
  | 2, _ => groupStats_232_73_33.symm
  | 3, _ => groupStats_232_73_33.symm
  | 4, _ => groupStats_232_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 349 875 1892681 (323, 109, 54, 4200000) 7 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 70473⟩
  | 1 => ⟨239, 75, 34, 3200000, 105542⟩
  | 2 => ⟨239, 75, 34, 3200000, 801543⟩
  | 3 => ⟨239, 75, 34, 3200000, 801639⟩
  | 4 => ⟨239, 75, 34, 3200000, 802234⟩
  | _ => ⟨239, 75, 34, 3200000, 70473⟩
private def bonds : List AQInterval := [⟨0, 236, 11, 1049441, 1077562, 0, 0, 0⟩, ⟨1, 233, 10, 1077563, 1222669, 0, 0, 0⟩, ⟨2, 196, 8, 1222670, 1433783, 48315541680, 47809994337, 0⟩, ⟨3, 188, 6, 1433784, 1747743, 65967118000, 65608779845, 0⟩, ⟨4, 141, 1, 1747744, 1892681, 322729461085, 322634273189, 0⟩]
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
  | 0 => (272527, 36285820, 12835051, 5731378028)
  | 1 => (272527, 36285820, 12835051, 5731378028)
  | 2 => (272527, 36285820, 12835051, 5731378028)
  | 3 => (272527, 36285820, 12835051, 5731378028)
  | 4 => (272527, 36285820, 12835051, 5731378028)
  | _ => (272527, 36285820, 12835051, 5731378028)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_231_73_33.symm
  | 1, _ => groupStats_231_73_33.symm
  | 2, _ => groupStats_231_73_33.symm
  | 3, _ => groupStats_231_73_33.symm
  | 4, _ => groupStats_231_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 349 875 1892681 (323, 109, 54, 4200000) 8 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 237134⟩
  | 1 => ⟨239, 75, 34, 3200000, 237209⟩
  | 2 => ⟨239, 75, 34, 3200000, 801532⟩
  | 3 => ⟨239, 75, 34, 3200000, 801520⟩
  | _ => ⟨239, 75, 34, 3200000, 237134⟩
private def bonds : List AQInterval := [⟨0, 236, 10, 1180512, 1225882, 1498830644, 716810119, 0⟩, ⟨1, 228, 9, 1225883, 1367723, 55393447256, 54690735421, 0⟩, ⟨2, 195, 7, 1367724, 1620210, 59048514405, 58610207349, 0⟩, ⟨3, 196, 6, 1620211, 1892681, 40744700360, 40382488279, 0⟩]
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
  | 0 => (271133, 35963806, 12767714, 5656992794)
  | 1 => (271133, 35963806, 12767714, 5656992794)
  | 2 => (271133, 35963806, 12767714, 5656992794)
  | 3 => (271133, 35963806, 12767714, 5656992794)
  | _ => (271133, 35963806, 12767714, 5656992794)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_230_73_33.symm
  | 1, _ => groupStats_230_73_33.symm
  | 2, _ => groupStats_230_73_33.symm
  | 3, _ => groupStats_230_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 158193⟩
  | 1 => ⟨239, 75, 34, 3200000, 801432⟩
  | 2 => ⟨239, 75, 34, 3200000, 801765⟩
  | _ => ⟨239, 75, 34, 3200000, 158193⟩
private def bonds : List AQInterval := [⟨0, 236, 9, 1311583, 1534782, 8583860414, 7892179621, 0⟩, ⟨1, 203, 7, 1534783, 1830260, 26120504115, 25682197059, 0⟩, ⟨2, 179, 4, 1830261, 1892681, 136911412000, 136660990355, 0⟩]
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
  | 0 => (269739, 35643186, 12700377, 5583250194)
  | 1 => (269739, 35643186, 12700377, 5583250194)
  | 2 => (269739, 35643186, 12700377, 5583250194)
  | _ => (269739, 35643186, 12700377, 5583250194)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_229_73_33.symm
  | 1, _ => groupStats_229_73_33.symm
  | 2, _ => groupStats_229_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 70473⟩
  | 1 => ⟨239, 75, 34, 3200000, 801455⟩
  | _ => ⟨239, 75, 34, 3200000, 70473⟩
private def bonds : List AQInterval := [⟨0, 244, 9, 1442654, 1741198, 0, 0, 0⟩, ⟨1, 201, 6, 1741199, 1892681, 55752656260, 55371074549, 0⟩]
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
  | 0 => (268345, 35323960, 12633040, 5510147440)
  | 1 => (268345, 35323960, 12633040, 5510147440)
  | _ => (268345, 35323960, 12633040, 5510147440)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_228_73_33.symm
  | 1, _ => groupStats_228_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 349 875 1892681 (323, 109, 54, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 800566⟩
  | 2 => ⟨239, 75, 34, 3200000, 800684⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 8, 1573725, 1670643, 43985307525, 43034434502, 0⟩, ⟨1, 221, 7, 1670644, 1821622, 20776390925, 20293810429, 0⟩, ⟨2, 215, 6, 1821623, 1892681, 48539785700, 48131086507, 0⟩]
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
  | 0 => (266951, 35006128, 12565703, 5437681744)
  | 1 => (266951, 35006128, 12565703, 5437681744)
  | 2 => (266951, 35006128, 12565703, 5437681744)
  | _ => (266951, 35006128, 12565703, 5437681744)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_227_73_33.symm
  | 1, _ => groupStats_227_73_33.symm
  | 2, _ => groupStats_227_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 12 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 105600⟩
  | 1 => ⟨239, 75, 34, 3200000, 800592⟩
  | _ => ⟨239, 75, 34, 3200000, 105600⟩
private def bonds : List AQInterval := [⟨0, 233, 7, 1704796, 1870991, 53665867484, 53130200545, 0⟩, ⟨1, 218, 6, 1870992, 1892681, 57544559240, 57124238269, 0⟩]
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
  | 0 => (265557, 34689690, 12498366, 5365850318)
  | 1 => (265557, 34689690, 12498366, 5365850318)
  | _ => (265557, 34689690, 12498366, 5365850318)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_226_73_33.symm
  | 1, _ => groupStats_226_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 349 875 1892681 (323, 109, 54, 4200000) 13 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 795612⟩
  | _ => ⟨323, 109, 54, 4200000, 795612⟩
private def bonds : List AQInterval := [⟨0, 332, 10, 1835867, 1892681, 51432073469, 49312578603, 0⟩]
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
  | 0 => (baseRank_107_53, tailRank_107_53)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761805, 137342205, 52745220, 29125255005)
  | _ => (761805, 137342205, 52745220, 29125255005)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_309_107_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 349 875 1892681 (323, 109, 54, 4200000) 14 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

theorem choose (d : Nat) (hd : 2 - 1 ≤ d) (hdHi : d ≤ 14)
    (hLive : lamStartExact d 2 349 875 ≤ 1892681) : HasBook d 2 1 := by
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
  | _ + 15 => omega

end R2H1

end Koala7000.Anchor25QCert.Early7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.Early7040

namespace R3H1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 158034⟩
  | 1 => ⟨239, 75, 34, 3200000, 799464⟩
  | 2 => ⟨239, 75, 34, 3200000, 801643⟩
  | 3 => ⟨239, 75, 34, 3200000, 802330⟩
  | _ => ⟨239, 75, 34, 3200000, 158034⟩
private def bonds : List AQInterval := [⟨0, 198, 11, 262139, 539939, 71084725575, 69775959495, 0⟩, ⟨1, 202, 10, 539940, 718835, 12718089105, 11957885715, 0⟩, ⟨2, 168, 7, 718836, 925206, 83406976145, 82990157905, 0⟩, ⟨3, 135, 1, 925207, 1892681, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 2 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 105416⟩
  | 1 => ⟨239, 75, 34, 3200000, 800046⟩
  | 2 => ⟨239, 75, 34, 3200000, 801604⟩
  | 3 => ⟨239, 75, 34, 3200000, 801852⟩
  | _ => ⟨239, 75, 34, 3200000, 105416⟩
private def bonds : List AQInterval := [⟨0, 211, 11, 393210, 650424, 18860725575, 17558438535, 0⟩, ⟨1, 196, 9, 650425, 806392, 63982313196, 63304713993, 0⟩, ⟨2, 172, 7, 806393, 999984, 90958934985, 90524839305, 0⟩, ⟨3, 148, 2, 999985, 1892681, 312575706000, 312420209040, 0⟩]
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
  | 0 => (273360, 37020900, 12723735, 5965298300)
  | 1 => (273360, 37020900, 12723735, 5965298300)
  | 2 => (273360, 37020900, 12723735, 5965298300)
  | 3 => (273360, 37020900, 12723735, 5965298300)
  | _ => (273360, 37020900, 12723735, 5965298300)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_236_72_33.symm
  | 1, _ => groupStats_236_72_33.symm
  | 2, _ => groupStats_236_72_33.symm
  | 3, _ => groupStats_236_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 3 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 70448⟩
  | 1 => ⟨239, 75, 34, 3200000, 800076⟩
  | 2 => ⟨239, 75, 34, 3200000, 801682⟩
  | 3 => ⟨239, 75, 34, 3200000, 801642⟩
  | 4 => ⟨239, 75, 34, 3200000, 802400⟩
  | _ => ⟨239, 75, 34, 3200000, 70448⟩
private def bonds : List AQInterval := [⟨0, 205, 10, 524281, 738623, 48797023250, 47609199250, 0⟩, ⟨1, 200, 9, 738624, 886834, 14478379325, 13833174925, 0⟩, ⟨2, 174, 7, 886835, 1046833, 94734914405, 94292180005, 0⟩, ⟨3, 175, 6, 1046834, 1289577, 113343073900, 112961350460, 0⟩, ⟨4, 136, 1, 1289578, 1892681, 0, 0, 0⟩]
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
  | 0 => (272000, 36699940, 12658880, 5889551740)
  | 1 => (272000, 36699940, 12658880, 5889551740)
  | 2 => (272000, 36699940, 12658880, 5889551740)
  | 3 => (272000, 36699940, 12658880, 5889551740)
  | 4 => (272000, 36699940, 12658880, 5889551740)
  | _ => (272000, 36699940, 12658880, 5889551740)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_235_72_33.symm
  | 1, _ => groupStats_235_72_33.symm
  | 2, _ => groupStats_235_72_33.symm
  | 3, _ => groupStats_235_72_33.symm
  | 4, _ => groupStats_235_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 349 875 1892681 (323, 109, 54, 4200000) 4 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 47083⟩
  | 1 => ⟨239, 75, 34, 3200000, 158285⟩
  | 2 => ⟨239, 75, 34, 3200000, 799688⟩
  | 3 => ⟨239, 75, 34, 3200000, 801727⟩
  | 4 => ⟨239, 75, 34, 3200000, 801674⟩
  | 5 => ⟨239, 75, 34, 3200000, 802402⟩
  | _ => ⟨239, 75, 34, 3200000, 47083⟩
private def bonds : List AQInterval := [⟨0, 209, 10, 655352, 770624, 925023250, 0, 0⟩, ⟨1, 202, 9, 770625, 903902, 16849552866, 16193550066, 0⟩, ⟨2, 214, 9, 903903, 1024569, 0, 0, 0⟩, ⟨3, 173, 6, 1024570, 1210378, 108863091540, 108488926980, 0⟩, ⟨4, 180, 6, 1210379, 1472963, 80639082720, 80264918160, 0⟩, ⟨5, 137, 1, 1472964, 1892681, 0, 0, 0⟩]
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
  | 0 => (270640, 36380340, 12594025, 5814445740)
  | 1 => (270640, 36380340, 12594025, 5814445740)
  | 2 => (270640, 36380340, 12594025, 5814445740)
  | 3 => (270640, 36380340, 12594025, 5814445740)
  | 4 => (270640, 36380340, 12594025, 5814445740)
  | 5 => (270640, 36380340, 12594025, 5814445740)
  | _ => (270640, 36380340, 12594025, 5814445740)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_234_72_33.symm
  | 1, _ => groupStats_234_72_33.symm
  | 2, _ => groupStats_234_72_33.symm
  | 3, _ => groupStats_234_72_33.symm
  | 4, _ => groupStats_234_72_33.symm
  | 5, _ => groupStats_234_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 2333⟩
  | 3 => ⟨239, 75, 34, 3200000, 355643⟩
  | 4 => ⟨239, 75, 34, 3200000, 799674⟩
  | 5 => ⟨239, 75, 34, 3200000, 800434⟩
  | 6 => ⟨239, 75, 34, 3200000, 801667⟩
  | 7 => ⟨239, 75, 34, 3200000, 801750⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 9, 786423, 854070, 39262117326, 38509824558, 0⟩, ⟨1, 220, 9, 854071, 902563, 39262117326, 38509824558, 0⟩, ⟨2, 221, 9, 902564, 918326, 0, 0, 0⟩, ⟨3, 213, 9, 918327, 979471, 0, 0, 0⟩, ⟨4, 218, 9, 979472, 1083991, 0, 0, 0⟩, ⟨5, 200, 7, 1083992, 1237018, 47758790925, 47272862925, 0⟩, ⟨6, 181, 6, 1237019, 1472697, 82879073900, 82501129900, 0⟩, ⟨7, 163, 3, 1472698, 1892681, 209391556795, 209189626715, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 8 book 349 875 1892681 (323, 109, 54, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 8)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 3 1 :=
  ⟨8, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 158075⟩
  | 1 => ⟨239, 75, 34, 3200000, 158156⟩
  | 2 => ⟨239, 75, 34, 3200000, 14179⟩
  | 3 => ⟨239, 75, 34, 3200000, 801589⟩
  | 4 => ⟨239, 75, 34, 3200000, 801919⟩
  | _ => ⟨239, 75, 34, 3200000, 158075⟩
private def bonds : List AQInterval := [⟨0, 225, 9, 917494, 1077768, 0, 0, 0⟩, ⟨1, 227, 9, 1077769, 1198815, 0, 0, 0⟩, ⟨2, 205, 6, 1198816, 1352265, 136693262241, 136224613269, 0⟩, ⟨3, 186, 6, 1352266, 1624805, 50175082720, 49804697600, 0⟩, ⟨4, 154, 2, 1624806, 1892681, 253055711880, 252909933480, 0⟩]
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
  | 0 => (267920, 35745220, 12464315, 5666144540)
  | 1 => (267920, 35745220, 12464315, 5666144540)
  | 2 => (267920, 35745220, 12464315, 5666144540)
  | 3 => (267920, 35745220, 12464315, 5666144540)
  | 4 => (267920, 35745220, 12464315, 5666144540)
  | _ => (267920, 35745220, 12464315, 5666144540)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_232_72_33.symm
  | 1, _ => groupStats_232_72_33.symm
  | 2, _ => groupStats_232_72_33.symm
  | 3, _ => groupStats_232_72_33.symm
  | 4, _ => groupStats_232_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 349 875 1892681 (323, 109, 54, 4200000) 7 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1520⟩
  | 1 => ⟨239, 75, 34, 3200000, 2410⟩
  | 2 => ⟨239, 75, 34, 3200000, 105839⟩
  | 3 => ⟨239, 75, 34, 3200000, 801701⟩
  | 4 => ⟨239, 75, 34, 3200000, 802079⟩
  | _ => ⟨323, 109, 54, 4200000, 1520⟩
private def bonds : List AQInterval := [⟨0, 305, 11, 1048565, 1157055, 285464739728, 281812883630, 0⟩, ⟨1, 230, 8, 1157056, 1320355, 21540743583, 20880473430, 0⟩, ⟨2, 184, 6, 1320356, 1537866, 45695100360, 45332274120, 0⟩, ⟨3, 182, 5, 1537867, 1877795, 82895246625, 82585872465, 0⟩, ⟨4, 144, 1, 1877796, 1892681, 307663858145, 307569372145, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 5 book 349 875 1892681 (323, 109, 54, 4200000) 8 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 158133⟩
  | 2 => ⟨239, 75, 34, 3200000, 355679⟩
  | 3 => ⟨239, 75, 34, 3200000, 801632⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 8, 1179636, 1286476, 17277618600, 16330059000, 0⟩, ⟨1, 232, 8, 1286477, 1413196, 0, 0, 0⟩, ⟨2, 213, 6, 1413197, 1644870, 110741244646, 110268830129, 0⟩, ⟨3, 186, 5, 1644871, 1892681, 54191253975, 53888358855, 0⟩]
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
  | 0 => (265200, 35115540, 12334605, 5520372940)
  | 1 => (265200, 35115540, 12334605, 5520372940)
  | 2 => (265200, 35115540, 12334605, 5520372940)
  | 3 => (265200, 35115540, 12334605, 5520372940)
  | _ => (265200, 35115540, 12334605, 5520372940)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_230_72_33.symm
  | 1, _ => groupStats_230_72_33.symm
  | 2, _ => groupStats_230_72_33.symm
  | 3, _ => groupStats_230_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 9 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 353713⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 158265⟩
  | 3 => ⟨239, 75, 34, 3200000, 801652⟩
  | _ => ⟨323, 109, 54, 4200000, 353713⟩
private def bonds : List AQInterval := [⟨0, 307, 10, 1310707, 1405323, 144986921955, 142798432856, 0⟩, ⟨1, 231, 7, 1405324, 1469594, 57953745614, 57369164305, 0⟩, ⟨2, 214, 6, 1469595, 1655419, 68994088681, 68544335321, 0⟩, ⟨3, 186, 5, 1655420, 1892681, 54191253975, 53888358855, 0⟩]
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
  | 0 => (761076, 138568563, 52241517, 29733672699)
  | 1 => (263840, 34802740, 12269750, 5448428940)
  | 2 => (263840, 34802740, 12269750, 5448428940)
  | 3 => (263840, 34802740, 12269750, 5448428940)
  | _ => (761076, 138568563, 52241517, 29733672699)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_313_106_53.symm
  | 1, _ => groupStats_229_72_33.symm
  | 2, _ => groupStats_229_72_33.symm
  | 3, _ => groupStats_229_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14165⟩
  | 1 => ⟨239, 75, 34, 3200000, 105514⟩
  | _ => ⟨239, 75, 34, 3200000, 14165⟩
private def bonds : List AQInterval := [⟨0, 233, 7, 1441778, 1639134, 13940995971, 13381866729, 0⟩, ⟨1, 240, 7, 1639135, 1892681, 0, 0, 0⟩]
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
  | 0 => (262480, 34491300, 12204895, 5377109180)
  | 1 => (262480, 34491300, 12204895, 5377109180)
  | _ => (262480, 34491300, 12204895, 5377109180)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_228_72_33.symm
  | 1, _ => groupStats_228_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 349 875 1892681 (323, 109, 54, 4200000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 158120⟩
  | 1 => ⟨239, 75, 34, 3200000, 800199⟩
  | _ => ⟨239, 75, 34, 3200000, 158120⟩
private def bonds : List AQInterval := [⟨0, 237, 7, 1572849, 1788570, 16749916275, 15920599155, 0⟩, ⟨1, 221, 6, 1788571, 1892681, 40766879864, 40317128092, 0⟩]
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
  | 0 => (261120, 34181220, 12140040, 5306410940)
  | 1 => (261120, 34181220, 12140040, 5306410940)
  | _ => (261120, 34181220, 12140040, 5306410940)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_227_72_33.symm
  | 1, _ => groupStats_227_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 349 875 1892681 (323, 109, 54, 4200000) 12 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 530557⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 530557⟩
private def bonds : List AQInterval := [⟨0, 315, 9, 1703920, 1878176, 79173537741, 77235736674, 0⟩, ⟨1, 238, 6, 1878177, 1892681, 34817983515, 34330719213, 0⟩]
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
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (752328, 135839187, 51624756, 28882101555)
  | 1 => (259760, 33872500, 12075185, 5236331500)
  | _ => (752328, 135839187, 51624756, 28882101555)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_310_106_53.symm
  | 1, _ => groupStats_226_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 349 875 1892681 (323, 109, 54, 4200000) 13 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 6, 1834991, 1892681, 29982800886, 29503032738, 0⟩]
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
  | 0 => (258400, 33565140, 12010330, 5166868140)
  | _ => (258400, 33565140, 12010330, 5166868140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_225_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 349 875 1892681 (323, 109, 54, 4200000) 14 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

theorem choose (d : Nat) (hd : 3 - 1 ≤ d) (hdHi : d ≤ 14)
    (hLive : lamStartExact d 3 349 875 ≤ 1892681) : HasBook d 3 1 := by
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
  | _ + 15 => omega

end R3H1

end Koala7000.Anchor25QCert.Early7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.Early7040

namespace R4H1

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 31469⟩
  | 1 => ⟨239, 75, 34, 3200000, 799672⟩
  | 2 => ⟨239, 75, 34, 3200000, 799623⟩
  | 3 => ⟨239, 75, 34, 3200000, 800004⟩
  | 4 => ⟨239, 75, 34, 3200000, 799894⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 31469⟩
private def bonds : List AQInterval := [⟨0, 201, 9, 392334, 653534, 0, 0, 0⟩, ⟨1, 198, 8, 653535, 794106, 17380836150, 16757831196, 0⟩, ⟨2, 205, 8, 794107, 941689, 0, 0, 0⟩, ⟨3, 206, 8, 941690, 1106814, 0, 0, 0⟩, ⟨4, 215, 8, 1106815, 1310637, 0, 0, 0⟩, ⟨5, 190, 2, 1310638, 1892681, 0, 0, 0⟩]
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
  | 0 => (267189, 36123113, 12279423, 5817447311)
  | 1 => (267189, 36123113, 12279423, 5817447311)
  | 2 => (267189, 36123113, 12279423, 5817447311)
  | 3 => (267189, 36123113, 12279423, 5817447311)
  | 4 => (267189, 36123113, 12279423, 5817447311)
  | 5 => (267189, 36123113, 12279423, 5817447311)
  | _ => (267189, 36123113, 12279423, 5817447311)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_236_71_33.symm
  | 1, _ => groupStats_236_71_33.symm
  | 2, _ => groupStats_236_71_33.symm
  | 3, _ => groupStats_236_71_33.symm
  | 4, _ => groupStats_236_71_33.symm
  | 5, _ => groupStats_236_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 3 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 355286⟩
  | 1 => ⟨239, 75, 34, 3200000, 799549⟩
  | 2 => ⟨239, 75, 34, 3200000, 799632⟩
  | 3 => ⟨239, 75, 34, 3200000, 799931⟩
  | 4 => ⟨239, 75, 34, 3200000, 800017⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 355286⟩
private def bonds : List AQInterval := [⟨0, 202, 8, 523405, 769916, 36372018600, 35422090101, 0⟩, ⟨1, 205, 8, 769917, 931341, 0, 0, 0⟩, ⟨2, 211, 8, 931342, 1074454, 0, 0, 0⟩, ⟨3, 213, 8, 1074455, 1260090, 0, 0, 0⟩, ⟨4, 213, 7, 1260091, 1464725, 0, 0, 0⟩, ⟨5, 192, 2, 1464726, 1892681, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 4 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 237019⟩
  | 1 => ⟨239, 75, 34, 3200000, 237156⟩
  | 2 => ⟨239, 75, 34, 3200000, 237254⟩
  | 3 => ⟨239, 75, 34, 3200000, 158420⟩
  | 4 => ⟨239, 75, 34, 3200000, 799983⟩
  | 5 => ⟨239, 75, 34, 3200000, 800254⟩
  | _ => ⟨239, 75, 34, 3200000, 237019⟩
private def bonds : List AQInterval := [⟨0, 205, 8, 654476, 895662, 0, 0, 0⟩, ⟨1, 209, 8, 895663, 1027161, 0, 0, 0⟩, ⟨2, 210, 8, 1027162, 1181279, 0, 0, 0⟩, ⟨3, 206, 8, 1181280, 1349509, 0, 0, 0⟩, ⟨4, 217, 7, 1349510, 1563063, 0, 0, 0⟩, ⟨5, 169, 1, 1563064, 1892681, 411964618455, 411841435707, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 5 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 70444⟩
  | 1 => ⟨239, 75, 34, 3200000, 799517⟩
  | 2 => ⟨239, 75, 34, 3200000, 800409⟩
  | 3 => ⟨239, 75, 34, 3200000, 801703⟩
  | _ => ⟨239, 75, 34, 3200000, 70444⟩
private def bonds : List AQInterval := [⟨0, 207, 7, 785547, 1098039, 57115375735, 56542856477, 0⟩, ⟨1, 214, 7, 1098040, 1325106, 0, 0, 0⟩, ⟨2, 195, 5, 1325107, 1610079, 93647114325, 93283883145, 0⟩, ⟨3, 166, 3, 1610080, 1892681, 185769143565, 185564891829, 0⟩]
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
  | 0 => (263211, 35188283, 12092202, 5597759609)
  | 1 => (263211, 35188283, 12092202, 5597759609)
  | 2 => (263211, 35188283, 12092202, 5597759609)
  | 3 => (263211, 35188283, 12092202, 5597759609)
  | _ => (263211, 35188283, 12092202, 5597759609)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_233_71_33.symm
  | 1, _ => groupStats_233_71_33.symm
  | 2, _ => groupStats_233_71_33.symm
  | 3, _ => groupStats_233_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 6 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 236991⟩
  | 1 => ⟨239, 75, 34, 3200000, 532994⟩
  | 2 => ⟨239, 75, 34, 3200000, 800382⟩
  | 3 => ⟨239, 75, 34, 3200000, 801640⟩
  | _ => ⟨239, 75, 34, 3200000, 236991⟩
private def bonds : List AQInterval := [⟨0, 213, 7, 916618, 1208961, 22001785839, 21437634150, 0⟩, ⟨1, 221, 7, 1208962, 1418785, 0, 0, 0⟩, ⟨2, 198, 5, 1418786, 1703162, 99464692275, 99091985499, 0⟩, ⟨3, 178, 4, 1703163, 1892681, 88079394360, 87828027855, 0⟩]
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
  | 0 => (261885, 34879325, 12029795, 5525772395)
  | 1 => (261885, 34879325, 12029795, 5525772395)
  | 2 => (261885, 34879325, 12029795, 5525772395)
  | 3 => (261885, 34879325, 12029795, 5525772395)
  | _ => (261885, 34879325, 12029795, 5525772395)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_232_71_33.symm
  | 1, _ => groupStats_232_71_33.symm
  | 2, _ => groupStats_232_71_33.symm
  | 3, _ => groupStats_232_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 7 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 158140⟩
  | 1 => ⟨239, 75, 34, 3200000, 70457⟩
  | 2 => ⟨239, 75, 34, 3200000, 801624⟩
  | 3 => ⟨239, 75, 34, 3200000, 801607⟩
  | _ => ⟨239, 75, 34, 3200000, 158140⟩
private def bonds : List AQInterval := [⟨0, 215, 7, 1047689, 1297430, 2388316275, 1560780891, 0⟩, ⟨1, 225, 7, 1297431, 1497842, 0, 0, 0⟩, ⟨2, 182, 5, 1497843, 1771120, 33282446625, 32979227553, 0⟩, ⟨3, 180, 4, 1771121, 1892681, 92879382600, 92622751875, 0⟩]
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
  | 0 => (260559, 34571693, 11967388, 5454401771)
  | 1 => (260559, 34571693, 11967388, 5454401771)
  | 2 => (260559, 34571693, 11967388, 5454401771)
  | 3 => (260559, 34571693, 11967388, 5454401771)
  | _ => (260559, 34571693, 11967388, 5454401771)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_231_71_33.symm
  | 1, _ => groupStats_231_71_33.symm
  | 2, _ => groupStats_231_71_33.symm
  | 3, _ => groupStats_231_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 8 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 157446⟩
  | 1 => ⟨239, 75, 34, 3200000, 355737⟩
  | 2 => ⟨239, 75, 34, 3200000, 799890⟩
  | 3 => ⟨239, 75, 34, 3200000, 801702⟩
  | _ => ⟨323, 109, 54, 4200000, 157446⟩
private def bonds : List AQInterval := [⟨0, 293, 9, 1178760, 1350655, 143370402051, 141372663909, 0⟩, ⟨1, 209, 6, 1350656, 1518345, 24405279864, 23957557953, 0⟩, ⟨2, 208, 5, 1518346, 1744263, 83733455535, 83348114631, 0⟩, ⟨3, 178, 4, 1744264, 1892681, 88079394360, 87828027855, 0⟩]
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
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (751275, 136988676, 51099102, 29471159754)
  | 1 => (259233, 34265387, 11904981, 5383645085)
  | 2 => (259233, 34265387, 11904981, 5383645085)
  | 3 => (259233, 34265387, 11904981, 5383645085)
  | _ => (751275, 136988676, 51099102, 29471159754)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_314_105_53.symm
  | 1, _ => groupStats_230_71_33.symm
  | 2, _ => groupStats_230_71_33.symm
  | 3, _ => groupStats_230_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 9 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 70451⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 800408⟩
  | _ => ⟨239, 75, 34, 3200000, 70451⟩
private def bonds : List AQInterval := [⟨0, 219, 6, 1309831, 1496437, 39512392189, 39027989066, 0⟩, ⟨1, 227, 6, 1496438, 1647085, 13358774866, 12870739193, 0⟩, ⟨2, 204, 5, 1647086, 1892681, 40789521675, 40435766091, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257907, 33960407, 11842574, 5313499685)
  | 1 => (257907, 33960407, 11842574, 5313499685)
  | 2 => (257907, 33960407, 11842574, 5313499685)
  | _ => (257907, 33960407, 11842574, 5313499685)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_229_71_33.symm
  | 1, _ => groupStats_229_71_33.symm
  | 2, _ => groupStats_229_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 10 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 355696⟩
  | 2 => ⟨239, 75, 34, 3200000, 800397⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 6, 1440902, 1455206, 15883557651, 15388374390, 0⟩, ⟨0, 226, 6, 1455207, 1609198, 11333183515, 10848832796, 0⟩, ⟨1, 219, 6, 1609199, 1748728, 690044646, 231283356, 0⟩, ⟨2, 207, 5, 1748729, 1892681, 46607099625, 46243868445, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256581, 33656753, 11780167, 5243962919)
  | 1 => (256581, 33656753, 11780167, 5243962919)
  | 2 => (256581, 33656753, 11780167, 5243962919)
  | _ => (256581, 33656753, 11780167, 5243962919)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_228_71_33.symm
  | 1, _ => groupStats_228_71_33.symm
  | 2, _ => groupStats_228_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 70506⟩
  | 2 => ⟨239, 75, 34, 3200000, 800399⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 6, 1571973, 1700777, 2350213950, 1640860305, 0⟩, ⟨1, 223, 6, 1700778, 1821147, 0, 0, 0⟩, ⟨2, 209, 5, 1821148, 1892681, 15330321675, 14979724623, 0⟩]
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
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255255, 33354425, 11717760, 5175032135)
  | 1 => (255255, 33354425, 11717760, 5175032135)
  | 2 => (255255, 33354425, 11717760, 5175032135)
  | _ => (255255, 33354425, 11717760, 5175032135)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_227_71_33.symm
  | 1, _ => groupStats_227_71_33.symm
  | 2, _ => groupStats_227_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 105563⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 8, 1703044, 1811265, 0, 0, 0⟩, ⟨1, 221, 5, 1811266, 1892681, 38683833540, 38295349587, 0⟩]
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
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (253929, 33053423, 11655353, 5106704681)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_310_105_53.symm
  | 1, _ => groupStats_226_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 349 875 1892681 (323, 109, 54, 4200000) 13 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 105165⟩
  | _ => ⟨323, 109, 54, 4200000, 105165⟩
private def bonds : List AQInterval := [⟨0, 299, 7, 1834115, 1892681, 144766103360, 143284853087, 0⟩]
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
  | 0 => (baseRank_105_53, tailRank_105_53)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (736965, 132523956, 50099787, 28078138494)
  | _ => (736965, 132523956, 50099787, 28078138494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_309_105_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 349 875 1892681 (323, 109, 54, 4200000) 14 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

theorem choose (d : Nat) (hd : 4 - 1 ≤ d) (hdHi : d ≤ 14)
    (hLive : lamStartExact d 4 349 875 ≤ 1892681) : HasBook d 4 1 := by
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
  | _ + 15 => omega

end R4H1

end Koala7000.Anchor25QCert.Early7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.Early7040

namespace R4H2

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 105478⟩
  | 1 => ⟨239, 75, 34, 3200000, 799518⟩
  | 2 => ⟨239, 75, 34, 3200000, 799678⟩
  | 3 => ⟨239, 75, 34, 3200000, 799601⟩
  | 4 => ⟨239, 75, 34, 3200000, 800119⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 105478⟩
private def bonds : List AQInterval := [⟨0, 193, 9, 261263, 536010, 0, 0, 0⟩, ⟨1, 195, 8, 536011, 677822, 35950378059, 35302007187, 0⟩, ⟨2, 199, 8, 677823, 831704, 0, 0, 0⟩, ⟨3, 207, 8, 831705, 994054, 0, 0, 0⟩, ⟨4, 190, 5, 994055, 1333991, 140207077575, 139823480295, 0⟩, ⟨5, 216, 2, 1333992, 1892681, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 2 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 532733⟩
  | 1 => ⟨239, 75, 34, 3200000, 799686⟩
  | 2 => ⟨239, 75, 34, 3200000, 799630⟩
  | 3 => ⟨239, 75, 34, 3200000, 799958⟩
  | 4 => ⟨239, 75, 34, 3200000, 800002⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 532733⟩
private def bonds : List AQInterval := [⟨0, 197, 8, 392334, 658124, 36919955037, 36262324140, 0⟩, ⟨1, 198, 8, 658125, 796625, 0, 0, 0⟩, ⟨2, 205, 8, 796626, 949020, 0, 0, 0⟩, ⟨3, 207, 8, 949021, 1126400, 0, 0, 0⟩, ⟨4, 208, 7, 1126401, 1339042, 0, 0, 0⟩, ⟨5, 190, 2, 1339043, 1892681, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 3 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 532636⟩
  | 1 => ⟨239, 75, 34, 3200000, 533159⟩
  | 2 => ⟨239, 75, 34, 3200000, 533441⟩
  | 3 => ⟨239, 75, 34, 3200000, 533933⟩
  | 4 => ⟨239, 75, 34, 3200000, 799995⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 532636⟩
private def bonds : List AQInterval := [⟨0, 205, 8, 523405, 803075, 1725618600, 779988420, 0⟩, ⟨1, 206, 8, 803076, 942099, 0, 0, 0⟩, ⟨2, 206, 8, 942100, 1094852, 0, 0, 0⟩, ⟨3, 202, 8, 1094853, 1277191, 0, 0, 0⟩, ⟨4, 214, 7, 1277192, 1491291, 0, 0, 0⟩, ⟨5, 192, 2, 1491292, 1892681, 0, 0, 0⟩]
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
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 4 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 70426⟩
  | 1 => ⟨239, 75, 34, 3200000, 532936⟩
  | 2 => ⟨239, 75, 34, 3200000, 799553⟩
  | 3 => ⟨239, 75, 34, 3200000, 799546⟩
  | 4 => ⟨239, 75, 34, 3200000, 799997⟩
  | 5 => ⟨239, 75, 34, 3200000, 800324⟩
  | _ => ⟨239, 75, 34, 3200000, 70426⟩
private def bonds : List AQInterval := [⟨0, 205, 7, 654476, 894960, 73581916275, 72745548435, 0⟩, ⟨1, 210, 7, 894961, 1034711, 40046545614, 39464185917, 0⟩, ⟨2, 211, 7, 1034712, 1185808, 0, 0, 0⟩, ⟨3, 217, 7, 1185809, 1354703, 0, 0, 0⟩, ⟨4, 217, 7, 1354704, 1570192, 0, 0, 0⟩, ⟨5, 168, 1, 1570193, 1892681, 403727819925, 403606242645, 0⟩]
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
  | 0 => (263340, 35337280, 12072632, 5644662100)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | 2 => (263340, 35337280, 12072632, 5644662100)
  | 3 => (263340, 35337280, 12072632, 5644662100)
  | 4 => (263340, 35337280, 12072632, 5644662100)
  | 5 => (263340, 35337280, 12072632, 5644662100)
  | _ => (263340, 35337280, 12072632, 5644662100)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_234_71_32.symm
  | 1, _ => groupStats_234_71_32.symm
  | 2, _ => groupStats_234_71_32.symm
  | 3, _ => groupStats_234_71_32.symm
  | 4, _ => groupStats_234_71_32.symm
  | 5, _ => groupStats_234_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 349 875 1892681 (323, 109, 54, 4200000) 5 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 355356⟩
  | 1 => ⟨239, 75, 34, 3200000, 355391⟩
  | 2 => ⟨239, 75, 34, 3200000, 801761⟩
  | 3 => ⟨239, 75, 34, 3200000, 801802⟩
  | _ => ⟨239, 75, 34, 3200000, 355356⟩
private def bonds : List AQInterval := [⟨0, 207, 7, 785547, 1096166, 36225775735, 35655848093, 0⟩, ⟨1, 218, 7, 1096167, 1335474, 0, 0, 0⟩, ⟨2, 168, 4, 1335475, 1650490, 116543406120, 116293177020, 0⟩, ⟨3, 156, 2, 1650491, 1892681, 231359706000, 231214284900, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262020, 35028400, 12010636, 5572384180)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | 2 => (262020, 35028400, 12010636, 5572384180)
  | 3 => (262020, 35028400, 12010636, 5572384180)
  | _ => (262020, 35028400, 12010636, 5572384180)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_233_71_32.symm
  | 1, _ => groupStats_233_71_32.symm
  | 2, _ => groupStats_233_71_32.symm
  | 3, _ => groupStats_233_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 6 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 355330⟩
  | 1 => ⟨239, 75, 34, 3200000, 2308⟩
  | 2 => ⟨239, 75, 34, 3200000, 800322⟩
  | 3 => ⟨239, 75, 34, 3200000, 801769⟩
  | _ => ⟨239, 75, 34, 3200000, 355330⟩
private def bonds : List AQInterval := [⟨0, 213, 7, 916618, 1208961, 1419385839, 857787654, 0⟩, ⟨1, 216, 6, 1208962, 1422949, 43203011998, 42488590053, 0⟩, ⟨2, 199, 5, 1422950, 1727665, 87695084925, 87320920365, 0⟩, ⟨3, 167, 3, 1727666, 1892681, 155855552385, 155658513345, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260700, 34720840, 11948640, 5500722700)
  | 1 => (260700, 34720840, 11948640, 5500722700)
  | 2 => (260700, 34720840, 11948640, 5500722700)
  | 3 => (260700, 34720840, 11948640, 5500722700)
  | _ => (260700, 34720840, 11948640, 5500722700)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_232_71_32.symm
  | 1, _ => groupStats_232_71_32.symm
  | 2, _ => groupStats_232_71_32.symm
  | 3, _ => groupStats_232_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 7 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 105056⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 800338⟩
  | 3 => ⟨239, 75, 34, 3200000, 801644⟩
  | _ => ⟨323, 109, 54, 4200000, 105056⟩
private def bonds : List AQInterval := [⟨0, 298, 10, 1047689, 1297430, 0, 0, 0⟩, ⟨1, 220, 6, 1297431, 1502709, 23998783515, 23512861470, 0⟩, ⟨2, 201, 5, 1502710, 1795320, 56879106975, 56517519375, 0⟩, ⟨3, 180, 4, 1795321, 1892681, 53183406120, 52941037620, 0⟩]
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
  | 0 => (754137, 137890206, 51298965, 29755141704)
  | 1 => (259380, 34414600, 11886644, 5429675020)
  | 2 => (259380, 34414600, 11886644, 5429675020)
  | 3 => (259380, 34414600, 11886644, 5429675020)
  | _ => (754137, 137890206, 51298965, 29755141704)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_315_105_52.symm
  | 1, _ => groupStats_231_71_32.symm
  | 2, _ => groupStats_231_71_32.symm
  | 3, _ => groupStats_231_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 8 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 800353⟩
  | 3 => ⟨239, 75, 34, 3200000, 801594⟩
  | _ => ⟨239, 75, 34, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 216, 6, 1178760, 1368568, 52918264527, 52202637284, 0⟩, ⟨1, 223, 6, 1368569, 1546541, 28065957651, 27569263011, 0⟩, ⟨2, 202, 5, 1546542, 1807506, 58703099625, 58338367785, 0⟩, ⟨3, 181, 4, 1807507, 1892681, 55487400240, 55242411540, 0⟩]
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
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258060, 34109680, 11824648, 5359238500)
  | 1 => (258060, 34109680, 11824648, 5359238500)
  | 2 => (258060, 34109680, 11824648, 5359238500)
  | 3 => (258060, 34109680, 11824648, 5359238500)
  | _ => (258060, 34109680, 11824648, 5359238500)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_230_71_32.symm
  | 1, _ => groupStats_230_71_32.symm
  | 2, _ => groupStats_230_71_32.symm
  | 3, _ => groupStats_230_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 349 875 1892681 (323, 109, 54, 4200000) 9 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 158335⟩
  | 2 => ⟨239, 75, 34, 3200000, 237593⟩
  | _ => ⟨239, 75, 34, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 223, 6, 1309831, 1505895, 27374757651, 26878148763, 0⟩, ⟨1, 210, 6, 1505896, 1685051, 0, 0, 0⟩, ⟨2, 185, 4, 1685052, 1892681, 95039353200, 94770782700, 0⟩]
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
  | 0 => (256740, 33806080, 11762652, 5289410500)
  | 1 => (256740, 33806080, 11762652, 5289410500)
  | 2 => (256740, 33806080, 11762652, 5289410500)
  | _ => (256740, 33806080, 11762652, 5289410500)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_229_71_32.symm
  | 1, _ => groupStats_229_71_32.symm
  | 2, _ => groupStats_229_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 237171⟩
  | 2 => ⟨239, 75, 34, 3200000, 801705⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 6, 1440902, 1663416, 0, 0, 0⟩, ⟨1, 224, 6, 1663417, 1880413, 0, 0, 0⟩, ⟨2, 181, 4, 1880414, 1892681, 55487400240, 55242411540, 0⟩]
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
  | 0 => (255420, 33503800, 11700656, 5220188380)
  | 1 => (255420, 33503800, 11700656, 5220188380)
  | 2 => (255420, 33503800, 11700656, 5220188380)
  | _ => (255420, 33503800, 11700656, 5220188380)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_228_71_32.symm
  | 1, _ => groupStats_228_71_32.symm
  | 2, _ => groupStats_228_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 533615⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 6, 1571973, 1648935, 0, 0, 0⟩, ⟨1, 311, 8, 1648936, 1787280, 40122345350, 38350056362, 0⟩, ⟨2, 210, 5, 1787281, 1892681, 38831077575, 38460057255, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_105_52, tailRank_105_52)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_105_52.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (254100, 33202840, 11638660, 5151569500)
  | 1 => (742689, 134301258, 50499513, 28629992196)
  | 2 => (254100, 33202840, 11638660, 5151569500)
  | _ => (254100, 33202840, 11638660, 5151569500)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_227_71_32.symm
  | 1, _ => groupStats_311_105_52.symm
  | 2, _ => groupStats_227_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 349 875 1892681 (323, 109, 54, 4200000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 158343⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 8, 1703044, 1863038, 11413405649, 8776055623, 0⟩, ⟨1, 211, 5, 1863039, 1892681, 6191106975, 5835807855, 0⟩]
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
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (252780, 32903200, 11576664, 5083551220)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_310_105_52.symm
  | 1, _ => groupStats_226_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 349 875 1892681 (323, 109, 54, 4200000) 13 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 5, 1834115, 1892681, 35250189865, 34844792918, 0⟩]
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
  | 0 => (251460, 32604880, 11514668, 5016130900)
  | _ => (251460, 32604880, 11514668, 5016130900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_225_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 349 875 1892681 (323, 109, 54, 4200000) 14 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

theorem choose (d : Nat) (hd : 4 - 2 ≤ d) (hdHi : d ≤ 14)
    (hLive : lamStartExact d 4 349 875 ≤ 1892681) : HasBook d 4 2 := by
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
  | _ + 15 => omega

end R4H2

end Koala7000.Anchor25QCert.Early7040

end BundlePiece3
